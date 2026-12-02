#define _DARWIN_C_SOURCE 1
#define _GNU_SOURCE 1

#include <lean/lean.h>

#include <errno.h>
#include <fcntl.h>
#include <ftw.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#ifdef __APPLE__
#include <libproc.h>
#include <sys/proc_info.h>
#endif

// ============================================================================
// Monotonic clock (milliseconds)
// ============================================================================

static uint64_t now_mono_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000ULL + (uint64_t)(ts.tv_nsec / 1000000L);
}

static void sleep_us(uint64_t us) {
    struct timespec req;
    req.tv_sec = (time_t)(us / 1000000ULL);
    req.tv_nsec = (long)((us % 1000000ULL) * 1000ULL);
    while (nanosleep(&req, &req) == -1 && errno == EINTR) {
    }
}

// ============================================================================
// Process group tracking & signal handling
// ============================================================================

static atomic_int g_stop_sig = 0;
static pthread_mutex_t g_groups_mu = PTHREAD_MUTEX_INITIALIZER;
static pid_t *g_groups = NULL;
static size_t g_groups_len = 0;
static size_t g_groups_cap = 0;

static void groups_add_locked(pid_t pid) {
    for (size_t i = 0; i < g_groups_len; i++) {
        if (g_groups[i] == pid) return;
    }
    if (g_groups_len == g_groups_cap) {
        size_t ncap = g_groups_cap == 0 ? 64 : g_groups_cap * 2;
        pid_t *np = (pid_t *)realloc(g_groups, ncap * sizeof(pid_t));
        if (!np) return;
        g_groups = np;
        g_groups_cap = ncap;
    }
    g_groups[g_groups_len++] = pid;
}

static void groups_remove(pid_t pid) {
    pthread_mutex_lock(&g_groups_mu);
    for (size_t i = 0; i < g_groups_len; i++) {
        if (g_groups[i] == pid) {
            g_groups[i] = g_groups[--g_groups_len];
            break;
        }
    }
    pthread_mutex_unlock(&g_groups_mu);
}

static void reap_pid_blocking(pid_t pid) {
    int status = 0;
    while (waitpid(pid, &status, 0) == -1 && errno == EINTR) {
    }
    groups_remove(pid);
}

static void kill_and_reap_group(pid_t pid) {
    if (pid > 0) {
        kill(-pid, SIGKILL);
        kill(pid, SIGKILL);
        reap_pid_blocking(pid);
    }
}

static void on_stop_signal(int sig) {
    atomic_store(&g_stop_sig, sig);
}

static int unlink_cb(const char *fpath, const struct stat *sb, int typeflag, struct FTW *ftwbuf) {
    (void)sb;
    (void)typeflag;
    (void)ftwbuf;
    remove(fpath);
    return 0;
}

static void remove_dir_all_best_effort(const char *path) {
    if (path && path[0] != '\0') {
        nftw(path, unlink_cb, 32, FTW_DEPTH | FTW_PHYS);
    }
}

static void *stdin_eof_thread(void *arg) {
    (void)arg;
    char buf[4096];
    for (;;) {
        ssize_t n = read(STDIN_FILENO, buf, sizeof(buf));
        if (n == 0) {
            break;
        }
        if (n < 0) {
            if (errno == EINTR) continue;
            break;
        }
    }
    int expected = 0;
    atomic_compare_exchange_strong(&g_stop_sig, &expected, SIGTERM);
    return NULL;
}

static void *signal_watcher_thread(void *arg) {
    char *scratch = (char *)arg;
    for (;;) {
        int sig = atomic_load(&g_stop_sig);
        if (sig != 0) {
            // Hold g_groups_mu to the end so no child starts after the kill.
            pthread_mutex_lock(&g_groups_mu);
            for (size_t i = 0; i < g_groups_len; i++) {
                pid_t pid = g_groups[i];
                if (pid > 0) {
                    kill(-pid, SIGKILL);
                    while (waitpid(pid, NULL, 0) == -1 && errno == EINTR) {
                    }
                }
            }
            remove_dir_all_best_effort(scratch);
            fprintf(stderr, "test262-runner: stopped (signal %d): %zu child process group(s) killed\n",
                    sig, g_groups_len);
            fflush(stderr);
            signal(sig, SIG_DFL);
            raise(sig);
            _exit(128 + sig);
        }
        sleep_us(50000);
    }
    return NULL;
}

LEAN_EXPORT lean_obj_res t262_stop_on_signals(uint8_t watch_stdin, b_lean_obj_arg scratch_str) {
    // Ignore SIGPIPE in the runner process so writing to a dead server returns EPIPE.
    signal(SIGPIPE, SIG_IGN);
    signal(SIGHUP, on_stop_signal);
    signal(SIGINT, on_stop_signal);
    signal(SIGTERM, on_stop_signal);

    if (watch_stdin) {
        pthread_t tid;
        if (pthread_create(&tid, NULL, stdin_eof_thread, NULL) == 0) {
            pthread_detach(tid);
        }
    }
    char *scratch_copy = strdup(lean_string_cstr(scratch_str));
    pthread_t wtid;
    if (pthread_create(&wtid, NULL, signal_watcher_thread, scratch_copy) == 0) {
        pthread_detach(wtid);
    } else {
        free(scratch_copy);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res t262_stopping(void) {
    uint8_t s = atomic_load(&g_stop_sig) != 0 ? 1 : 0;
    return lean_io_result_mk_ok(lean_box(s));
}

// ============================================================================
// Resident memory (RSS)
// ============================================================================

static bool rss_bytes_pid(pid_t pid, uint64_t *out_bytes) {
    if (pid <= 0) return false;
#ifdef __APPLE__
    struct proc_taskinfo info;
    memset(&info, 0, sizeof(info));
    int n = proc_pidinfo((int)pid, PROC_PIDTASKINFO, 0, &info, (int)sizeof(info));
    if (n == (int)sizeof(info)) {
        *out_bytes = info.pti_resident_size;
        return true;
    }
    return false;
#elif defined(__linux__)
    char path[64];
    snprintf(path, sizeof(path), "/proc/%d/statm", (int)pid);
    FILE *f = fopen(path, "r");
    if (!f) return false;
    unsigned long long total_pages = 0, rss_pages = 0;
    int matched = fscanf(f, "%llu %llu", &total_pages, &rss_pages);
    fclose(f);
    if (matched == 2) {
        *out_bytes = (uint64_t)rss_pages * 4096ULL;
        return true;
    }
    return false;
#else
    (void)out_bytes;
    return false;
#endif
}

static bool over_rss_pid(pid_t pid, uint64_t cap) {
    if (cap == 0) return false;
    uint64_t bytes = 0;
    return rss_bytes_pid(pid, &bytes) && bytes > cap;
}

// ============================================================================
// Utility helpers: CPU count, nice, temp dir, SIGBUS, float formatting
// ============================================================================

LEAN_EXPORT lean_obj_res t262_cpu_count(void) {
    long n = sysconf(_SC_NPROCESSORS_ONLN);
    uint32_t res = (n > 0) ? (uint32_t)n : 4;
    return lean_io_result_mk_ok(lean_box_uint32(res));
}

LEAN_EXPORT lean_obj_res t262_nice(uint32_t inc_box) {
    int32_t inc = (int32_t)inc_box;
    if (inc > 0) {
        int r = nice((int)inc);
        (void)r;
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res t262_temp_dir(void) {
    const char *t = getenv("TMPDIR");
    if (!t || t[0] == '\0') t = "/tmp";
    size_t len = strlen(t);
    while (len > 1 && t[len - 1] == '/') {
        len--;
    }
    char *copy = (char *)malloc(len + 1);
    if (!copy) {
        return lean_io_result_mk_ok(lean_mk_string("/tmp"));
    }
    memcpy(copy, t, len);
    copy[len] = '\0';
    lean_obj_res s = lean_mk_string(copy);
    free(copy);
    return lean_io_result_mk_ok(s);
}

LEAN_EXPORT uint32_t t262_sigbus_num(lean_obj_arg unit) {
    (void)unit;
    return (uint32_t)SIGBUS;
}

LEAN_EXPORT lean_obj_res t262_fmt_f64(double val, uint32_t prec) {
    char buf[128];
    if (prec > 20) prec = 20;
    snprintf(buf, sizeof(buf), "%.*f", (int)prec, val);
    return lean_mk_string(buf);
}

LEAN_EXPORT lean_obj_res t262_chmod_exec(b_lean_obj_arg path_str) {
    chmod(lean_string_cstr(path_str), 0755);
    return lean_io_result_mk_ok(lean_box(0));
}

// ============================================================================
// Common fork+execvp in new process group with CLOEXEC error pipe
// ============================================================================

static char **build_argv(b_lean_obj_arg prog_str, b_lean_obj_arg args_arr, const char *extra_last) {
    size_t n = lean_array_size(args_arr);
    size_t total = 1 + n + (extra_last ? 1 : 0) + 1;
    char **argv = (char **)calloc(total, sizeof(char *));
    if (!argv) return NULL;
    argv[0] = strdup(lean_string_cstr(prog_str));
    for (size_t i = 0; i < n; i++) {
        lean_object *elem = lean_array_get_core(args_arr, i);
        argv[1 + i] = strdup(lean_string_cstr(elem));
    }
    if (extra_last) {
        argv[1 + n] = strdup(extra_last);
    }
    argv[total - 1] = NULL;
    return argv;
}

static void free_argv(char **argv) {
    if (!argv) return;
    for (size_t i = 0; argv[i] != NULL; i++) {
        free(argv[i]);
    }
    free(argv);
}

static int spawn_group_process(
    const char *prog,
    char **argv,
    int stdin_fd,
    int stdout_fd,
    int stderr_fd,
    int close_in_child_1,
    int close_in_child_2,
    uint64_t max_cells_env,
    pid_t *out_pid,
    char *err_buf,
    size_t err_buf_sz
) {
    int err_pipe[2];
    if (pipe(err_pipe) != 0) {
        snprintf(err_buf, err_buf_sz, "%s", strerror(errno));
        return -1;
    }
    fcntl(err_pipe[0], F_SETFD, FD_CLOEXEC);
    fcntl(err_pipe[1], F_SETFD, FD_CLOEXEC);

    pthread_mutex_lock(&g_groups_mu);
    pid_t pid = fork();
    if (pid < 0) {
        int e = errno;
        pthread_mutex_unlock(&g_groups_mu);
        close(err_pipe[0]);
        close(err_pipe[1]);
        snprintf(err_buf, err_buf_sz, "%s", strerror(e));
        return -1;
    }
    if (pid == 0) {
        // Child: own process group, default signal dispositions.
        setpgid(0, 0);
        signal(SIGPIPE, SIG_DFL);
        signal(SIGHUP, SIG_DFL);
        signal(SIGINT, SIG_DFL);
        signal(SIGTERM, SIG_DFL);

        close(err_pipe[0]);
        if (close_in_child_1 >= 0) close(close_in_child_1);
        if (close_in_child_2 >= 0) close(close_in_child_2);

        if (stdin_fd != STDIN_FILENO) {
            dup2(stdin_fd, STDIN_FILENO);
            close(stdin_fd);
        }
        if (stdout_fd != STDOUT_FILENO) {
            dup2(stdout_fd, STDOUT_FILENO);
            close(stdout_fd);
        }
        if (stderr_fd != STDERR_FILENO) {
            dup2(stderr_fd, STDERR_FILENO);
            close(stderr_fd);
        }

        if (max_cells_env > 0 && getenv("ECMA_SNAPSHOT_MAX_CELLS") == NULL) {
            char cbuf[32];
            snprintf(cbuf, sizeof(cbuf), "%llu", (unsigned long long)max_cells_env);
            setenv("ECMA_SNAPSHOT_MAX_CELLS", cbuf, 1);
        }

        execvp(prog, argv);
        int e = errno;
        ssize_t wr = write(err_pipe[1], &e, sizeof(e));
        (void)wr;
        _exit(127);
    }

    // Parent
    setpgid(pid, pid);
    groups_add_locked(pid);
    pthread_mutex_unlock(&g_groups_mu);

    close(err_pipe[1]);
    int child_errno = 0;
    ssize_t rd;
    while ((rd = read(err_pipe[0], &child_errno, sizeof(child_errno))) == -1 && errno == EINTR) {
    }
    close(err_pipe[0]);

    if (rd == (ssize_t)sizeof(child_errno) && child_errno != 0) {
        reap_pid_blocking(pid);
        snprintf(err_buf, err_buf_sz, "%s", strerror(child_errno));
        return -1;
    }

    *out_pid = pid;
    return 0;
}

// ============================================================================
// One-shot run_with_timeout
// Returns a pair (tag : UInt32, info : String) or better:
// Lean inductive PosixRunResult:
//   0 => exitedNone
//   1 => exitedSignal (sig : Int32)
//   2 => timedOut
//   3 => rssCap
//   4 => error (msg : String)
// We return `(tag : UInt32) × (sig : Int32) × (msg : String)` as a simple tuple or constructor!
// Let's return `PosixRawRun` structure `(kind : UInt32, sig : Int32, err : String)`:
//   structure PosixRawRun where
//     err : String
//     kind : UInt32
//     sig : UInt32
// Even simpler: return `(UInt32 × String)` where:
//   kind == 0: exited normally (no signal)
//   kind == 1: timedOut
//   kind == 2: rssCap
//   kind == 3: error (second field is message)
//   kind >= 1000: killed by signal `kind - 1000`!
// Look how clean `(UInt32 × String)` is: zero layout assumptions on custom Lean structs!
// ============================================================================

static lean_obj_res mk_u32_str_pair(uint32_t code, const char *s) {
    lean_object *p = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p, 0, lean_box_uint32(code));
    lean_ctor_set(p, 1, lean_mk_string(s ? s : ""));
    return p;
}

LEAN_EXPORT lean_obj_res t262_run_with_timeout(
    b_lean_obj_arg prog_str,
    b_lean_obj_arg args_arr,
    b_lean_obj_arg out_path_str,
    b_lean_obj_arg err_path_str,
    uint64_t timeout_ms,
    uint64_t rss_cap,
    uint64_t max_cells_env
) {
    signal(SIGPIPE, SIG_IGN);

    int out_fd = open(lean_string_cstr(out_path_str), O_WRONLY | O_CREAT | O_TRUNC, 0666);
    int err_fd = open(lean_string_cstr(err_path_str), O_WRONLY | O_CREAT | O_TRUNC, 0666);
    if (out_fd < 0 || err_fd < 0) {
        if (out_fd >= 0) close(out_fd);
        if (err_fd >= 0) close(err_fd);
        return lean_io_result_mk_ok(mk_u32_str_pair(3, "cannot create scratch files"));
    }
    int null_fd = open("/dev/null", O_RDONLY);
    if (null_fd < 0) {
        close(out_fd);
        close(err_fd);
        return lean_io_result_mk_ok(mk_u32_str_pair(3, "cannot open /dev/null"));
    }

    char **argv = build_argv(prog_str, args_arr, NULL);
    if (!argv) {
        close(null_fd);
        close(out_fd);
        close(err_fd);
        return lean_io_result_mk_ok(mk_u32_str_pair(3, "out of memory"));
    }

    pid_t pid = -1;
    char err_buf[256] = {0};
    int rc = spawn_group_process(
        lean_string_cstr(prog_str), argv,
        null_fd, out_fd, err_fd,
        -1, -1,
        max_cells_env, &pid, err_buf, sizeof(err_buf)
    );
    free_argv(argv);
    close(null_fd);
    close(out_fd);
    close(err_fd);

    if (rc != 0) {
        return lean_io_result_mk_ok(mk_u32_str_pair(3, err_buf));
    }

    uint64_t start_ms = now_mono_ms();
    uint64_t polled_ms = start_ms;
    uint64_t pause_us = 1000; // 1 ms

    for (;;) {
        int status = 0;
        pid_t w = waitpid(pid, &status, WNOHANG);
        if (w == pid) {
            groups_remove(pid);
            if (WIFSIGNALED(status)) {
                int sig = WTERMSIG(status);
                return lean_io_result_mk_ok(mk_u32_str_pair(1000U + (uint32_t)sig, ""));
            }
            return lean_io_result_mk_ok(mk_u32_str_pair(0, ""));
        }
        if (w < 0) {
            if (errno == EINTR) continue;
            int e = errno;
            groups_remove(pid);
            return lean_io_result_mk_ok(mk_u32_str_pair(3, strerror(e)));
        }

        uint64_t now_ms = now_mono_ms();
        if (now_ms - start_ms >= timeout_ms) {
            kill_and_reap_group(pid);
            return lean_io_result_mk_ok(mk_u32_str_pair(1, ""));
        }
        if (rss_cap > 0 && now_ms - polled_ms >= 250) {
            polled_ms = now_ms;
            if (over_rss_pid(pid, rss_cap)) {
                kill_and_reap_group(pid);
                return lean_io_result_mk_ok(mk_u32_str_pair(2, ""));
            }
        }
        sleep_us(pause_us);
        pause_us *= 2;
        if (pause_us > 20000) pause_us = 20000; // max 20 ms
    }
}

// ============================================================================
// Batch server (`ecma-run --serve`) external object
// ============================================================================

typedef struct {
    pid_t pid;
    int stdin_fd;
    int stdout_fd;
    bool closed;
    char *buf;
    size_t buf_len;
    size_t buf_cap;
} t262_server_t;

static void server_close_fds(t262_server_t *s) {
    if (s->stdin_fd >= 0) {
        close(s->stdin_fd);
        s->stdin_fd = -1;
    }
    if (s->stdout_fd >= 0) {
        close(s->stdout_fd);
        s->stdout_fd = -1;
    }
}

static void server_finalize(void *ptr) {
    t262_server_t *s = (t262_server_t *)ptr;
    if (!s) return;
    if (!s->closed) {
        server_close_fds(s);
        kill_and_reap_group(s->pid);
        s->closed = true;
    }
    free(s->buf);
    free(s);
}

static void server_foreach(void *ptr, b_lean_obj_arg f) {
    (void)ptr;
    (void)f;
}

static lean_external_class *g_server_class = NULL;

static lean_external_class *get_server_class(void) {
    if (!g_server_class) {
        g_server_class = lean_register_external_class(server_finalize, server_foreach);
    }
    return g_server_class;
}

// Returns `Except String ServerHandle`:
// Except.error msg = ctor 0, 1 field
// Except.ok srv    = ctor 1, 1 field
static lean_obj_res mk_except_err(const char *msg) {
    lean_object *o = lean_alloc_ctor(0, 1, 0);
    lean_ctor_set(o, 0, lean_mk_string(msg));
    return o;
}

static lean_obj_res mk_except_ok(lean_obj_res val) {
    lean_object *o = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(o, 0, val);
    return o;
}

LEAN_EXPORT lean_obj_res t262_server_start(b_lean_obj_arg prog_str, b_lean_obj_arg args_arr) {
    signal(SIGPIPE, SIG_IGN);

    int in_pipe[2] = {-1, -1};
    int out_pipe[2] = {-1, -1};
    int null_fd = -1;

    if (pipe(in_pipe) != 0) {
        char msg[256];
        snprintf(msg, sizeof(msg), "%s: %s", lean_string_cstr(prog_str), strerror(errno));
        return lean_io_result_mk_ok(mk_except_err(msg));
    }
    if (pipe(out_pipe) != 0) {
        int e = errno;
        close(in_pipe[0]);
        close(in_pipe[1]);
        char msg[256];
        snprintf(msg, sizeof(msg), "%s: %s", lean_string_cstr(prog_str), strerror(e));
        return lean_io_result_mk_ok(mk_except_err(msg));
    }
    null_fd = open("/dev/null", O_WRONLY);
    if (null_fd < 0) {
        int e = errno;
        close(in_pipe[0]);
        close(in_pipe[1]);
        close(out_pipe[0]);
        close(out_pipe[1]);
        char msg[256];
        snprintf(msg, sizeof(msg), "%s: %s", lean_string_cstr(prog_str), strerror(e));
        return lean_io_result_mk_ok(mk_except_err(msg));
    }

    // Prevent pipe fds from leaking across unrelated forks in other worker threads!
    fcntl(in_pipe[1], F_SETFD, FD_CLOEXEC);
    fcntl(out_pipe[0], F_SETFD, FD_CLOEXEC);

    char **argv = build_argv(prog_str, args_arr, "--serve");
    if (!argv) {
        close(in_pipe[0]);
        close(in_pipe[1]);
        close(out_pipe[0]);
        close(out_pipe[1]);
        close(null_fd);
        return lean_io_result_mk_ok(mk_except_err("out of memory"));
    }

    pid_t pid = -1;
    char err_buf[256] = {0};
    int rc = spawn_group_process(
        lean_string_cstr(prog_str), argv,
        in_pipe[0], out_pipe[1], null_fd,
        in_pipe[1], out_pipe[0],
        0, &pid, err_buf, sizeof(err_buf)
    );
    free_argv(argv);
    close(in_pipe[0]);
    close(out_pipe[1]);
    close(null_fd);

    if (rc != 0) {
        close(in_pipe[1]);
        close(out_pipe[0]);
        char msg[512];
        snprintf(msg, sizeof(msg), "%s: %s", lean_string_cstr(prog_str), err_buf);
        return lean_io_result_mk_ok(mk_except_err(msg));
    }

    // Non-blocking read end for poll() loop
    int fl = fcntl(out_pipe[0], F_GETFL, 0);
    if (fl >= 0) {
        fcntl(out_pipe[0], F_SETFL, fl | O_NONBLOCK);
    }

    t262_server_t *srv = (t262_server_t *)calloc(1, sizeof(t262_server_t));
    srv->pid = pid;
    srv->stdin_fd = in_pipe[1];
    srv->stdout_fd = out_pipe[0];
    srv->closed = false;
    srv->buf_cap = 4096;
    srv->buf = (char *)malloc(srv->buf_cap);
    srv->buf_len = 0;

    lean_obj_res ext = lean_alloc_external(get_server_class(), srv);
    return lean_io_result_mk_ok(mk_except_ok(ext));
}

static bool write_all_fd(int fd, const char *data, size_t len) {
    size_t off = 0;
    while (off < len) {
        ssize_t n = write(fd, data + off, len - off);
        if (n > 0) {
            off += (size_t)n;
        } else if (n < 0 && errno == EINTR) {
            continue;
        } else {
            return false;
        }
    }
    return true;
}

static bool srv_buf_append(t262_server_t *s, const char *data, size_t n) {
    if (s->buf_len + n > s->buf_cap) {
        size_t ncap = s->buf_cap * 2;
        while (ncap < s->buf_len + n) ncap *= 2;
        char *nb = (char *)realloc(s->buf, ncap);
        if (!nb) return false;
        s->buf = nb;
        s->buf_cap = ncap;
    }
    memcpy(s->buf + s->buf_len, data, n);
    s->buf_len += n;
    return true;
}

// `t262_server_ask` returns `(UInt32 × Array String)`:
//   code == 0: Ok(records)
//   code == 1: Ended.unwritten
//   code == 2: Ended.died
//   code == 3: Ended.timedOut
//   code == 4: Ended.rssCap
static lean_obj_res mk_ask_result(uint32_t code, lean_obj_res arr) {
    lean_object *p = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p, 0, lean_box_uint32(code));
    lean_ctor_set(p, 1, arr);
    return p;
}

LEAN_EXPORT lean_obj_res t262_server_ask(
    b_lean_obj_arg srv_obj,
    b_lean_obj_arg req_str,
    uint64_t timeout_ms,
    uint64_t rss_cap
) {
    t262_server_t *s = (t262_server_t *)lean_get_external_data(srv_obj);
    if (s->closed || s->stdin_fd < 0 || s->stdout_fd < 0) {
        return lean_io_result_mk_ok(mk_ask_result(1, lean_mk_empty_array()));
    }

    const char *req = lean_string_cstr(req_str);
    size_t req_len = strlen(req);
    if (!write_all_fd(s->stdin_fd, req, req_len) || !write_all_fd(s->stdin_fd, "\n", 1)) {
        return lean_io_result_mk_ok(mk_ask_result(1, lean_mk_empty_array()));
    }

    uint64_t start_ms = now_mono_ms();
    uint64_t deadline_ms = start_ms + timeout_ms;
    uint64_t polled_ms = start_ms;
    lean_object *records = lean_mk_empty_array();
    char tmp[16384];

    for (;;) {
        // Scan complete lines in s->buf
        size_t start = 0;
        for (;;) {
            void *nl_ptr = memchr(s->buf + start, '\n', s->buf_len - start);
            if (!nl_ptr) break;
            size_t nl_idx = (size_t)((char *)nl_ptr - s->buf);
            size_t line_len = nl_idx - start;
            if (line_len > 0 && s->buf[start + line_len - 1] == '\r') {
                line_len--;
            }
            if (line_len == 1 && s->buf[start] == '.') {
                // End of response! Shift remaining bytes to front of buffer.
                size_t rem = s->buf_len - (nl_idx + 1);
                if (rem > 0) {
                    memmove(s->buf, s->buf + nl_idx + 1, rem);
                }
                s->buf_len = rem;
                return lean_io_result_mk_ok(mk_ask_result(0, records));
            }
            lean_object *line_obj = lean_mk_string_from_bytes(s->buf + start, line_len);
            records = lean_array_push(records, line_obj);
            start = nl_idx + 1;
        }
        if (start > 0) {
            size_t rem = s->buf_len - start;
            if (rem > 0) {
                memmove(s->buf, s->buf + start, rem);
            }
            s->buf_len = rem;
        }

        uint64_t now_ms = now_mono_ms();
        if (now_ms >= deadline_ms) {
            lean_dec(records);
            return lean_io_result_mk_ok(mk_ask_result(3, lean_mk_empty_array()));
        }
        if (rss_cap > 0 && now_ms - polled_ms >= 250) {
            polled_ms = now_ms;
            if (over_rss_pid(s->pid, rss_cap)) {
                lean_dec(records);
                return lean_io_result_mk_ok(mk_ask_result(4, lean_mk_empty_array()));
            }
        }

        uint64_t left_ms = deadline_ms - now_ms;
        uint64_t wait_ms = (rss_cap > 0 && left_ms > 250) ? 250 : left_ms;
        struct pollfd pfd;
        pfd.fd = s->stdout_fd;
        pfd.events = POLLIN;
        pfd.revents = 0;

        int pr = poll(&pfd, 1, (int)wait_ms);
        if (pr < 0 && errno == EINTR) {
            continue;
        }
        if (pr > 0 && (pfd.revents & (POLLIN | POLLHUP | POLLERR))) {
            ssize_t n = read(s->stdout_fd, tmp, sizeof(tmp));
            if (n > 0) {
                if (!srv_buf_append(s, tmp, (size_t)n)) {
                    lean_dec(records);
                    return lean_io_result_mk_ok(mk_ask_result(2, lean_mk_empty_array()));
                }
            } else if (n == 0) {
                // EOF before '.'
                lean_dec(records);
                return lean_io_result_mk_ok(mk_ask_result(2, lean_mk_empty_array()));
            } else if (errno != EINTR && errno != EAGAIN && errno != EWOULDBLOCK) {
                lean_dec(records);
                return lean_io_result_mk_ok(mk_ask_result(2, lean_mk_empty_array()));
            }
        }
    }
}

static bool wait_within_grace(pid_t pid, uint64_t grace_ms, int *out_status) {
    uint64_t t0 = now_mono_ms();
    for (;;) {
        int status = 0;
        pid_t w = waitpid(pid, &status, WNOHANG);
        if (w == pid) {
            groups_remove(pid);
            if (out_status) *out_status = status;
            return true;
        }
        if (w < 0 && errno != EINTR) {
            groups_remove(pid);
            return false;
        }
        if (now_mono_ms() - t0 >= grace_ms) {
            return false;
        }
        sleep_us(10000); // 10 ms
    }
}

LEAN_EXPORT lean_obj_res t262_server_stop(b_lean_obj_arg srv_obj) {
    t262_server_t *s = (t262_server_t *)lean_get_external_data(srv_obj);
    if (!s->closed) {
        if (s->stdin_fd >= 0) {
            close(s->stdin_fd);
            s->stdin_fd = -1;
        }
        int status = 0;
        if (!wait_within_grace(s->pid, 2000, &status)) {
            kill_and_reap_group(s->pid);
        }
        server_close_fds(s);
        s->closed = true;
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res t262_server_kill(b_lean_obj_arg srv_obj) {
    t262_server_t *s = (t262_server_t *)lean_get_external_data(srv_obj);
    if (!s->closed) {
        server_close_fds(s);
        kill_and_reap_group(s->pid);
        s->closed = true;
    }
    return lean_io_result_mk_ok(lean_box(0));
}

// Returns UInt32: 0 if none, `1000 + sig` if killed by signal `sig` within 2s grace.
LEAN_EXPORT lean_obj_res t262_server_died(b_lean_obj_arg srv_obj) {
    t262_server_t *s = (t262_server_t *)lean_get_external_data(srv_obj);
    uint32_t res = 0;
    if (!s->closed) {
        int status = 0;
        if (wait_within_grace(s->pid, 2000, &status)) {
            if (WIFSIGNALED(status)) {
                res = 1000U + (uint32_t)WTERMSIG(status);
            }
        } else {
            kill_and_reap_group(s->pid);
        }
        server_close_fds(s);
        s->closed = true;
    }
    return lean_io_result_mk_ok(lean_box_uint32(res));
}

LEAN_EXPORT lean_obj_res t262_server_over_rss(b_lean_obj_arg srv_obj, uint64_t cap) {
    t262_server_t *s = (t262_server_t *)lean_get_external_data(srv_obj);
    uint8_t over = (!s->closed && over_rss_pid(s->pid, cap)) ? 1 : 0;
    return lean_io_result_mk_ok(lean_box(over));
}
