#!/usr/bin/env python3
"""The quick check: a handful of programs on ecma-run, each within a time and a memory limit.

    python3 scripts/quick_check.py [--run .lake/build/bin/ecma-run] [--update] [-- ECMA-RUN-OPTIONS]

Each tests/quick/NAME.js runs with JS_TRACE_STEPS=1. Its result line, printed lines, exit status, the digest
of the steps it entered (each trace line's section and step number, not its text) and the cells its store
ends with (the store only grows, so this is what it allocated) must be tests/quick/NAME.expected; `--update`
rewrites those. A run over SECONDS of wall clock or MEGABYTES of resident memory is killed and fails.
Then lean/Ecma (outside Gen/) is checked to hold no theorem, tactic, or partial or unsafe definition, and
library boundaries (`Ecma`, `SpecTec`, `Tools`) are verified.
Then, with a current `.lake/build/bin/spectec`, regenerating from `spec/spectec/` writes the same
`lean/Ecma/Gen`, `lean/Ecma/Grammar/Gen`, and `tests/parser/grammar_index.txt` byte for byte, and
`spectec roundtrip` passes (the text's half of the bijection).
Then the data's half: `ecma-print` (`lean/Tools/SpecPrint`) verifies that every generated id table in
`Ecma.Gen` and `Ecma.Grammar.Gen` is strictly sorted, unique, and matches `tests/parser/grammar_index.txt`,
and prints every structured `.spectec` file back byte for byte against disk.
Then `spectec-html check` (`lean/SpecTec/Html`) verifies the bidirectional `spec.html` ↔ SpecTec splice
byte for byte, and `scripts/law_quotes.py` checks every law's quotation against `spec.html`.
Last, the end-to-end cases of tests/run that use the driver's options (a `// module:` or `// args:` header)
are run against their own expectations (`scripts/js_run_test.py --driver-cases --jobs 3`); `--all-run-tests`
runs all of tests/run instead.
"""

import argparse
import hashlib
import re
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import build_wasm
import spec_text

ROOT = Path(__file__).resolve().parent.parent
SECONDS = 5.0
MEGABYTES = 1024


def rss_mb(pid: int) -> float:
    r = subprocess.run(["ps", "-o", "rss=", "-p", str(pid)], capture_output=True, text=True)
    return int(r.stdout.strip() or 0) / 1024


def run(cmd: list[str]) -> tuple[str, float, float, str | None]:
    """The record of a run, its seconds, its peak megabytes, and why it was killed (if it was)."""
    t0 = time.monotonic()
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env={"JS_TRACE_STEPS": "1"})
    peak, killed = 0.0, None

    def watch() -> None:
        nonlocal peak, killed
        while p.poll() is None:
            peak = max(peak, rss_mb(p.pid))
            if peak > MEGABYTES:
                killed = f"over {MEGABYTES} MB"
            elif time.monotonic() - t0 > SECONDS:
                killed = f"over {SECONDS:g} s"
            if killed:
                p.kill()
                return
            time.sleep(0.05)

    w = threading.Thread(target=watch)
    w.start()
    out, err = p.communicate()
    w.join()
    steps = hashlib.md5()
    n = 0
    cells = "-"
    for line in err.decode(errors="replace").splitlines():
        if line.startswith("cells\t"):
            cells = line.split("\t")[1]
            continue
        f = line.split(" ")
        if len(f) >= 2 and f[1].endswith("."):
            steps.update(f"{f[0]} {f[1]}\n".encode())
            n += 1
    rec = f"{out.decode(errors='replace')}exit {p.returncode}\nsteps {n} {steps.hexdigest()}\ncells {cells}\n"
    return rec, time.monotonic() - t0, peak, killed


# What the specification's library must not contain: it is definitions and stated laws only.
FORBIDDEN = re.compile(
    r":= by\b|\bby (simp|omega|decide|exact|rfl|cases|intro|intros|induction|unfold|constructor|funext|rw|apply|"
    r"native_decide|grind|all_goals)\b|^\s*(theorem|lemma|decreasing_by|termination_by|initialize)\b|"
    r"^\s*(private |protected )?(partial|unsafe) def|@\[(csimp|implemented_by)|\bsorry\b|\bdbgTrace\b|\boutOfFuel\b"
)


def spec_is_plain() -> list[str]:
    """Check `lean/Ecma` purity and library import boundaries across `Ecma`, `SpecTec`, and `Tools`."""
    bad = []
    bad_ecma_imp = re.compile(r"^(?:public\s+|private\s+)?import\s+(?:all\s+)?(?:Engine|Debugger|SpecTec|Tools)\b")
    bad_spectec_imp = re.compile(r"^(?:public\s+|private\s+)?import\s+(?:all\s+)?(?:Unicode|Ecma|Engine|Debugger|Tools)\b")
    bad_ecma_tools_imp = re.compile(r"^(?:public\s+|private\s+)?import\s+(?:all\s+)?(?:Engine|Debugger|SpecTec)\b")
    bad_runner_imp = re.compile(r"^(?:public\s+|private\s+)?import\s+(?:all\s+)?(?:Unicode|Ecma|Engine|Debugger|SpecTec|Tools\.(?!Test262Runner\b))")
    bad_wasmemit_imp = re.compile(r"^(?:public\s+|private\s+)?import\s+(?:all\s+)?(?:Unicode|Ecma|Engine|Debugger|SpecTec|Tools\.(?!WasmEmit\b))")
    for f in sorted((ROOT / "lean/Ecma").rglob("*.lean")):
        for n, line in enumerate(f.read_text().splitlines(), 1):
            if bad_ecma_imp.search(line):
                bad.append(f"{f.relative_to(ROOT)}:{n}: forbidden import: {line.strip()[:100]}")
            elif "Gen" not in f.parts and FORBIDDEN.search(line) and not line.lstrip().startswith(("--", "/--")):
                bad.append(f"{f.relative_to(ROOT)}:{n}: {line.strip()[:100]}")
    for f in sorted((ROOT / "lean/SpecTec").rglob("*.lean")):
        for n, line in enumerate(f.read_text().splitlines(), 1):
            if bad_spectec_imp.search(line):
                bad.append(f"{f.relative_to(ROOT)}:{n}: forbidden import: {line.strip()[:100]}")
    for f in sorted((ROOT / "lean/Tools").rglob("*.lean")):
        pat = (
            bad_runner_imp
            if "Test262Runner" in f.parts
            else bad_wasmemit_imp
            if "WasmEmit" in f.parts
            else bad_ecma_tools_imp
        )
        for n, line in enumerate(f.read_text().splitlines(), 1):
            if pat.search(line):
                bad.append(f"{f.relative_to(ROOT)}:{n}: forbidden import: {line.strip()[:100]}")
    return bad


def no_native_decide() -> list[str]:
    """No Lean file under lean/ uses `native_decide`."""
    pat = re.compile(r"\bnative_decide\b")
    bad = []
    for f in sorted((ROOT / "lean").rglob("*.lean")):
        text = re.sub(r"/-.*?-/", lambda m: "\n" * m.group(0).count("\n"), f.read_text(), flags=re.S)
        for n, line in enumerate(text.splitlines(), 1):
            code = line.split("--", 1)[0]
            if pat.search(code):
                bad.append(f"{f.relative_to(ROOT)}:{n}: {line.strip()[:100]}")
    return bad


def ids_regenerated() -> tuple[list[str], str]:
    """Regenerating (`.lake/build/bin/spectec`, if current) writes `lean/Ecma/Gen`, `lean/Ecma/Grammar/Gen`,
    and `tests/parser/grammar_index.txt` byte-for-byte as they are, and `spectec roundtrip` passes."""
    spectec = ROOT / ".lake/build/bin/spectec"
    spec_dir = ROOT / "spec/spectec"
    if not build_wasm.exe_current(spectec, "SpecTec.Main"):
        return [], "skipped: .lake/build/bin/spectec is missing or older than its sources (lake build spectec)"
    with tempfile.TemporaryDirectory() as tmp:
        tdir = Path(tmp)
        lean_out = tdir / "lean"
        gi_out = tdir / "grammar_index.txt"
        r = subprocess.run(
            [str(spectec), f"--spec-dir={spec_dir}", "emit", f"--lean-dir={lean_out}", f"--grammar-index={gi_out}"],
            capture_output=True,
            text=True,
        )
        if r.returncode != 0:
            return [f"spectec emit failed: {r.stderr.strip()[-300:]}"], "regenerated"
        bad = []
        for d, out in (
            (ROOT / "lean/Ecma/Gen", lean_out / "Ecma/Gen"),
            (ROOT / "lean/Ecma/Grammar/Gen", lean_out / "Ecma/Grammar/Gen"),
        ):
            new = {f.name for f in out.glob("*.lean")}
            old = {f.name for f in d.glob("*.lean")}
            bad += [f"{d.relative_to(ROOT)}/{n}: not what regenerating writes" for n in sorted(new ^ old)]
            bad += [
                f"{d.relative_to(ROOT)}/{n}: not what regenerating writes"
                for n in sorted(new & old)
                if (out / n).read_bytes() != (d / n).read_bytes()
            ]
        if gi_out.read_bytes() != (ROOT / "tests/parser/grammar_index.txt").read_bytes():
            bad.append("tests/parser/grammar_index.txt: not what regenerating writes")
        r = subprocess.run([str(spectec), f"--spec-dir={spec_dir}", "roundtrip"], capture_output=True, text=True)
        if r.returncode != 0:
            bad.append("spectec roundtrip failed: " + " | ".join((r.stderr.strip() or r.stdout.strip()).splitlines()[-3:]))
        return bad[:20], "regenerated, and spectec roundtrip"


def html_bijection() -> tuple[list[str], str]:
    """If .lake/build/bin/spectec-html is built and current, verify spec/spectec + spec/html <-> spec.html."""
    bin_path = ROOT / ".lake/build/bin/spectec-html"
    if not build_wasm.exe_current(bin_path, "SpecTec.Html.Main"):
        return [], "skipped: .lake/build/bin/spectec-html is missing or older than its sources (lake build spectec-html)"
    html_path = spec_text.resolve(None)
    r = subprocess.run(
        [
            str(bin_path),
            f"--spec-dir={ROOT / 'spec/spectec'}",
            f"--meta-dir={ROOT / 'spec/html'}",
            f"--spec={html_path}",
            "check",
        ],
        capture_output=True,
        text=True,
    )
    out = (r.stdout + r.stderr).strip()
    if r.returncode != 0:
        detail = " | ".join(out.splitlines()[-3:])
        return [f"html bijection failed: {detail}"], "spec/html"
    tail = (out.splitlines() or ["ok"])[-1]
    return [], tail


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--run", default=str(ROOT / ".lake/build/bin/ecma-run"))
    ap.add_argument("--print", default=str(ROOT / ".lake/build/bin/ecma-print"), help="ecma-print ID and bijection checker")
    ap.add_argument("--update", action="store_true")
    ap.add_argument("--all-run-tests", action="store_true", help="run all of tests/run, not only the driver's cases")
    ap.add_argument("rest", nargs="*", help="options passed to ecma-run")
    a = ap.parse_args()
    bad = 0
    for js in sorted((ROOT / "tests/quick").glob("*.js")):
        rec, secs, peak, killed = run([a.run, "--stats", *a.rest, str(js)])
        exp = js.with_suffix(".expected")
        if a.update and not killed:
            exp.write_text(rec)
        ok = not killed and exp.exists() and exp.read_text() == rec
        why = killed or ("" if ok else "differs from " + exp.name)
        print(f"{'ok  ' if ok else 'FAIL'} {js.name:14} {secs:5.2f} s {peak:6.0f} MB  {why}")
        bad += not ok
    plain = spec_is_plain()
    for line in plain:
        print("FAIL not plain:", line)
    print(f"{'FAIL' if plain else 'ok  '} lean/Ecma has no theorems, tactics, partial or unsafe definitions")
    no_nd = no_native_decide()
    for line in no_nd:
        print("FAIL native_decide:", line)
    print(f"{'FAIL' if no_nd else 'ok  '} lean/ has no native_decide")
    pc = subprocess.run([a.run, "--check-pins"], capture_output=True, text=True)
    for line in (pc.stdout + pc.stderr).splitlines():
        print(line)
    if pc.returncode != 0 and not any(l.startswith("FAIL") for l in (pc.stdout + pc.stderr).splitlines()):
        print(f"FAIL pins check exited {pc.returncode}")
    regen, how = ids_regenerated()
    for line in regen:
        print("FAIL ids:", line)
    print(f"{'FAIL' if regen else 'ok  '} regenerating writes the generated modules as they are ({how})")
    t0 = time.monotonic()
    b = subprocess.run(
        [a.print, f"--spec-dir={ROOT / 'spec/spectec'}", f"--grammar-index={ROOT / 'tests/parser/grammar_index.txt'}"],
        capture_output=True,
        text=True,
    )
    b_lines = (b.stdout + b.stderr).splitlines()
    for line in b_lines[:-1]:
        if line.startswith(("ok", "FAIL", "  ", "...")):
            print(line)
    tail = (b_lines or ["no output"])[-1]
    print(f"{'' if tail.startswith(('ok', 'FAIL')) else 'FAIL '}{tail} ({time.monotonic() - t0:.1f} s)")
    hb_bad, hb_msg = html_bijection()
    for line in hb_bad:
        print("FAIL html bijection:", line)
    print(f"{'FAIL' if hb_bad else 'ok  '} html bijection ({hb_msg})")
    q = subprocess.run([sys.executable, str(ROOT / "scripts/law_quotes.py")], capture_output=True, text=True)
    print(q.stdout.rstrip())
    rt = subprocess.run([sys.executable, str(ROOT / "scripts/js_run_test.py"), "--run", a.run, "--jobs", "3",
                         *([] if a.all_run_tests else ["--driver-cases"])], cwd=ROOT, capture_output=True, text=True)
    for line in rt.stdout.splitlines():
        if line.startswith(("FAIL", "not ")):
            print(line)
    tail = rt.stdout.rstrip().splitlines()[-1:] or ["no output"]
    print(f"{'FAIL' if rt.returncode else 'ok  '} tests/run{'' if a.all_run_tests else ' (the driver cases)'}: {tail[0]}")
    return 1 if bad or plain or no_nd or pc.returncode or regen or b.returncode or hb_bad or q.returncode or rt.returncode else 0


if __name__ == "__main__":
    sys.exit(main())
