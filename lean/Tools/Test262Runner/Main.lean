module

public import Std.Data.HashMap
public import Std.Data.TreeMap
public import Std.Data.TreeSet
public import Std.Sync.Mutex
public import Tools.Test262Runner.Posix
public import Tools.Test262Runner.Frontmatter
public import Tools.Test262Runner.Plan
public import Tools.Test262Runner.Core
public import Tools.Test262Runner.Results
public import Tools.Test262Runner.Run

@[expose] public section

namespace Tools.Test262Runner.Main

open Frontmatter (trimWs splitOnce stripPrefix?)
open Plan (Next Plan)
open Results (buildId ResultsLog)
open Run (PROGRAM defaultWarmTimeoutMs modeArgs preludeNames runArgs runTest ColdHarness RunConfig RunServers)

def USAGE : String :=
"usage: test262-runner --run PATH [options] [TESTS...]

  --run PATH          run the tests on this ecma-run (the specification's driver)
  --mode MODE         default, checked, plain (--no-accel) or plain-checked
                      (default default); expected file tests/expected/STAGE/MODE.txt
  --run-arg ARG       pass ARG to every ecma-run too (repeatable: --no-blame,
                      --max-heap MB)

options:
  --stage NAME        stage configuration tests/test262/NAME.conf (default s2)
  --test262 DIR       the test262 checkout (default external/test262)
  --timeout SECS      wall-clock limit per process (default 30)
  --expected-timeout SECS  wall-clock limit of the tests expected to time out
                      (the limit the expected file was recorded under; default --timeout)
  -j N                parallel jobs (default: half the CPUs, or $TEST262_JOBS)
  --nice N            run at this scheduling niceness, inherited by every
                      child (default 10; 0 keeps the current)
  --expected FILE     expected results (default tests/expected/NAME/MODE.txt)
  --allow-timeout FILE  tests (one per line) that may end in timeout whatever is expected
  --shard I/N         run every N-th test from the I-th (0 <= I < N)
  --tests-from FILE   run the tests FILE lists (one per line, `#` comments) in place of
                      the stage's directories, in its order; an empty list runs nothing
  --no-retry          do not rerun, alone, the wall-clock timeouts of tests not expected to time out
  --retry-timeout SECS  wall-clock limit of such a rerun (default 3x --timeout)
  --update            rewrite the expected file from this run
  --no-compare        do not compare with the expected file
  --depth N           directory depth of the summary (default 3)
  --log FILE          write `<bucket> <test> <detail>` for every test
  -v                  print every test that is not pass or skip
  --serve             run the jobs on servers (--serve): batch mode, the same outcomes
  --serve-jobs N      replace a server after N jobs (default 500; 0: never)
  --serve-max-rss-mb N  replace a server whose resident memory is over N MB
                      after a job (default 512; 0: never)
  --rss-cap-mb N      stop a job whose program's resident memory goes over N MB:
                      a timeout (`rss cap`) (default 768; 0: never)
  --results FILE      append `<test>\t<bucket>\t<ms>\t<detail>\t<cost ms>` as each test
                      completes; a run again with FILE of the same build resumes
  --stop-on-eof       stop as on SIGTERM when stdin ends (the caller's lifeline)
  --warm-timeout SECS wall-clock limit of a server's harness run (default 2x --timeout, at most 600);
                      over it, every test of that harness is a timeout
"

structure Options where
  stage : String := "s2"
  test262 : System.FilePath := "external/test262"
  timeout : UInt64 := 30
  expectedTimeout : Option UInt64 := none
  retryTimeout : Option UInt64 := none
  jobs : Nat := 4
  nice : Int32 := 10
  expected : Option System.FilePath := none
  allowTimeout : Option System.FilePath := none
  shard : Option (Nat × Nat) := none
  retry : Bool := true
  update : Bool := false
  noCompare : Bool := false
  depth : Nat := 3
  log : Option System.FilePath := none
  verbose : Bool := false
  tests : Array String := #[]
  testsFrom : Option System.FilePath := none
  serve : Bool := false
  serveJobs : Nat := 500
  serveMaxRssMb : UInt64 := 512
  rssCapMb : UInt64 := 768
  results : Option System.FilePath := none
  stopOnEof : Bool := false
  run : Option System.FilePath := none
  mode : String := "default"
  runArgs : Array String := #[]
  warmTimeout : Option UInt64 := none

/-- `I/N`, with `I < N`. -/
def parseShard (v : String) : Except String (Nat × Nat) := do
  let bad := s!"--shard {v}: expected I/N with 0 <= I < N"
  let some (iStr, nStr) := splitOnce v "/"
    | throw bad
  let some i := iStr.toNat?
    | throw bad
  let some n := nStr.toNat?
    | throw bad
  if i >= n then
    throw bad
  return (i, n)

def parseU64Opt (flag val : String) : Except String UInt64 :=
  match val.toNat? with
  | some n => .ok n.toUInt64
  | none => .error s!"{flag}: invalid number {val}"

def parseNatOpt (flag val : String) : Except String Nat :=
  match val.toNat? with
  | some n => .ok n
  | none => .error s!"{flag}: invalid number {val}"

def parseI32Opt (flag val : String) : Except String Int32 :=
  match val.toInt? with
  | some n => .ok (Int32.ofInt n)
  | none => .error s!"{flag}: invalid integer {val}"

/-- `$TEST262_JOBS`, else half the CPUs. -/
def defaultJobs : IO Nat := do
  if let some v ← IO.getEnv "TEST262_JOBS" then
    if let some n := v.toNat? then
      return n
  let cpus ← Posix.cpuCount
  return cpus.toNat / 2

inductive ParseOutcome where
  | help
  | ok (opts : Options)
  | err (msg : String)

partial def parseArgsLoop (o : Options) : List String → Except String (Option Options)
  | [] => .ok (some { o with jobs := max o.jobs 1 })
  | "-h" :: _ | "--help" :: _ => .ok none
  | "--no-retry" :: rest => parseArgsLoop { o with retry := false } rest
  | "--update" :: rest => parseArgsLoop { o with update := true } rest
  | "--no-compare" :: rest => parseArgsLoop { o with noCompare := true } rest
  | "-v" :: rest => parseArgsLoop { o with verbose := true } rest
  | "--serve" :: rest => parseArgsLoop { o with serve := true } rest
  | "--stop-on-eof" :: rest => parseArgsLoop { o with stopOnEof := true } rest
  | flag :: rest =>
    let needVal := fun (k : String → Except String Options) =>
      match rest with
      | [] => .error s!"{flag} needs a value"
      | v :: tail => do
        let o' ← k v
        parseArgsLoop o' tail
    match flag with
    | "--stage" => needVal fun v => .ok { o with stage := v }
    | "--test262" => needVal fun v => .ok { o with test262 := v }
    | "--timeout" => needVal fun v => do
      let n ← parseU64Opt "--timeout" v
      return { o with timeout := n }
    | "--expected-timeout" => needVal fun v => do
      let n ← parseU64Opt "--expected-timeout" v
      return { o with expectedTimeout := some n }
    | "-j" => needVal fun v => do
      let n ← parseNatOpt "-j" v
      return { o with jobs := n }
    | "--nice" => needVal fun v => do
      let n ← parseI32Opt "--nice" v
      return { o with nice := n }
    | "--expected" => needVal fun v => .ok { o with expected := some v }
    | "--allow-timeout" => needVal fun v => .ok { o with allowTimeout := some v }
    | "--shard" => needVal fun v => do
      let s ← parseShard v
      return { o with shard := some s }
    | "--tests-from" => needVal fun v => .ok { o with testsFrom := some v }
    | "--retry-timeout" => needVal fun v => do
      let n ← parseU64Opt "--retry-timeout" v
      return { o with retryTimeout := some n }
    | "--depth" => needVal fun v => do
      let n ← parseNatOpt "--depth" v
      return { o with depth := n }
    | "--log" => needVal fun v => .ok { o with log := some v }
    | "--serve-jobs" => needVal fun v => do
      let n ← parseNatOpt "--serve-jobs" v
      return { o with serveJobs := n }
    | "--serve-max-rss-mb" => needVal fun v => do
      let n ← parseU64Opt "--serve-max-rss-mb" v
      return { o with serveMaxRssMb := n }
    | "--rss-cap-mb" => needVal fun v => do
      let n ← parseU64Opt "--rss-cap-mb" v
      return { o with rssCapMb := n }
    | "--results" => needVal fun v => .ok { o with results := some v }
    | "--run" => needVal fun v => .ok { o with run := some v }
    | "--mode" => needVal fun v => .ok { o with mode := v }
    | "--run-arg" => needVal fun v => .ok { o with runArgs := o.runArgs.push v }
    | "--warm-timeout" => needVal fun v => do
      let n ← parseU64Opt "--warm-timeout" v
      return { o with warmTimeout := some n }
    | _ =>
      if flag.startsWith "-" then
        .error s!"unknown option {flag}"
      else
        parseArgsLoop { o with tests := o.tests.push flag } rest

def parseArgs (args : List String) : IO ParseOutcome := do
  let jobs ← defaultJobs
  match parseArgsLoop { jobs } args with
  | .ok none => return .help
  | .ok (some o) => return .ok o
  | .error e => return .err e

/-- The path of the program the tests run on, once the mode is known. -/
def driverOf (o : Options) : Except String System.FilePath := do
  if (modeArgs o.mode).isNone then
    throw s!"--mode {o.mode}: unknown mode"
  match o.run with
  | some p => return p
  | none => throw s!"give --run (the path of {PROGRAM})"

/-- A test path as given on the command line, relative to `test262/test`. -/
def testPath (arg : String) (test262 : System.FilePath) : String := Id.run do
  let arg := trimEndSlash arg
  let root := (test262 / "test").toString
  for pre in #[s!"{root}/", "external/test262/test/", "test/"] do
    if let some rest := stripPrefix? arg pre then
      return rest
  return arg

/-- The test262 commit (Bazel's checkout's REVISION, else the checkout's HEAD). -/
def test262Revision (test262 : System.FilePath) : IO String := do
  if let .ok rev ← (IO.FS.readFile (test262 / "REVISION") |>.toBaseIO) then
    if !rev.startsWith "unavailable" then
      return trimWs rev
  if let .ok out ← (IO.Process.output { cmd := "git", args := #["-C", test262.toString, "rev-parse", "HEAD"] } |>.toBaseIO) then
    if out.exitCode == 0 then
      return trimWs out.stdout
  return "(unknown revision)"

def compareArrayStrings (a b : Array String) : Ordering := Id.run do
  let n := min a.size b.size
  for i in [0:n] do
    let c := compare a[i]! b[i]!
    if c != .eq then
      return c
  return compare a.size b.size

def runRunner (o : Options) : IO (Except String Bool) := do
  let conf : System.FilePath := s!"tests/test262/{o.stage}.conf"
  let confText ← match ← (IO.FS.readFile conf |>.toBaseIO) with
    | .ok t => pure t
    | .error e => return .error s!"{conf}: {e}"
  let stage ← match Stage.parse confText with
    | .ok s => pure s
    | .error e => return .error s!"{conf}: {e}"

  if !(← (o.test262 / "test").isDir) then
    return .error s!"{o.test262}/test not found (git submodule update --init --depth 1 external/test262)"

  let programPath ← match driverOf o with
    | .ok p => pure p
    | .error e => return .error e

  if !(← programPath.pathExists) || (← programPath.isDir) then
    return .error s!"{PROGRAM} not found at {programPath}"

  let some mArgs := runArgs o.mode o.runArgs
    | return .error s!"--mode {o.mode}: unknown mode"

  let mut given := o.tests
  if let some p := o.testsFrom then
    let text ← match ← (IO.FS.readFile p |>.toBaseIO) with
      | .ok t => pure t
      | .error e => return .error s!"{p}: {e}"
    for raw in linesOf text do
      let l := trimWs ((raw.splitOn "#").headD "")
      if !l.isEmpty then
        given := given.push l

  let paths : Array String :=
    if given.isEmpty && o.testsFrom.isNone then
      stage.paths
    else
      given.map (testPath · o.test262)

  let mut tests ← match ← collectTests o.test262 paths with
    | .ok ts => pure ts
    | .error e => return .error e

  -- A test named by itself runs even under `[exclude]`.
  let mut pathsSet : Std.TreeSet String := {}
  for p in paths do
    pathsSet := pathsSet.insert p
  tests := tests.filter fun t => pathsSet.contains t || !stage.excludes t

  if let some (idx, cnt) := o.shard then
    tests := shard tests idx cnt

  if o.testsFrom.isSome then
    let mut rank : Std.HashMap String Nat := {}
    let mut k := paths.size
    while k > 0 do
      k := k - 1
      rank := rank.insert paths[k]! k
    let fallback := paths.size
    tests := tests.qsort fun a b =>
      let ra := rank[a]?.getD fallback
      let rb := rank[b]?.getD fallback
      if ra != rb then ra < rb else a < b

  let allowTimeout ← match o.allowTimeout with
    | none => pure ({} : Std.TreeSet String)
    | some p =>
      match ← (IO.FS.readFile p |>.toBaseIO) with
      | .ok t => pure (parseTestList t)
      | .error e => return .error s!"{p}: {e}"

  let expectedPath : System.FilePath :=
    o.expected.getD s!"tests/expected/{o.stage}/{o.mode}.txt"
  let mut expected ← match ← (IO.FS.readFile expectedPath |>.toBaseIO) with
    | .ok text =>
      match Expected.parse text with
      | .ok exp => pure exp
      | .error e => return .error s!"{expectedPath}: {e}"
    | .error e =>
      if o.update || o.noCompare then
        pure {}
      else
        return .error s!"{expectedPath}: {e} (run with --update to create it)"

  -- Read harness files once, and compute each test's prelude group key.
  let mut includes : Array String := #[]
  let mut harnessOf : Std.HashMap String (Array String) := {}
  for t in tests do
    if let .ok (_, fm) ← readFrontmatter o.test262 t then
      harnessOf := harnessOf.insert t (preludeNames fm)
      includes := includes ++ fm.includes

  let keyOf := fun (t : String) => harnessOf[t]?.getD #[]
  let harness ← match ← Harness.load o.test262 includes with
    | .ok h => pure h
    | .error e => return .error e

  let tmpBase ← Posix.tempDir
  let pid ← IO.Process.getPID
  let scratch : System.FilePath := System.FilePath.mk tmpBase / s!"test262-runner-{pid}"
  if let .error e ← (IO.FS.createDirAll scratch |>.toBaseIO) then
    return .error s!"{scratch}: {e}"
  Posix.stopOnSignals o.stopOnEof scratch.toString

  let canonTest262 ← match ← (IO.FS.realPath o.test262 |>.toBaseIO) with
    | .ok p => pure p
    | .error e => return .error e.toString
  let canonProgram ← match ← (IO.FS.realPath programPath |>.toBaseIO) with
    | .ok p => pure p
    | .error e => return .error e.toString

  let cold ← ColdHarness.new
  let timeoutMs := o.timeout * 1000
  let warmTimeoutMs := match o.warmTimeout with
    | some w => w * 1000
    | none => defaultWarmTimeoutMs timeoutMs

  let cfg : RunConfig := {
    test262 := canonTest262
    program := canonProgram
    args := mArgs
    timeoutMs := timeoutMs
    warmTimeoutMs := warmTimeoutMs
    cold := cold
    scratch := scratch
    stage := stage
    serve := o.serve
    serveJobs := o.serveJobs
    maxRss := o.serveMaxRssMb <<< 20
    rssCap := o.rssCapMb <<< 20
  }

  let shardStr := match o.shard with
    | some (i, n) => s!" (shard {i}/{n})"
    | none => ""
  let timeoutStr := match o.expectedTimeout with
    | some e => s!"{o.timeout}s (expected timeouts {e}s)"
    | none => s!"{o.timeout}s"
  let batchStr := if o.serve then ", batch mode" else ""
  let argsJoined := " ".intercalate cfg.args.toList
  IO.eprintln s!"test262-runner: {tests.size} tests, stage {o.stage} on {PROGRAM} {argsJoined}{shardStr}, {o.jobs} jobs, timeout {timeoutStr}{batchStr}"

  let recordedCfg : Option RunConfig := o.expectedTimeout.map fun secs =>
    { cfg with timeoutMs := secs * 1000 }
  let cfgOf := fun (test : String) =>
    match recordedCfg with
    | some r => if expected.results[test]? == some .timeout then r else cfg
    | none => cfg

  let runOne := fun (c : RunConfig) (test : String) (worker : Nat) (servers : RunServers) => do
    let t0 ← IO.monoMsNow
    let mut outcome ← runTest c harness test worker servers
    if outcome.bucket != .skip then
      let took := ((← IO.monoMsNow) - t0).toUInt64
      let ms := outcome.ms.getD took
      outcome := { outcome with ms := some ms, costMs := some took }
    return outcome

  let (log, resumedInit) ← match o.results with
    | none => pure (none, ({} : Std.TreeMap String Outcome))
    | some path => do
      let rev ← test262Revision o.test262
      let mut config := s!"stage {o.stage} test262 {rev} timeout {o.timeout} {argsJoined}"
      if o.rssCapMb > 0 then
        config := config ++ s!" rss-cap {o.rssCapMb}"
      let id ← match ← buildId #[programPath, conf] config with
        | .ok id => pure id
        | .error e => return .error e
      match ← ResultsLog.openLog path id with
      | .ok (l, rows) => pure (some l, rows)
      | .error e => return .error e

  let mut listed : Std.TreeSet String := {}
  for t in tests do
    listed := listed.insert t
  let mut resumed : Std.TreeMap String Outcome := {}
  let mut resumedCount : Nat := 0
  for (t, r) in resumedInit do
    if listed.contains t then
      resumed := resumed.insert t r
      resumedCount := resumedCount + 1

  if resumedCount > 0 then
    let pStr := o.results.map (·.toString) |>.getD ""
    IO.eprintln s!"test262-runner: resuming {pStr}: {resumedCount} of {tests.size} tests recorded for this build"

  let allCount := tests.size
  let pendingTests := tests.filter fun t => !resumed.contains t

  let startMs ← IO.monoMsNow
  let keys : Array (Array String) := pendingTests.map keyOf
  let planMu ← Std.Mutex.new (Plan.new keys o.jobs)
  let doneMu ← Std.Mutex.new (0 : Nat)
  let resultsMu ← Std.Mutex.new resumed
  let logErrMu ← Std.Mutex.new (none : Option String)
  let largeMu ← Std.Mutex.new (0 : Nat)

  let mut tasks : Array (Task (Except IO.Error Unit)) := Array.mkEmpty o.jobs
  for worker in [0:o.jobs] do
    let task ← IO.asTask (prio := .dedicated) do
      let servers ← RunServers.new
      let mut running := true
      while running do
        let mut chosen : Option Nat := none
        let mut waiting := true
        while waiting do
          let nxt ← planMu.atomically do
            modifyGet fun p =>
              let (p', n) := p.next worker
              (n, p')
          match nxt with
          | .test idx =>
            chosen := some idx
            waiting := false
          | .done =>
            chosen := none
            waiting := false
          | .wait =>
            if (← logErrMu.atomically get).isSome then
              chosen := none
              waiting := false
            else
              IO.sleep 10
        match chosen with
        | none => running := false
        | some idx =>
          let test := pendingTests[idx]!
          let outcome ← runOne (cfgOf test) test worker servers
          if outcome.bucket != .skip && outcome.bucket != .unsupported then
            let ms := outcome.ms.getD 0
            let cost := outcome.costMs.getD 0
            planMu.atomically do
              modify fun p => p.record worker ms cost
          if (← logErrMu.atomically get).isSome then
            running := false
          else
            if let some l := log then
              if let .error e ← l.append test outcome then
                logErrMu.atomically do
                  modify fun cur => match cur with | some c => some c | none => some e
            resultsMu.atomically do
              modify fun m => m.insert test outcome
            let n ← doneMu.atomically do
              modifyGet fun d => (d + 1, d + 1)
            if n % 500 == 0 then
              let secs := ((← IO.monoMsNow) - startMs).toFloat / 1000.0
              let rate := n.toFloat / secs
              IO.eprintln s!"  {n}/{pendingTests.size} ({Posix.fmtF64 secs 0}s, {Posix.fmtF64 rate 2} tests/s)"
      servers.stop
      let lrg ← servers.getLarge
      largeMu.atomically do
        modify (· + lrg)
    tasks := tasks.push task

  for task in tasks do
    let _ ← IO.wait task

  let large ← largeMu.atomically get
  if let some e ← logErrMu.atomically get then
    let _ ← (IO.FS.removeDirAll scratch |>.toBaseIO)
    return .error e

  if large > 0 then
    IO.eprintln s!"test262-runner: {large} server(s) replaced for their resident memory (over {o.serveMaxRssMb} MB)"

  let mut results ← resultsMu.atomically get

  -- Retry wall-clock timeouts alone
  if o.retry && !o.noCompare then
    let mut again : Array String := #[]
    for (t, r) in results do
      let expectedNotTimeout := match expected.results[t]? with
        | some b => b != .timeout
        | none => false
      if r.isWallClockTimeout && !allowTimeout.contains t && (o.update || expectedNotTimeout) then
        again := again.push t
    again := again.qsort fun a b =>
      match compareArrayStrings (keyOf a) (keyOf b) with
      | .lt => true
      | .gt => false
      | .eq => a < b
    if !again.isEmpty then
      let t0 ← IO.monoMsNow
      let limit := o.retryTimeout.getD (3 * o.timeout)
      let limitMs := limit * 1000
      let slow : RunConfig := {
        cfg with
        timeoutMs := limitMs
        warmTimeoutMs := max cfg.warmTimeoutMs (defaultWarmTimeoutMs limitMs)
      }
      let mut passed : Nat := 0
      let servers ← RunServers.new
      for t in again do
        let outcome ← runOne slow t 0 servers
        if let some l := log then
          if let .error e ← l.append t outcome then
            servers.stop
            let _ ← (IO.FS.removeDirAll scratch |>.toBaseIO)
            return .error e
        if outcome.bucket == .pass then
          passed := passed + 1
        results := results.insert t outcome
      servers.stop
      let retrySecs := ((← IO.monoMsNow) - t0).toFloat / 1000.0
      IO.eprintln s!"test262-runner: {again.size} wall-clock timeout(s), run again alone under {limit}s: {passed} passed ({Posix.fmtF64 retrySecs 1}s)"

  let _ ← (IO.FS.removeDirAll scratch |>.toBaseIO)
  let totalSecs := ((← IO.monoMsNow) - startMs).toFloat / 1000.0
  IO.eprintln s!"test262-runner: done in {Posix.fmtF64 totalSecs 1}s ({pendingTests.size} run, {allCount - pendingTests.size} resumed)"

  if let some logPath := o.log then
    let mut text := ""
    for (t, r) in results do
      text := text ++ s!"{r.bucket.name} {t} {r.detail}\n"
    if let .error e ← (IO.FS.writeFile logPath text |>.toBaseIO) then
      return .error s!"{logPath}: {e}"

  if let some l := log then
    if let .error e ← l.finish results then
      return .error e

  if o.verbose then
    for (t, r) in results do
      if r.bucket != .pass && r.bucket != .skip then
        IO.println s!"{padRight r.bucket.name 12} {t}  {r.detail}"

  IO.print (summary results o.depth)

  let mut ok := true
  let mut assertFailed : Array (String × Outcome) := #[]
  for (t, r) in results do
    if r.bucket == .assertFailed then
      assertFailed := assertFailed.push (t, r)
  if !assertFailed.isEmpty then
    ok := false
    IO.println s!"\n{assertFailed.size} test(s) stopped at a failed Assert (always a bug):"
    for (t, r) in assertFailed do
      IO.println s!"  {t}  {r.detail}"

  if !o.noCompare && !o.update then
    let c := compareRun expected results allowTimeout
    if !c.allowedTimeouts.isEmpty then
      let allowStr := o.allowTimeout.map (·.toString) |>.getD ""
      IO.println s!"\n{c.allowedTimeouts.size} allowed timeout(s) (--allow-timeout {allowStr}):"
      for (t, was) in c.allowedTimeouts do
        IO.println s!"  {t}  (expected {was.name})"
    if !c.regressions.isEmpty then
      IO.println s!"\n{c.regressions.size} regression(s) (expected pass):"
      for (t, _, r) in c.regressions do
        IO.println s!"  {padRight r.bucket.name 12} {t}  {r.detail}"
    if !c.unexpectedPasses.isEmpty then
      IO.println s!"\n{c.unexpectedPasses.size} unexpected pass(es) (rerun with --update to record them):"
      for (t, was) in c.unexpectedPasses do
        IO.println s!"  {t}  (expected {was.name})"
    if !c.changes.isEmpty then
      IO.println s!"\n{c.changes.size} other change(s) of bucket:"
      let shown := min c.changes.size 50
      for i in [0:shown] do
        let (t, was, now) := c.changes[i]!
        let wasStr := match was with | some b => b.name | none => "(new)"
        IO.println s!"  {t}: {wasStr} -> {now.name}"
      if c.changes.size > 50 then
        IO.println s!"  … and {c.changes.size - 50} more"
    ok := ok && c.isOk

  if o.update then
    expected := expected.update results
    let rev ← test262Revision o.test262
    let header :=
      s!"test262 expected results on {PROGRAM}, stage {o.stage}, mode {o.mode}.\n" ++
      s!"Regenerate: python3 scripts/test262.py run --mode {o.mode} --update\n" ++
      s!"test262 {rev}\n" ++
      "<bucket> <test under external/test262/test>; skipped tests are not listed."
    if let some dir := expectedPath.parent then
      if !dir.toString.isEmpty then
        if let .error e ← (IO.FS.createDirAll dir |>.toBaseIO) then
          return .error s!"{dir}: {e}"
    if let .error e ← (IO.FS.writeFile expectedPath (expected.render header) |>.toBaseIO) then
      return .error s!"{expectedPath}: {e}"
    IO.println s!"\nwrote {expectedPath}"

  return .ok ok

end Tools.Test262Runner.Main

def main (args : List String) : IO UInt32 := do
  match ← Tools.Test262Runner.Main.parseArgs args with
  | .help =>
    IO.print Tools.Test262Runner.Main.USAGE
    return 0
  | .err e =>
    IO.eprintln s!"test262-runner: {e}\n{Tools.Test262Runner.Main.USAGE}"
    return 2
  | .ok o =>
    Tools.Test262Runner.Posix.lowerPriority o.nice
    match ← Tools.Test262Runner.Main.runRunner o with
    | .ok true => return 0
    | .ok false => return 1
    | .error e =>
      IO.eprintln s!"test262-runner: {e}"
      return 2
