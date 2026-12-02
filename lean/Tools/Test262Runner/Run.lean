module

public import Std.Data.HashMap
public import Std.Data.HashSet
public import Std.Sync.Mutex
public import Tools.Test262Runner.Posix
public import Tools.Test262Runner.Frontmatter
public import Tools.Test262Runner.Core

@[expose] public section

namespace Tools.Test262Runner.Run

open Frontmatter (Frontmatter Phase trimWs splitOnce stripPrefix?)

/-- The program the tests run on, as outcomes name it. -/
def PROGRAM : String := "ecma-run"

/-- The modes: a name and ecma-run's arguments for it. -/
def MODES : Array (String × Array String) := #[
  ("default", #[]),
  ("checked", #["--checked"]),
  ("plain", #["--no-accel"]),
  ("plain-checked", #["--no-accel", "--checked"])
]

/-- The longest default warm-up limit (600s in milliseconds). -/
def WARM_CAP_MS : UInt64 := 600000

/-- The warm-up limit when none is given: twice a job's `timeout`, at most `WARM_CAP_MS`. -/
def defaultWarmTimeoutMs (timeoutMs : UInt64) : UInt64 :=
  min (timeoutMs * 2) WARM_CAP_MS

/-- The program's arguments for the mode `name`. -/
def modeArgs (name : String) : Option (Array String) :=
  (MODES.find? (fun (n, _) => n == name)).map (·.2)

/-- The program's arguments for the mode `name`: the mode's, then `extra`. -/
def runArgs (name : String) (extra : Array String) : Option (Array String) :=
  (modeArgs name).map (· ++ extra)

/-- The prelude lists whose warm-up went over a limit, each with the longest such limit. -/
structure ColdHarness where
  inner : Std.Mutex (Std.HashMap (Array String) UInt64)

namespace ColdHarness

def new : BaseIO ColdHarness := do
  let m ← Std.Mutex.new ({} : Std.HashMap (Array String) UInt64)
  return { inner := m }

def keyOf (pre : Array System.FilePath) : Array String :=
  pre.map (·.toString)

/-- Whether `pre`'s warm-up went over `limitMs` or a longer limit. -/
def over (c : ColdHarness) (pre : Array System.FilePath) (limitMs : UInt64) : BaseIO Bool := do
  let k := keyOf pre
  c.inner.atomically do
    let m ← get
    return match m[k]? with
      | some l => l >= limitMs
      | none => false

/-- `pre`'s warm-up went over `limitMs`. -/
def record (c : ColdHarness) (pre : Array System.FilePath) (limitMs : UInt64) : BaseIO Unit := do
  let k := keyOf pre
  c.inner.atomically do
    modify fun m =>
      let cur := m[k]?.getD 0
      m.insert k (max cur limitMs)

end ColdHarness

/-- How to run the tests on ecma-run. -/
structure RunConfig where
  test262 : System.FilePath
  program : System.FilePath
  args : Array String
  timeoutMs : UInt64
  warmTimeoutMs : UInt64
  cold : ColdHarness
  scratch : System.FilePath
  stage : Stage
  serve : Bool
  serveJobs : Nat
  maxRss : UInt64
  rssCap : UInt64

def hostMembers : Array String :=
  #["", "global", "detachArrayBuffer", "createRealm", "evalScript", "agent", "IsHTMLDDA"]

def hostLacks : Array String :=
  #["gc", "AbstractModuleSource"]

def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_'

def hostHook (text : String) : Option String := Id.run do
  for after in (text.splitOn "$262").drop 1 do
    let member := match stripPrefix? after "." with
      | some r => (r.takeWhile isIdentChar).toString
      | none => ""
    if !hostMembers.contains member then
      return some s!"$262.{member}"
  return none

def realmHook (text : String) : Option String := Id.run do
  for after in (text.splitOn ".").drop 1 do
    let member := (after.takeWhile isIdentChar).toString
    if hostLacks.contains member then
      return some s!"$262.{member}"
  return none

/-- Why ecma-run cannot run a test: a host hook its test host does not have. -/
def unsupportedReason (fm : Frontmatter) (source : String) (harness : String → Option String) : Option String := Id.run do
  let mut texts : Array String := #[source]
  for inc in fm.includes do
    if let some h := harness inc then
      texts := texts.push h
  for t in texts do
    if let some m := hostHook t then
      return some m
  if texts.any (fun t => containsSubstr t "$262.createRealm") then
    for t in texts do
      if let some m := realmHook t then
        return some m
  return none

/-- The outcome of a test's run in one mode, from ecma-run's result line and printed lines. -/
def outcomeOf (fm : Frontmatter) (line : String) (printed : Array String) : Outcome :=
  if let some rest := stripPrefix? line "stop: " then
    if let some what := stripPrefix? rest "unsupported " then
      Outcome.mk' .unsupported what
    else if rest.startsWith "cannot read " then
      Outcome.mk' .fail s!"ecma-run: {rest}"
    else
      let (kind, site) := (splitOnce rest " ").getD (rest, "")
      let bucket := if kind == "outOfFuel" then Bucket.fuelTimeout else Bucket.stop
      Outcome.mk' bucket (if site.isEmpty then kind else s!"{kind}:{site}")
  else if line.startsWith "normal: " then
    if let some n := fm.negative then
      Outcome.mk' .fail s!"{line}, but a {n.errorType} was expected"
    else if fm.hasFlag "async" then
      let text := "\n".intercalate (line :: printed.toList) ++ "\n"
      asyncOutcome text
    else
      Outcome.mk' .pass ""
  else if line.startsWith "throw: " then
    match fm.negative with
    | some n =>
      if throws line n.errorType then
        Outcome.mk' .pass ""
      else
        Outcome.mk' .fail s!"{line}, but a {n.errorType} was expected"
    | none => Outcome.mk' .fail line
  else if line.isEmpty then
    Outcome.mk' .fail "ecma-run: no result line"
  else
    Outcome.mk' .fail line

/-- The outcome of a run that ended by the signal `sig` without a result line. -/
def crashOutcome (sig : Int32) : Outcome :=
  Outcome.mk' .stop s!"crash:{signalName sig}"

/-- Whether a run's `bucket` leaves the test uncovered, so that its other strictness is not run. -/
def stopsCoverage (bucket : Bucket) : Bool :=
  bucket == .stop || bucket == .unsupported || bucket.isTimeout

/-- A record's text: `\\`, `\t`, `\n` unescaped. -/
def unescape (t : String) : String :=
  let rec go : List Char → List Char → List Char
    | [], acc => acc.reverse
    | '\\' :: 't' :: rest, acc => go rest ('\t' :: acc)
    | '\\' :: 'n' :: rest, acc => go rest ('\n' :: acc)
    | '\\' :: c :: rest, acc => go rest (c :: acc)
    | ['\\'], acc => ('\\' :: acc).reverse
    | c :: rest, acc => go rest (c :: acc)
  String.ofList (go t.toList [])

/-- A server's answer as `(resultLine, printedLines)`. -/
def parseRecords (records : Array String) : String × Array String := Id.run do
  let mut line := ""
  let mut printed : Array String := #[]
  for r in records do
    let (k, v) := (splitOnce r "\t").getD (r, "")
    if k == "outcome" then
      line := unescape v
    else if k == "print" then
      printed := printed.push (unescape v)
  return (line, printed)

/-- A module test whose expected error is a `parse` one: only parsed. -/
def parseOnly (fm : Frontmatter) : Bool :=
  fm.hasFlag "module" && match fm.negative with
    | some n => n.phase == .parse
    | none => false

/-- The harness files of a run, in order: `assert.js`, `sta.js`, `doneprintHandle.js` for an
`async` test, then the includes; none for a `raw` test or a module test only parsed. -/
def preludeNames (fm : Frontmatter) : Array String := Id.run do
  if fm.hasFlag "raw" || parseOnly fm then
    return #[]
  let mut names : Array String := #["assert.js", "sta.js"]
  if fm.hasFlag "async" then
    names := names.push "doneprintHandle.js"
  names := names ++ fm.includes
  let mut seen : Std.HashSet String := {}
  let mut out : Array String := #[]
  for n in names do
    if !seen.contains n then
      seen := seen.insert n
      out := out.push n
  return out

def preludes (cfg : RunConfig) (fm : Frontmatter) : Array System.FilePath :=
  let dir := cfg.test262 / "harness"
  (preludeNames fm).map fun n => dir / System.FilePath.mk n

/-- ecma-run's agent options for a test. -/
def agentArgs (fm : Frontmatter) (agents : Bool) : Array String :=
  if agents || fm.hasFlag "CanBlockIsTrue" then
    #["--can-block"]
  else
    #[]

/-- The host's options for the test at `test`. -/
def hostArgs (cfg : RunConfig) (test : System.FilePath) (fm : Frontmatter) (source : String) (pre : Array System.FilePath) : IO (Array String) := do
  let rel := (stripRootPath? (cfg.test262 / "test") test).getD test.toString
  let mut out : Array String := #[]
  if cfg.stage.webBrowserFor rel then
    out := out.push "--web-browser"
  let mut usesAgents := containsSubstr source "$262.agent"
  if !usesAgents then
    for p in pre do
      if let .ok t ← (IO.FS.readFile p |>.toBaseIO) then
        if containsSubstr t "$262.agent" then
          usesAgents := true
          break
  return out ++ agentArgs fm usesAgents

/-- ecma-run's options for how a test's file runs. -/
def sourceArgs (fm : Frontmatter) : Array String :=
  match fm.hasFlag "module", parseOnly fm with
  | true, true => #["--module", "--parse-only"]
  | true, false => #["--module"]
  | false, _ => #[]

/-- One `ecma-run --serve` instance. -/
structure ServerState where
  handle : Posix.ServerHandle
  jobs : Nat := 0
  warmed : Std.HashSet (Array String × Array String) := {}

def ServerState.fresh (s : ServerState) (preKey host : Array String) : Bool := Id.run do
  if s.jobs != 0 then
    return false
  for (w, h) in s.warmed do
    if w != preKey || h != host then
      return false
  return true

/-- A worker's ecma-run server, started when first needed. -/
structure RunServers where
  server : IO.Ref (Option ServerState)
  large : IO.Ref Nat

namespace RunServers

def new : IO RunServers := do
  let s ← IO.mkRef none
  let l ← IO.mkRef 0
  return { server := s, large := l }

def hasServer (rs : RunServers) : IO Bool := do
  return (← rs.server.get).isSome

def getLarge (rs : RunServers) : IO Nat :=
  rs.large.get

/-- Close the server's input and reap it, killed if it has not exited within `DEATH_GRACE` (2s). -/
def stop (rs : RunServers) : IO Unit := do
  if let some s ← rs.server.swap none then
    Posix.serverStop s.handle

/-- Kill the server immediately. -/
def kill (rs : RunServers) : IO Unit := do
  if let some s ← rs.server.swap none then
    Posix.serverKill s.handle

/-- The signal the server died of within `DEATH_GRACE`, else `none` (and killed). -/
def died (rs : RunServers) : IO (Option Int32) := do
  match ← rs.server.swap none with
  | none => return none
  | some s => Posix.serverDied s.handle

end RunServers

/-- The job on the worker's server; `none` when the server cannot answer it and it should fall back to a process. -/
def serveJob
    (cfg : RunConfig)
    (fm : Frontmatter)
    (file : System.FilePath)
    (pre : Array System.FilePath)
    (dir : System.FilePath)
    (host : Array String)
    (slot : Nat)
    (servers : RunServers) : IO (Option (Outcome × UInt64)) := do
  let mut opts := ""
  for a in host do
    opts := opts ++ s!"{a} "
  for p in pre do
    opts := opts ++ s!"--prelude {p} "
  let warm := s!"{opts}--module-dir {dir}"
  let mut job := ""
  for a in sourceArgs fm do
    job := job ++ s!" {a}"
  let f0 := file.toString
  let f1 := s!"{warm}{job}"

  -- OPTIONS split at spaces: a path with one runs as a process.
  let hasSpace := pre.any (fun p => containsSubstr p.toString " ") || containsSubstr dir.toString " "
  let hasTabOrNl := fun (s : String) => containsSubstr s "\t" || containsSubstr s "\n"
  if hasSpace || hasTabOrNl f0 || hasTabOrNl f1 then
    return none

  let limitOutcome := fun (what : String) (took : UInt64) =>
    some (Outcome.mk' .timeout s!"{PROGRAM}: {what}", took)

  let preKey := pre.map (·.toString)
  let curSrv ← servers.server.get
  let warmed := match curSrv with
    | some s => s.warmed.contains (preKey, host)
    | none => false

  if !pre.isEmpty && !warmed && (← cfg.cold.over pre cfg.warmTimeoutMs) then
    return limitOutcome "harness: wall clock" 0

  if (← servers.server.get).isNone then
    match ← Posix.serverStart cfg.program.toString cfg.args with
    | .ok h => servers.server.set (some { handle := h })
    | .error _ => return none

  if !pre.isEmpty && !warmed then
    let empty := cfg.scratch / s!"{slot}.warm.js"
    if let .error _ ← (IO.FS.writeFile empty "" |>.toBaseIO) then
      return none
    let some s ← servers.server.get
      | return none
    let isFresh := s.fresh preKey host
    match ← Posix.serverAsk s.handle s!"{empty}\t{warm}" cfg.warmTimeoutMs cfg.rssCap with
    | .ok _ =>
      servers.server.set (some { s with warmed := s.warmed.insert (preKey, host) })
    | .error .timedOut =>
      servers.kill
      cfg.cold.record pre cfg.warmTimeoutMs
      return limitOutcome "harness: wall clock" 0
    | .error .rssCap =>
      if isFresh then
        servers.kill
        return limitOutcome "harness: rss cap" 0
      else
        servers.kill
        return none
    | .error _ =>
      servers.kill
      return none

  let some s ← servers.server.get
    | return none
  let isFresh := s.fresh preKey host
  let t0 ← IO.monoMsNow
  let answer ← Posix.serverAsk s.handle s!"{f0}\t{f1}" cfg.timeoutMs cfg.rssCap
  let took := ((← IO.monoMsNow) - t0).toUInt64

  match answer with
  | .ok records =>
    let (line, printed) := parseRecords records
    let o := outcomeOf fm line printed
    let jobs' := s.jobs + 1
    let isLarge ← Posix.serverOverRss s.handle cfg.maxRss
    if isLarge then
      servers.large.modify (· + 1)
    servers.server.set (some { s with jobs := jobs' })
    if (cfg.serveJobs > 0 && jobs' >= cfg.serveJobs) || isLarge then
      servers.stop
    return some (o, took)
  | .error .timedOut =>
    servers.kill
    return limitOutcome "wall clock" took
  | .error .rssCap =>
    if isFresh then
      servers.kill
      return limitOutcome "rss cap" took
    else
      servers.kill
      return none
  | .error .died =>
    match ← servers.died with
    | some sig => return some (crashOutcome sig, took)
    | none => return none
  | .error .unwritten =>
    servers.kill
    return none

/-- Run a test (the file `test`) in one mode (`strict`) on ecma-run. -/
def runMode
    (cfg : RunConfig)
    (fm : Frontmatter)
    (source : String)
    (test : System.FilePath)
    (strict : Bool)
    (slot : Nat)
    (servers : RunServers) : IO (Outcome × UInt64) := do
  let dir := test.parent.getD test
  let file ←
    if fm.hasFlag "module" then
      pure test
    else do
      let f := cfg.scratch / s!"{slot}.js"
      let text := if strict then s!"\"use strict\";\n{source}" else source
      match ← (IO.FS.writeFile f text |>.toBaseIO) with
      | .ok () => pure f
      | .error e => return (Outcome.mk' .fail s!"scratch: {e}", 0)

  let pre := preludes cfg fm
  let host ← hostArgs cfg test fm source pre
  if cfg.serve then
    if let some r ← serveJob cfg fm file pre dir host slot servers then
      return r

  let mut args : Array String := cfg.args ++ host
  for p in pre do
    args := args.push "--prelude"
    args := args.push p.toString
  args := args.push "--module-dir"
  args := args.push dir.toString
  args := args ++ sourceArgs fm
  args := args.push file.toString

  let outPath := cfg.scratch / s!"{slot}.out"
  let errPath := cfg.scratch / s!"{slot}.err"
  let maxCellsEnv ←
    if cfg.rssCap > 0 then
      match ← IO.getEnv "ECMA_SNAPSHOT_MAX_CELLS" with
      | none => pure (max (cfg.rssCap / 1500) 1)
      | some _ => pure 0
    else
      pure 0

  let t0 ← IO.monoMsNow
  let ran ← Posix.runWithTimeout cfg.program.toString args outPath.toString errPath.toString cfg.timeoutMs cfg.rssCap maxCellsEnv
  let took := ((← IO.monoMsNow) - t0).toUInt64
  let o ← match ran with
    | .timedOut => pure (Outcome.mk' .timeout s!"{PROGRAM}: wall clock")
    | .rssCap => pure (Outcome.mk' .timeout s!"{PROGRAM}: rss cap")
    | .error e => pure (Outcome.mk' .fail s!"{PROGRAM}: {e}")
    | .exited sig => do
      let stdout ← match ← (IO.FS.readFile outPath |>.toBaseIO) with
        | .ok s => pure s
        | .error _ => pure ""
      let ls := linesOf stdout
      let line := trimWs (ls[0]?.getD "")
      let printed := if ls.size > 1 then ls.extract 1 ls.size else #[]
      match sig with
      | some s =>
        if line.isEmpty then
          pure (crashOutcome s)
        else
          pure (outcomeOf fm line printed)
      | none => pure (outcomeOf fm line printed)
  return (o, took)

/-- Run one test (`test` relative to `test262/test`) on ecma-run in every mode its flags ask for. -/
def runTest (cfg : RunConfig) (harness : Harness) (test : String) (slot : Nat) (servers : RunServers) : IO Outcome := do
  let (source, fm) ← match ← readFrontmatter cfg.test262 test with
    | .ok x => pure x
    | .error e => return Outcome.mk' .fail s!"frontmatter: {e}"
  if let some reason := skipReason cfg.stage fm then
    return Outcome.mk' .skip reason
  if let some what := unsupportedReason fm source (fun i => harness.get? i) then
    return Outcome.mk' .unsupported what

  let modes : Array Bool :=
    if fm.hasFlag "module" then
      #[true]
    else if fm.hasFlag "raw" || fm.hasFlag "noStrict" then
      #[false]
    else if fm.hasFlag "onlyStrict" then
      #[true]
    else
      #[false, true]

  let mut worst := Outcome.mk' .pass ""
  let mut totalMs : UInt64 := 0
  for strict in modes do
    if stopsCoverage worst.bucket then
      break
    let (o, took) ← runMode cfg fm source (cfg.test262 / "test" / test) strict slot servers
    totalMs := totalMs + took
    if o.bucket > worst.bucket then
      let label :=
        if fm.hasFlag "module" then "module"
        else if strict then "strict"
        else "non-strict"
      worst := Outcome.mk' o.bucket s!"{label}: {o.detail}"
  return { worst with ms := some totalMs }

end Tools.Test262Runner.Run
