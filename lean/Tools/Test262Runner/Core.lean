module

public import Std.Data.HashMap
public import Std.Data.HashSet
public import Std.Data.TreeMap
public import Std.Data.TreeSet
public import Tools.Test262Runner.Posix
public import Tools.Test262Runner.Frontmatter

@[expose] public section

namespace Tools.Test262Runner

open Frontmatter (Frontmatter Phase trimWs trimEndWs splitOnce stripPrefix?)

/-- Split `text` into lines matching Rust's `str::lines()` (`\n` and `\r\n`, no trailing empty item after final `\n`). -/
def linesOf (text : String) : Array String := Id.run do
  if text.isEmpty then
    return #[]
  let raw := (text.splitOn "\n").toArray
  let raw :=
    if raw.size > 0 && raw[raw.size - 1]! == "" then
      raw.pop
    else
      raw
  return raw.map fun l =>
    if l.endsWith "\r" then (l.dropEnd 1).toString else l

def containsSubstr (s pat : String) : Bool :=
  if pat.isEmpty then true else (s.splitOn pat).length > 1

def padRight (s : String) (width : Nat) : String :=
  let len := s.length
  if len >= width then s else s ++ String.ofList (List.replicate (width - len) ' ')

def padLeft (s : String) (width : Nat) : String :=
  let len := s.length
  if len >= width then s else String.ofList (List.replicate (width - len) ' ') ++ s

def trimEndSlash (s : String) : String :=
  (s.dropEndWhile (· == '/')).toString

/-- Where a test ends up. Ordered by how bad it is: two runs of one test
(non-strict and strict) combine to the worse bucket. -/
inductive Bucket where
  | pass
  | skip
  | unsupported
  | stop
  | timeout
  | fuelTimeout
  | fail
  | assertFailed
  deriving Repr, BEq, DecidableEq, Ord, Hashable, Inhabited

namespace Bucket

def severity : Bucket → Nat
  | .pass => 0
  | .skip => 1
  | .unsupported => 2
  | .stop => 3
  | .timeout => 4
  | .fuelTimeout => 5
  | .fail => 6
  | .assertFailed => 7

instance : LT Bucket where
  lt a b := a.severity < b.severity

instance : LE Bucket where
  le a b := a.severity ≤ b.severity

instance (a b : Bucket) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.severity < b.severity))

instance (a b : Bucket) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.severity ≤ b.severity))

def all : Array Bucket :=
  #[.pass, .fail, .unsupported, .stop, .assertFailed, .timeout, .fuelTimeout, .skip]

def name : Bucket → String
  | .pass => "pass"
  | .skip => "skip"
  | .unsupported => "unsupported"
  | .stop => "stop"
  | .timeout => "timeout"
  | .fuelTimeout => "timeout(fuel)"
  | .fail => "fail"
  | .assertFailed => "assertFailed"

def fromName (s : String) : Option Bucket :=
  all.find? (fun b => b.name == s)

/-- A timeout of either kind, wall clock or fuel. -/
def isTimeout : Bucket → Bool
  | .timeout | .fuelTimeout => true
  | _ => false

end Bucket

/-- A test's result: its bucket, a one-line reason, and the milliseconds its runs took. -/
structure Outcome where
  bucket : Bucket
  detail : String
  ms : Option UInt64 := none
  /-- The milliseconds of the test's work, its servers' starts and harness runs included. -/
  costMs : Option UInt64 := none
  deriving Repr, BEq, DecidableEq, Inhabited

def Outcome.mk' (bucket : Bucket) (detail : String) : Outcome :=
  { bucket, detail, ms := none, costMs := none }

/-- A `timeout` by the wall-clock limit (not the rss cap, not `timeout(fuel)`). -/
def Outcome.isWallClockTimeout (o : Outcome) : Bool :=
  o.bucket == .timeout && o.detail.endsWith "wall clock"

/-- A stage's configuration file (`tests/test262/<stage>.conf`). -/
structure Stage where
  paths : Array String := #[]
  exclude : Array String := #[]
  features : Std.HashSet String := {}
  skipFeatures : Std.HashSet String := {}
  skipFlags : Std.HashSet String := {}
  webBrowser : Bool := false
  webBrowserPaths : Array String := #[]
  deriving Inhabited

namespace Stage

def parse (text : String) : Except String Stage := do
  let mut stage : Stage := {}
  let mut sectionName : String := ""
  let lines := linesOf text
  for n in [0:lines.size] do
    let raw := lines[n]!
    let line := trimWs ((raw.splitOn "#").headD "")
    if line.isEmpty then
      continue
    if line.startsWith "[" && line.endsWith "]" then
      sectionName := ((line.drop 1).dropEnd 1).toString
      continue
    match sectionName with
    | "paths" => stage := { stage with paths := stage.paths.push line }
    | "exclude" => stage := { stage with exclude := stage.exclude.push (trimEndSlash line) }
    | "skip-features" => stage := { stage with skipFeatures := stage.skipFeatures.insert line }
    | "host" =>
      if line == "web-browser" then
        stage := { stage with webBrowser := true }
      else
        throw s!"line {n + 1}: entry outside a known section"
    | "web-browser-paths" =>
      stage := { stage with webBrowserPaths := stage.webBrowserPaths.push (trimEndSlash line) }
    | "features" => stage := { stage with features := stage.features.insert line }
    | "skip-flags" => stage := { stage with skipFlags := stage.skipFlags.insert line }
    | _ => throw s!"line {n + 1}: entry outside a known section"
  return stage

/-- Whether `test` (relative to `test262/test`) lies under `[exclude]`. -/
def excludes (s : Stage) (test : String) : Bool :=
  s.exclude.any fun x => test == x || test.startsWith (x ++ "/")

/-- Whether `test` (relative to `test262/test`) runs on the web-browser host. -/
def webBrowserFor (s : Stage) (test : String) : Bool :=
  s.webBrowser || s.webBrowserPaths.any fun p => test == p || test.startsWith (p ++ "/")

end Stage

/-- The harness files, read once. -/
structure Harness where
  files : Std.HashMap String String := {}
  deriving Inhabited

namespace Harness

/-- Read `assert.js`, `sta.js`, `doneprintHandle.js` and every file a test includes. -/
def load (test262 : System.FilePath) (names : Array String) : IO (Except String Harness) := do
  let mut files : Std.HashMap String String := {}
  let always := #["assert.js", "sta.js", "doneprintHandle.js"] ++ names
  for name in always do
    if files.contains name then
      continue
    let path := test262 / "harness" / name
    match ← (IO.FS.readFile path |>.toBaseIO) with
    | .ok text => files := files.insert name text
    | .error e => return .error s!"{path}: {e}"
  return .ok { files }

def get? (h : Harness) (name : String) : Option String :=
  h.files[name]?

end Harness

/-- Strip path prefix `root` from `path`, returning `some rel` with `/` separators. -/
def stripRootPath? (root path : System.FilePath) : Option String :=
  let r := trimEndSlash (root.toString.replace "\\" "/")
  let p := path.toString.replace "\\" "/"
  if p == r then
    some ""
  else
    stripPrefix? p (r ++ "/")

partial def walkTests (root dir : System.FilePath) (acc : Array String) : IO (Except String (Array String)) := do
  let entries ← match ← (dir.readDir |>.toBaseIO) with
    | .ok es => pure es
    | .error e => return .error s!"{dir}: {e}"
  let mut out := acc
  for entry in entries do
    let p := entry.path
    if ← p.isDir then
      match ← walkTests root p out with
      | .ok next => out := next
      | .error e => return .error e
    else if let some rel := stripRootPath? root p then
      out := out.push rel
  return .ok out

def sortAndDedupStrings (arr : Array String) : Array String := Id.run do
  let sorted := arr.qsort (· < ·)
  let mut out : Array String := Array.mkEmpty sorted.size
  for s in sorted do
    if out.isEmpty || out[out.size - 1]! != s then
      out := out.push s
  return out

/-- Every test file under `paths` (relative to `test262/test`), sorted, as paths relative to `test262/test`.
`_FIXTURE` files are not tests. -/
def collectTests (test262 : System.FilePath) (paths : Array String) : IO (Except String (Array String)) := do
  let root := test262 / "test"
  let mut out : Array String := #[]
  for p in paths do
    let full := root / p
    if !(← full.pathExists) then
      return .error s!"{full}: no such test file or directory"
    else if ← full.isDir then
      match ← walkTests root full out with
      | .ok next => out := next
      | .error e => return .error e
    else
      out := out.push p
  let filtered := out.filter fun p => p.endsWith ".js" && !containsSubstr p "_FIXTURE"
  return .ok (sortAndDedupStrings filtered)

/-- Shard `index` of `count` (`0 <= index < count`) of the sorted `tests`: every `count`-th test, from the `index`-th. -/
def shard (tests : Array String) (index count : Nat) : Array String := Id.run do
  let mut out : Array String := #[]
  for i in [0:tests.size] do
    if i % count == index then
      out := out.push tests[i]!
  return out

/-- A list of tests, one per line, `#` comments. -/
def parseTestList (text : String) : Std.TreeSet String := Id.run do
  let mut out : Std.TreeSet String := {}
  for raw in linesOf text do
    let l := trimWs ((raw.splitOn "#").headD "")
    if !l.isEmpty then
      out := out.insert l
  return out

/-- Read a test's frontmatter. -/
def readFrontmatter (test262 : System.FilePath) (test : String) : IO (Except String (String × Frontmatter)) := do
  let path := test262 / "test" / test
  match ← (IO.FS.readFile path |>.toBaseIO) with
  | .error e => return .error s!"{path}: {e}"
  | .ok source =>
    match Frontmatter.parse source with
    | .ok fm => return .ok (source, fm)
    | .error e => return .error e

/-- Why a test is skipped, if it is. -/
def skipReason (stage : Stage) (fm : Frontmatter) : Option String := Id.run do
  if let some flag := fm.flags.find? (fun f => stage.skipFlags.contains f) then
    return some s!"flag {flag}"
  if let some n := fm.negative then
    if n.phase == .resolution && stage.skipFlags.contains "module" then
      return some "negative phase resolution (modules)"
  let missing := fm.features.filter fun f =>
    if stage.features.contains "*" then
      stage.skipFeatures.contains f
    else
      !stage.features.contains f
  if !missing.isEmpty then
    let sorted := missing.qsort (· < ·)
    return some s!"feature {", ".intercalate sorted.toList}"
  return none

/-- The outcome of an `async` test whose Script completed normally. -/
def asyncOutcome (stdout : String) : Outcome := Id.run do
  let ls := linesOf stdout
  for i in [1:ls.size] do
    let printed := trimEndWs ls[i]!
    if printed == "Test262:AsyncTestComplete" then
      return Outcome.mk' .pass ""
    if let some failure := stripPrefix? printed "Test262:AsyncTestFailure:" then
      return Outcome.mk' .fail s!"async: {failure}"
  return Outcome.mk' .fail "async: $DONE was not called"

def nativeErrors : Array String :=
  #["Error", "EvalError", "RangeError", "ReferenceError", "SyntaxError", "TypeError", "URIError", "AggregateError"]

/-- Whether the `throw: <value>` line shows an error of `errorType`. -/
def throws (line errorType : String) : Bool :=
  match stripPrefix? line "throw: " with
  | none => false
  | some value =>
    if nativeErrors.contains errorType then
      value == errorType || value.startsWith s!"{errorType}: "
    else
      value.startsWith "[object #" && value.endsWith s!" (constructor {errorType})"

/-- A signal's name (`SIGABRT`), or `signal N`. -/
def signalName (sig : Int32) : String :=
  if sig == 1 then "SIGHUP"
  else if sig == 2 then "SIGINT"
  else if sig == 3 then "SIGQUIT"
  else if sig == 4 then "SIGILL"
  else if sig == 5 then "SIGTRAP"
  else if sig == 6 then "SIGABRT"
  else if sig == 8 then "SIGFPE"
  else if sig == 9 then "SIGKILL"
  else if sig == 11 then "SIGSEGV"
  else if sig == 13 then "SIGPIPE"
  else if sig == 15 then "SIGTERM"
  else if sig == (Posix.sigbusNum ()).toInt32 then "SIGBUS"
  else s!"signal {sig}"

/-- The expected-results file: `<bucket> <test>` per line, `#` comments. -/
structure Expected where
  results : Std.TreeMap String Bucket := {}
  deriving Inhabited

namespace Expected

def parse (text : String) : Except String Expected := do
  let mut results : Std.TreeMap String Bucket := {}
  let ls := linesOf text
  for n in [0:ls.size] do
    let line := trimWs ls[n]!
    if line.isEmpty || line.startsWith "#" then
      continue
    let some (b, test) := splitOnce line " "
      | throw s!"line {n + 1}: expected `<bucket> <test>`"
    let some bucket := Bucket.fromName b
      | throw s!"line {n + 1}: unknown bucket \"{b}\""
    results := results.insert (trimWs test) bucket
  return { results }

/-- Record the results of a run: tests that ran replace their entries, skipped tests are dropped. -/
def update (e : Expected) (run : Std.TreeMap String Outcome) : Expected := Id.run do
  let mut results := e.results
  for (test, o) in run do
    if o.bucket == .skip then
      results := results.erase test
    else
      results := results.insert test o.bucket
  return { results }

def render (e : Expected) (header : String) : String := Id.run do
  let mut s := ""
  for l in linesOf header do
    s := s ++ "# " ++ l ++ "\n"
  for (test, b) in e.results do
    s := s ++ b.name ++ " " ++ test ++ "\n"
  return s

end Expected

/-- How a run differs from the expected results. -/
structure Comparison where
  regressions : Array (String × Bucket × Outcome) := #[]
  unexpectedPasses : Array (String × Bucket) := #[]
  changes : Array (String × Option Bucket × Bucket) := #[]
  allowedTimeouts : Array (String × Bucket) := #[]
  deriving Repr, BEq, DecidableEq, Inhabited

def Comparison.isOk (c : Comparison) : Bool :=
  c.regressions.isEmpty && c.unexpectedPasses.isEmpty

/-- Compare the tests that ran with the expected results. -/
def compareRun (expected : Expected) (run : Std.TreeMap String Outcome) (allowTimeout : Std.TreeSet String) : Comparison := Id.run do
  let mut c : Comparison := {}
  for (test, o) in run do
    let was := expected.results[test]?
    match was, o.bucket with
    | _, .skip => pure ()
    | some w, now =>
      if w == now then
        pure ()
      else if now == .timeout && allowTimeout.contains test then
        c := { c with allowedTimeouts := c.allowedTimeouts.push (test, w) }
      else if w == .pass then
        c := { c with regressions := c.regressions.push (test, .pass, o) }
      else if now == .pass then
        c := { c with unexpectedPasses := c.unexpectedPasses.push (test, w) }
      else
        c := { c with changes := c.changes.push (test, some w, now) }
    | none, now =>
      c := { c with changes := c.changes.push (test, none, now) }
  return c

/-- Counts per bucket, for a directory or the whole run. -/
structure Counts where
  byBucket : Array Nat := Array.replicate 8 0
  deriving Repr, BEq, DecidableEq, Inhabited

namespace Counts

def idxOf (b : Bucket) : Nat :=
  match Bucket.all.findIdx? (· == b) with
  | some i => i
  | none => 0

def add (c : Counts) (b : Bucket) : Counts :=
  let i := idxOf b
  { byBucket := c.byBucket.set! i (c.byBucket[i]! + 1) }

def get (c : Counts) (b : Bucket) : Nat :=
  c.byBucket[idxOf b]!

/-- Tests that ran (everything but `skip`). -/
def ran (c : Counts) : Nat := Id.run do
  let mut sum := 0
  for n in c.byBucket do
    sum := sum + n
  return sum - c.get .skip

end Counts

/-- The directory of `test` cut to `depth` components (`language/expressions/addition`). -/
def directory (test : String) (depth : Nat) : String :=
  let parts := (test.splitOn "/").toArray
  let dirLen := parts.size - 1
  let takeLen := min dirLen depth
  "/".intercalate (parts.extract 0 takeLen).toList

/-- The per-directory summary table. -/
def summary (run : Std.TreeMap String Outcome) (depth : Nat) : String := Id.run do
  let mut dirs : Std.TreeMap String Counts := {}
  let mut total : Counts := {}
  for (test, o) in run do
    let d := directory test depth
    let cur := dirs[d]?.getD {}
    dirs := dirs.insert d (cur.add o.bucket)
    total := total.add o.bucket

  let mut maxLen : Nat := 9
  for (d, _) in dirs do
    if d.length > maxLen then
      maxLen := d.length
  let width := maxLen

  let fmtRow := fun (name : String) (c : Counts) =>
    let pct :=
      if c.ran == 0 then
        "-"
      else
        Posix.fmtF64 (100.0 * (c.get .pass).toFloat / c.ran.toFloat) 1
    s!"{padRight name width}  {padLeft (toString (c.get .pass)) 6} {padLeft (toString (c.get .fail)) 6} {padLeft (toString (c.get .unsupported)) 11} {padLeft (toString (c.get .stop)) 6} {padLeft (toString (c.get .assertFailed)) 12} {padLeft (toString (c.get .timeout)) 7} {padLeft (toString (c.get .fuelTimeout)) 13} {padLeft (toString (c.get .skip)) 6}  {padLeft pct 6}\n"

  let mut s := s!"{padRight "directory" width}  {padLeft "pass" 6} {padLeft "fail" 6} {padLeft "unsupported" 11} {padLeft "stop" 6} {padLeft "assertFailed" 12} {padLeft "timeout" 7} {padLeft "timeout(fuel)" 13} {padLeft "skip" 6}  {padLeft "pass%" 6}\n"
  for (d, c) in dirs do
    s := s ++ fmtRow d c
  s := s ++ fmtRow "total" total
  return s

end Tools.Test262Runner
