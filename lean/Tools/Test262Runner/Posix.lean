module

@[expose] public section

namespace Tools.Test262Runner.Posix

opaque ServerHandlePointed : NonemptyType
def ServerHandle : Type := ServerHandlePointed.type
instance : Nonempty ServerHandle := ServerHandlePointed.property

@[extern "t262_stop_on_signals"]
opaque stopOnSignals (watchStdin : Bool) (scratch : @& String) : IO Unit

@[extern "t262_stopping"]
opaque stopping : IO Bool

@[extern "t262_cpu_count"]
opaque cpuCount : IO UInt32

@[extern "t262_nice"]
opaque lowerPriority (inc : Int32) : IO Unit

@[extern "t262_temp_dir"]
opaque tempDir : IO String

@[extern "t262_sigbus_num"]
opaque sigbusNum : Unit → UInt32

@[extern "t262_fmt_f64"]
opaque fmtF64 (val : Float) (prec : UInt32) : String

@[extern "t262_chmod_exec"]
opaque chmodExec (path : @& String) : IO Unit

@[extern "t262_run_with_timeout"]
opaque rawRunWithTimeout
    (prog : @& String)
    (args : @& Array String)
    (outPath : @& String)
    (errPath : @& String)
    (timeoutMs : UInt64)
    (rssCap : UInt64)
    (maxCellsEnv : UInt64) : IO (UInt32 × String)

@[extern "t262_server_start"]
opaque serverStart (prog : @& String) (args : @& Array String) : IO (Except String ServerHandle)

@[extern "t262_server_ask"]
opaque rawServerAsk
    (srv : @& ServerHandle)
    (req : @& String)
    (timeoutMs : UInt64)
    (rssCap : UInt64) : IO (UInt32 × Array String)

@[extern "t262_server_stop"]
opaque serverStop (srv : @& ServerHandle) : IO Unit

@[extern "t262_server_kill"]
opaque serverKill (srv : @& ServerHandle) : IO Unit

@[extern "t262_server_died"]
opaque rawServerDied (srv : @& ServerHandle) : IO UInt32

@[extern "t262_server_over_rss"]
opaque serverOverRss (srv : @& ServerHandle) (cap : UInt64) : IO Bool

/-- How a single-shot job ended (`lib.rs`'s `Run`). -/
inductive RunStatus where
  | exited (sig : Option Int32)
  | timedOut
  | rssCap
  | error (msg : String)
  deriving Repr, BEq, DecidableEq, Inhabited

def runWithTimeout
    (prog : String)
    (args : Array String)
    (outPath errPath : String)
    (timeoutMs rssCap maxCellsEnv : UInt64) : IO RunStatus := do
  let (code, msg) ← rawRunWithTimeout prog args outPath errPath timeoutMs rssCap maxCellsEnv
  if code == 0 then
    return .exited none
  else if code == 1 then
    return .timedOut
  else if code == 2 then
    return .rssCap
  else if code == 3 then
    return .error msg
  else if code >= 1000 then
    return .exited (some (code - 1000).toInt32)
  else
    return .error msg

/-- How a request to a `--serve` server ended without its answer (`run.rs`'s `Ended`). -/
inductive ServerEnded where
  | unwritten
  | died
  | timedOut
  | rssCap
  deriving Repr, BEq, DecidableEq, Inhabited

def serverAsk
    (srv : ServerHandle)
    (req : String)
    (timeoutMs rssCap : UInt64) : IO (Except ServerEnded (Array String)) := do
  let (code, recs) ← rawServerAsk srv req timeoutMs rssCap
  match code with
  | 0 => return .ok recs
  | 1 => return .error .unwritten
  | 2 => return .error .died
  | 3 => return .error .timedOut
  | _ => return .error .rssCap

def serverDied (srv : ServerHandle) : IO (Option Int32) := do
  let code ← rawServerDied srv
  if code >= 1000 then
    return some (code - 1000).toInt32
  else
    return none

end Tools.Test262Runner.Posix
