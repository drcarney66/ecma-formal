module

public import Tools.SpecTec.Ast
public import Tools.SpecTec.Parse
public import Tools.SpecTec.Print
public import Tools.SpecTec.Prose
public import Tools.SpecTec.Ids
public import Tools.SpecTec.EmitGrammar
public import Tools.SpecTec.EmitLean

@[expose] public section

/-!
# `spectec`: ECMA-262 SpecTec parser, roundtripper, prose renderer, and Lean generator
-/

namespace Tools.SpecTec.Main

def usage : String :=
  "usage: spectec [--spec-dir=DIR] (roundtrip | prose [--clause=ID] | emit [--lean-dir=DIR] [--grammar-index=FILE])"

def rustLines (s : String) : List String :=
  if s.isEmpty then
    []
  else
    let s := if s.endsWith "\n" then (s.dropEnd 1).toString else s
    (s.splitOn "\n").map fun l =>
      if l.endsWith "\r" then (l.dropEnd 1).toString else l

def firstMismatchLine : List String → List String → Nat → Nat
  | a :: as_, b :: bs, idx =>
    if a != b then idx + 1
    else firstMismatchLine as_ bs (idx + 1)
  | _, _, _ => 0

def cmdRoundtrip (specDir : System.FilePath) : IO (Except String Unit) := do
  match ← Parse.loadSpecDir specDir with
  | .error err => return .error err
  | .ok spec =>
    let mut diffs : Array String := #[]
    for f in spec.files do
      let full := specDir / f.relPath
      let orig ← try
        IO.FS.readFile full
      catch e =>
        return .error s!"{full}: {e}"
      let printed := Print.printFile f
      if orig != printed then
        let line := firstMismatchLine (rustLines orig) (rustLines printed) 0
        diffs := diffs.push s!"{f.relPath}: roundtrip mismatch around line {line}"
    if !diffs.isEmpty then
      return .error ("\n".intercalate diffs.toList)
    IO.println s!"ok  spectec roundtrip: {spec.files.length} files identical byte-for-byte"
    return .ok ()

def cmdProse (specDir : System.FilePath) (clause : Option String) : IO (Except String Unit) := do
  match ← Parse.loadSpecDir specDir with
  | .error err => return .error err
  | .ok spec =>
    let out ← IO.getStdout
    if let some c := clause then
      match Prose.renderClause spec c with
      | .error err => return .error err
      | .ok txt =>
        out.putStr txt
        return .ok ()
    else
      for f in spec.files do
        for item in f.items do
          if let .def_ a := item then
            match Prose.renderClause spec a.id.clause with
            | .error err => return .error err
            | .ok txt => out.putStr txt
      return .ok ()

def cmdEmit (specDir : System.FilePath) (leanDir : System.FilePath) (grammarIndex : Option System.FilePath) : IO (Except String Unit) := do
  match ← Parse.loadSpecDir specDir with
  | .error err => return .error err
  | .ok spec =>
    let ids := Ids.fromSpec spec
    if let .error err ← EmitGrammar.emit spec ids (leanDir / "Ecma/Grammar/Gen") grammarIndex then
      return .error err
    if let .error err ← EmitLean.emit spec ids (leanDir / "Ecma/Gen") then
      return .error err
    IO.println s!"ok  spectec emit: generated Lean modules into {leanDir}"
    return .ok ()

structure CliArgs where
  specDir : System.FilePath := "spec/spectec"
  leanDir : System.FilePath := "lean"
  grammarIndex : Option System.FilePath := none
  clause : Option String := none
  cmd : Option String := none

partial def parseCli : List String → CliArgs → Option CliArgs
  | [], st => some st
  | a :: rest, st =>
    if let some v := a.dropPrefix? "--spec-dir=" then
      parseCli rest { st with specDir := System.FilePath.mk v.toString }
    else if a == "--spec-dir" then
      match rest with
      | v :: rest' => parseCli rest' { st with specDir := System.FilePath.mk v }
      | [] => none
    else if let some v := a.dropPrefix? "--lean-dir=" then
      parseCli rest { st with leanDir := System.FilePath.mk v.toString }
    else if a == "--lean-dir" then
      match rest with
      | v :: rest' => parseCli rest' { st with leanDir := System.FilePath.mk v }
      | [] => none
    else if let some v := a.dropPrefix? "--grammar-index=" then
      parseCli rest { st with grammarIndex := some (System.FilePath.mk v.toString) }
    else if a == "--grammar-index" then
      match rest with
      | v :: rest' => parseCli rest' { st with grammarIndex := some (System.FilePath.mk v) }
      | [] => none
    else if let some v := a.dropPrefix? "--clause=" then
      parseCli rest { st with clause := some v.toString }
    else if a == "--clause" then
      match rest with
      | v :: rest' => parseCli rest' { st with clause := some v }
      | [] => none
    else if !a.startsWith "-" && st.cmd.isNone then
      parseCli rest { st with cmd := some a }
    else
      none

def runCli (args : List String) : IO UInt32 := do
  let some st := parseCli args {} | do
    IO.eprintln usage
    return 2
  let res ← match st.cmd with
    | some "roundtrip" => cmdRoundtrip st.specDir
    | some "prose" => cmdProse st.specDir st.clause
    | some "emit" => cmdEmit st.specDir st.leanDir st.grammarIndex
    | _ =>
      IO.eprintln usage
      return 2
  match res with
  | .ok () => return 0
  | .error e =>
    IO.eprintln s!"spectec error: {e}"
    return 1

end Tools.SpecTec.Main

def main (args : List String) : IO UInt32 :=
  Tools.SpecTec.Main.runCli args
