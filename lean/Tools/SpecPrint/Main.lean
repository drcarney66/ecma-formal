module

public import Ecma.Notation.Print.SpecTec
public import Ecma.Gen.Decls
public import Ecma.Gen.Index
public import Ecma.Gen.Early
public import Ecma.Gen.Tables
public import Ecma.Gen.Realm
public import Std.Data.TreeMap
public import Std.Data.TreeSet

/-!
# `ecma-print`: verify generated ID invariants and the SpecTec ↔ Lean bijection

Checks that all generated ID tables in `Ecma.Gen` and `Ecma.Grammar.Gen` are
strictly sorted, unique, and mutually consistent with `tests/parser/grammar_index.txt`,
and prints every structured `.spectec` file in `spec/spectec/` (outside `prose/`)
from `Ecma.Gen.*` and `Ecma.Grammar.Gen.*`, verifying byte-for-byte equality on disk
(`ecma-print [check]`), or dumps `@@file <rel_path>` .. `@@end` blocks (`ecma-print dump`).
-/

@[expose] public section

namespace Tools.SpecPrint

open Ecma Ecma.Print.SpecTec Ecma.Grammar.PrintSpecTec

def maxShown : Nat := 30

def ensureNewline (s : String) : String :=
  if s.endsWith "\n" then s else s ++ "\n"

/-- All `(relPath, content)` pairs printed from compiled `Ecma.Gen` and `Ecma.Grammar.Gen`. -/
def printedFiles : Array (String × String) := Id.run do
  let env : Env := { d := Ecma.Gen.decls, tblNames := Ecma.Gen.tableNames }
  let realm : RealmTable := {
    objs := Ecma.Gen.Realm.objs
    clauseProps := Ecma.Gen.Realm.clauseProps
    symbols := Ecma.Gen.Realm.symbols
  }
  let mut out : Array (String × String) := #[
    ("00-decls.spectec", ensureNewline (printDeclsFile env Ecma.Gen.sortAliases)),
    ("01-grammar-numeric.spectec", ensureNewline (printGrammarFile .numericString Ecma.Grammar.Gen.NumericString.rules)),
    ("02-grammar-lexical.spectec", ensureNewline (printGrammarFile .lexical Ecma.Grammar.Gen.Lexical.rules)),
    ("03-grammar-syntactic.spectec", ensureNewline (printGrammarFile .syntactic Ecma.Grammar.Gen.Syntactic.rules)),
    ("04-grammar-regexp.spectec", ensureNewline (printGrammarFile .regExp Ecma.Grammar.Gen.RegExp.rules)),
    ("05-grammar-annexb.spectec", ensureNewline (printGrammarFile .annexB Ecma.Grammar.Gen.AnnexB.rules)),
    ("06-grammar-json.spectec", ensureNewline (printGrammarFile .json Ecma.Grammar.Gen.JSON.rules)),
    ("07-grammar-index.spectec", ensureNewline (printGrammarIndex env.d)),
    ("08-early-errors.spectec", ensureNewline (printEarlyErrorsFile env Ecma.Gen.earlyRows.flatten)),
    ("09-tables.spectec", ensureNewline (printTablesFile env Ecma.Gen.tableNames.toList Ecma.Gen.tables.flatten)),
    ("10-realm.spectec", ensureNewline (printRealmFile env realm))
  ]
  for (stem, algs, rows) in Ecma.Gen.chapters do
    out := out.push ("clauses/" ++ stem ++ ".spectec", ensureNewline (printChapterFile env stem algs rows))
  return out

def checkSortedUnique (label : String) (names : Array String) : Array String := Id.run do
  if names.isEmpty then
    return #[s!"{label}: empty"]
  for i in [:names.size - 1] do
    if !(names[i]! < names[i + 1]!) then
      return #[s!"{label}[{i}..{i + 1}] not strictly sorted: {repr names[i]!}, {repr names[i + 1]!}"]
  return #[]

/-- Verify all generated ID tables in `Ecma.Gen` and `Ecma.Grammar.Gen` against `grammar_index.txt`. -/
def checkIds (grammarIndexPath : System.FilePath) : IO (Array String) := do
  let d := Ecma.Gen.decls
  let mut bad : Array String := #[]
  for (label, arr) in #[
    ("Ecma.Gen.clauses", d.clauses),
    ("Ecma.Gen.sdos", d.sdos),
    ("Ecma.Gen.methods", d.methods),
    ("Ecma.Gen.fields", d.fields),
    ("Ecma.Gen.enums", d.enums),
    ("Ecma.Gen.prims", d.prims),
    ("Ecma.Gen.sorts", d.sorts),
    ("Ecma.Gen.nts", d.nts),
    ("Ecma.Gen.params", d.params),
    ("Ecma.Gen.prods", d.prods),
    ("Ecma.Gen.tableNames", Ecma.Gen.tableNames)
  ] do
    bad := bad ++ checkSortedUnique label arr

  if Ecma.Grammar.NT.names.toArray != d.nts then
    bad := bad.push "Ecma.Grammar.NT.names does not match Ecma.Gen.nts"
  if Ecma.Grammar.Param.names.toArray != d.params then
    bad := bad.push "Ecma.Grammar.Param.names does not match Ecma.Gen.params"

  if !(← grammarIndexPath.pathExists) then
    bad := bad.push s!"{grammarIndexPath}: missing"
    return bad

  let indexText ← IO.FS.readFile grammarIndexPath
  let mut indexIds : Array Nat := #[]
  let mut mismatchChecked := false
  for rawLine in indexText.splitOn "\n" do
    let line := if rawLine.endsWith "\r" then (rawLine.dropEnd 1).toString else rawLine
    if let some rest := line.dropPrefix? "prod " then
      let restStr := rest.toString
      let parts := restStr.splitOn " "
      match parts with
      | [] | [_] =>
        if !mismatchChecked then
          bad := bad.push s!"{grammarIndexPath}: malformed prod line: {line}"
          mismatchChecked := true
      | idStr :: keyParts =>
        let key := " ".intercalate keyParts
        match idStr.toNat? with
        | none =>
          if !mismatchChecked then
            bad := bad.push s!"{grammarIndexPath}: invalid prod id `{idStr}`"
            mismatchChecked := true
        | some i =>
          indexIds := indexIds.push i
          if !mismatchChecked && (i >= d.prods.size || d.prods[i]! != key) then
            let got := if i < d.prods.size then d.prods[i]! else "OOB"
            bad := bad.push s!"{grammarIndexPath}: prod {i} {key}, but Ecma.Gen.prods has {got}"
            mismatchChecked := true

  let mut expandedRuns : Array Nat := #[]
  for (a, n) in Ecma.Grammar.Gen.prodIds do
    for k in [:n] do
      expandedRuns := expandedRuns.push (a + k)
  if expandedRuns != indexIds then
    bad := bad.push s!"lean/Ecma/Grammar/Gen/Index.lean: Gen.prodIds is not {grammarIndexPath}'s ids in its order"

  return bad

partial def collectDiskFiles (dir : System.FilePath) (relPrefix : String) :
    IO (Std.TreeMap String System.FilePath) := do
  let mut acc : Std.TreeMap String System.FilePath := {}
  for entry in (← dir.readDir) do
    let name := entry.fileName
    let rel := if relPrefix.isEmpty then name else relPrefix ++ "/" ++ name
    if ← entry.path.isDir then
      if relPrefix.isEmpty && name == "prose" then
        continue
      for (k, v) in (← collectDiskFiles entry.path rel) do
        acc := acc.insert k v
    else if name.endsWith ".spectec" then
      acc := acc.insert rel entry.path
  return acc

def firstDiff (a b : String) : Nat × String × String := Id.run do
  let xs := (a.splitOn "\n").toArray
  let ys := (b.splitOn "\n").toArray
  let m := min xs.size ys.size
  for k in [:m] do
    if xs[k]! != ys[k]! then
      return (k, xs[k]!, ys[k]!)
  let exp := if m < xs.size then xs[m]! else "<end>"
  let act := if m < ys.size then ys[m]! else "<end>"
  return (m, exp, act)

def jsonEscape (s : String) : String := Id.run do
  let mut o := "\""
  for c in s.toList do
    match c with
    | '"'  => o := o ++ "\\\""
    | '\\' => o := o ++ "\\\\"
    | '\n' => o := o ++ "\\n"
    | '\r' => o := o ++ "\\r"
    | '\t' => o := o ++ "\\t"
    | ch   =>
      if ch.toNat < 0x20 then
        let hex := Nat.toDigits 16 ch.toNat
        let pad := String.ofList (List.replicate (4 - hex.length) '0')
        o := o ++ "\\u" ++ pad ++ String.ofList hex
      else
        o := o.push ch
  return o.push '"'

structure Opts where
  mode : String := "check"
  specDir : String := "spec/spectec"
  grammarIndex : String := "tests/parser/grammar_index.txt"
  noIds : Bool := false
  jsonOut : Option String := none
  verbose : Bool := false
  help : Bool := false

partial def parseArgs (args : List String) (o : Opts := {}) : Except String Opts := do
  match args with
  | [] => return o
  | "-h" :: _ | "--help" :: _ => return { o with help := true }
  | "-v" :: rest => parseArgs rest { o with verbose := true }
  | "--no-ids" :: rest => parseArgs rest { o with noIds := true }
  | "check" :: rest => parseArgs rest { o with mode := "check" }
  | "dump" :: rest => parseArgs rest { o with mode := "dump" }
  | "--dump" :: rest => parseArgs rest { o with mode := "dump" }
  | "--spec-dir" :: v :: rest => parseArgs rest { o with specDir := v }
  | "--grammar-index" :: v :: rest => parseArgs rest { o with grammarIndex := v }
  | "--json" :: v :: rest => parseArgs rest { o with jsonOut := some v }
  | arg :: rest =>
    if let some v := arg.dropPrefix? "--spec-dir=" then
      parseArgs rest { o with specDir := v.toString }
    else if let some v := arg.dropPrefix? "--grammar-index=" then
      parseArgs rest { o with grammarIndex := v.toString }
    else if let some v := arg.dropPrefix? "--json=" then
      parseArgs rest { o with jsonOut := some v.toString }
    else
      throw s!"unknown argument `{arg}`"

def usage : String :=
  "Usage: ecma-print [check|dump] [--spec-dir=spec/spectec] [--grammar-index=tests/parser/grammar_index.txt] [--no-ids] [--json=FILE] [-v]\n" ++
  "  check (default): verify sorted/unique IDs and byte-for-byte SpecTec <-> Lean bijection\n" ++
  "  dump:            emit @@file <rel> .. @@end blocks to stdout\n"

end Tools.SpecPrint

def main (args : List String) : IO UInt32 := do
  let o ← match Tools.SpecPrint.parseArgs args with
    | .ok opts => pure opts
    | .error e =>
      IO.eprintln s!"ecma-print: {e}\n{Tools.SpecPrint.usage}"
      return 2
  if o.help then
    IO.print Tools.SpecPrint.usage
    return 0
  let files := Tools.SpecPrint.printedFiles
  if o.mode == "dump" then
    let out ← IO.getStdout
    for (rel, text) in files do
      out.putStrLn ("@@file " ++ rel)
      out.putStr text
      out.putStrLn "@@end"
    return 0

  let mut exitCode : UInt32 := 0
  if !o.noIds then
    let idBad ← Tools.SpecPrint.checkIds o.grammarIndex
    for msg in idBad.extract 0 20 do
      IO.println s!"FAIL ids: {msg}"
    if idBad.isEmpty then
      IO.println "ok   lean/Ecma/Gen and lean/Ecma/Grammar/Gen have sorted unique ids matching grammar_index.txt"
    else
      exitCode := 1

  let dir : System.FilePath := o.specDir
  if !(← dir.pathExists) then
    IO.println s!"FAIL bijection: {o.specDir} not found"
    return 1
  let want ← Tools.SpecPrint.collectDiskFiles dir ""
  if want.isEmpty then
    IO.println s!"FAIL bijection: no .spectec files under {o.specDir}"
    return 1

  let mut got : Std.TreeMap String String := {}
  let mut dups : Array String := #[]
  for (rel, text) in files do
    if got.contains rel then
      dups := dups.push rel
    got := got.insert rel text

  let mut issues : Array String := #[]
  for d in dups do
    issues := issues.push s!"duplicate @@file {d}"
  for (rel, _) in want do
    if !got.contains rel then
      issues := issues.push s!"missing in ecma-print: {rel}"
  for (rel, _) in got do
    if !want.contains rel then
      issues := issues.push s!"extra in ecma-print: {rel}"

  let mut matched := 0
  let mut totalBytes := 0
  for (rel, path) in want do
    let diskBytes ← IO.FS.readBinFile path
    totalBytes := totalBytes + diskBytes.size
    if let some prText := got.get? rel then
      if diskBytes == prText.toUTF8 then
        matched := matched + 1
        if o.verbose then
          IO.println s!"ok   {rel} ({diskBytes.size} bytes)"
      else
        let diskText := String.fromUTF8! diskBytes
        let (k, exp, act) := Tools.SpecPrint.firstDiff diskText prText
        issues := issues.push s!"{rel}: line {k + 1} differs:\n  spec:  {repr exp}\n  print: {repr act}"

  if let some jp := o.jsonOut then
    let issJson := if issues.isEmpty then "[]" else
      "[\n    " ++ ",\n    ".intercalate (issues.toList.map Tools.SpecPrint.jsonEscape) ++ "\n  ]"
    let body := "{\n" ++
      s!"  \"spec_dir\": {Tools.SpecPrint.jsonEscape o.specDir},\n" ++
      s!"  \"total_files\": {want.size},\n" ++
      s!"  \"matched_files\": {matched},\n" ++
      s!"  \"total_bytes\": {totalBytes},\n" ++
      s!"  \"issues\": {issJson}\n" ++
      "}\n"
    IO.FS.writeFile jp body

  for msg in issues.extract 0 Tools.SpecPrint.maxShown do
    IO.println ("FAIL " ++ msg)
  if issues.size > Tools.SpecPrint.maxShown then
    IO.println s!"... {issues.size - Tools.SpecPrint.maxShown} more differences omitted"

  if !issues.isEmpty then
    IO.println s!"FAIL bijection: {matched}/{want.size} SpecTec files match ({issues.size} issue(s))"
    return 1

  IO.println s!"ok  bijection: {matched}/{want.size} SpecTec files match byte-for-byte ({totalBytes} bytes)"
  return exitCode
