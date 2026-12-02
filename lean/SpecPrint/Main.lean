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
# `ecma-print`: verify (or dump) the SpecTec ↔ Lean bijection from `Ecma.Gen`

Prints every structured `.spectec` file in `spec/spectec/` (outside `prose/`)
purely from `Ecma.Gen.*` and `Ecma.Grammar.Gen.*`, and checks that the emitted
set matches the `.spectec` files on disk byte for byte (`ecma-print [check]`),
or dumps `@@file <rel_path>` .. `@@end` blocks (`ecma-print dump`).
-/

@[expose] public section

namespace SpecPrint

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
  jsonOut : Option String := none
  verbose : Bool := false
  help : Bool := false

partial def parseArgs (args : List String) (o : Opts := {}) : Except String Opts := do
  match args with
  | [] => return o
  | "-h" :: _ | "--help" :: _ => return { o with help := true }
  | "-v" :: rest => parseArgs rest { o with verbose := true }
  | "check" :: rest => parseArgs rest { o with mode := "check" }
  | "dump" :: rest => parseArgs rest { o with mode := "dump" }
  | "--dump" :: rest => parseArgs rest { o with mode := "dump" }
  | "--spec-dir" :: v :: rest => parseArgs rest { o with specDir := v }
  | "--json" :: v :: rest => parseArgs rest { o with jsonOut := some v }
  | arg :: rest =>
    if let some v := arg.dropPrefix? "--spec-dir=" then
      parseArgs rest { o with specDir := v.toString }
    else if let some v := arg.dropPrefix? "--json=" then
      parseArgs rest { o with jsonOut := some v.toString }
    else
      throw s!"unknown argument `{arg}`"

def usage : String :=
  "Usage: ecma-print [check|dump] [--spec-dir=spec/spectec] [--json=FILE] [-v]\n" ++
  "  check (default): verify printed Ecma.Gen SpecTec files match disk byte-for-byte\n" ++
  "  dump:            emit @@file <rel> .. @@end blocks to stdout\n"

end SpecPrint

def main (args : List String) : IO UInt32 := do
  let o ← match SpecPrint.parseArgs args with
    | .ok opts => pure opts
    | .error e =>
      IO.eprintln s!"ecma-print: {e}\n{SpecPrint.usage}"
      return 2
  if o.help then
    IO.print SpecPrint.usage
    return 0
  let files := SpecPrint.printedFiles
  if o.mode == "dump" then
    let out ← IO.getStdout
    for (rel, text) in files do
      out.putStrLn ("@@file " ++ rel)
      out.putStr text
      out.putStrLn "@@end"
    return 0

  let dir : System.FilePath := o.specDir
  if !(← dir.pathExists) then
    IO.println s!"FAIL bijection: {o.specDir} not found"
    return 1
  let want ← SpecPrint.collectDiskFiles dir ""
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
        let (k, exp, act) := SpecPrint.firstDiff diskText prText
        issues := issues.push s!"{rel}: line {k + 1} differs:\n  spec:  {repr exp}\n  print: {repr act}"

  if let some jp := o.jsonOut then
    let issJson := if issues.isEmpty then "[]" else
      "[\n    " ++ ",\n    ".intercalate (issues.toList.map SpecPrint.jsonEscape) ++ "\n  ]"
    let body := "{\n" ++
      s!"  \"spec_dir\": {SpecPrint.jsonEscape o.specDir},\n" ++
      s!"  \"total_files\": {want.size},\n" ++
      s!"  \"matched_files\": {matched},\n" ++
      s!"  \"total_bytes\": {totalBytes},\n" ++
      s!"  \"issues\": {issJson}\n" ++
      "}\n"
    IO.FS.writeFile jp body

  for msg in issues.extract 0 SpecPrint.maxShown do
    IO.println ("FAIL " ++ msg)
  if issues.size > SpecPrint.maxShown then
    IO.println s!"... {issues.size - SpecPrint.maxShown} more differences omitted"

  if !issues.isEmpty then
    IO.println s!"FAIL bijection: {matched}/{want.size} SpecTec files match ({issues.size} issue(s))"
    return 1

  IO.println s!"ok  bijection: {matched}/{want.size} SpecTec files match byte-for-byte ({totalBytes} bytes)"
  return 0
