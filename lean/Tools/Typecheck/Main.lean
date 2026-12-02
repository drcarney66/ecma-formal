module

public import Tools.Typecheck.Check

@[expose] public section

/-!
# `ecma-typecheck`: static flow-sensitive specification typechecker CLI

Checks all algorithms, SDO rows, closures, early-error rules, Record/Object table schemas,
method signatures, and SDO grammar coverage in `Ecma.Spec.src`.
-/

namespace Tools.Typecheck

structure CliOpts where
  errorsOnly : Bool := false
  summaryOnly : Bool := false
  category : Option String := none
  clauseFilter : Option String := none
  limit : Option Nat := none
  jsonPath : Option String := none

def escJson (s : String) : String :=
  String.ofList <| s.toList.flatMap fun
    | '"'  => ['\\', '"']
    | '\\' => ['\\', '\\']
    | '\n' => ['\\', 'n']
    | '\r' => ['\\', 'r']
    | '\t' => ['\\', 't']
    | c    => [c]

partial def parseArgs : List String → CliOpts → Except String CliOpts
  | [], o => .ok o
  | "--errors-only" :: rs, o => parseArgs rs { o with errorsOnly := true }
  | "--summary" :: rs, o => parseArgs rs { o with summaryOnly := true }
  | "--category" :: c :: rs, o => parseArgs rs { o with category := some c }
  | "--clause" :: c :: rs, o => parseArgs rs { o with clauseFilter := some c }
  | "--limit" :: n :: rs, o =>
    match n.toNat? with
    | some k => parseArgs rs { o with limit := some k }
    | none => .error s!"--limit expects a non-negative integer, got {n}"
  | "--json" :: p :: rs, o => parseArgs rs { o with jsonPath := some p }
  | "-h" :: _, _ | "--help" :: _, _ =>
    .error "usage: ecma-typecheck [--errors-only] [--summary] [--category CAT] [--clause SUBSTR] [--limit N] [--json FILE]"
  | flag :: _, _ => .error s!"unknown option: {flag}"

def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

def runCli (args : List String) : IO UInt32 := do
  let opts ← match parseArgs args {} with
    | .ok o => pure o
    | .error msg =>
      IO.eprintln msg
      return (if msg.startsWith "usage:" then 0 else 2)

  let t0 ← IO.monoMsNow
  let aliases : List (String × Ecma.SortId) :=
    Ecma.Gen.sortAliases.toList.filterMap fun (fromNm, toNm) =>
      (Ecma.Spec.src.decls.sorts.idxOf? toNm).map (fromNm, ·)
  let S := Schema.build Ecma.Spec.src aliases
  let allDiags := checkAll S
  let t1 ← IO.monoMsNow

  let filtered := allDiags.filter fun d =>
    (!opts.errorsOnly || d.sev == .error) &&
    (match opts.category with | none => true | some c => d.category == c) &&
    (match opts.clauseFilter with
     | none => true
     | some q => containsSubstr d.clause q || containsSubstr d.unitName q)

  if let some jpath := opts.jsonPath then
    let mut lines : Array String := #["["]
    for (d, idx) in filtered.toList.zipIdx do
      let comma := if idx + 1 < filtered.size then "," else ""
      lines := lines.push (
        "  {" ++
        s!"\"severity\":\"{d.sev.str}\"," ++
        s!"\"category\":\"{escJson d.category}\"," ++
        s!"\"clause\":\"{escJson d.clause}\"," ++
        s!"\"unit\":\"{escJson d.unitName}\"," ++
        s!"\"step\":\"{escJson d.step}\"," ++
        s!"\"message\":\"{escJson d.message}\"," ++
        s!"\"snippet\":\"{escJson d.snippet}\"" ++
        "}" ++ comma)
    lines := lines.push "]"
    IO.FS.writeFile jpath ("\n".intercalate lines.toList ++ "\n")

  if !opts.summaryOnly then
    let shown := match opts.limit with
      | some k => filtered.extract 0 k
      | none => filtered
    for d in shown do
      let snipPart := if d.snippet.isEmpty then "" else s!"\n    in `{d.snippet}`"
      IO.println s!"[{d.sev.str}] {d.category} | @{d.clause} ({d.unitName}) step {d.step}: {d.message}{snipPart}"
    if let some k := opts.limit then
      if filtered.size > k then
        IO.println s!"... ({filtered.size - k} more diagnostics; pass a larger --limit or omit it)"

  -- Category summary breakdown
  let mut errCount := 0
  let mut warnCount := 0
  let mut byCat : Std.HashMap String (Nat × Nat) := {}
  for d in filtered do
    let (e0, w0) := byCat.getD d.category (0, 0)
    if d.sev == .error then
      errCount := errCount + 1
      byCat := byCat.insert d.category (e0 + 1, w0)
    else
      warnCount := warnCount + 1
      byCat := byCat.insert d.category (e0, w0 + 1)

  IO.println s!"\n=== ecma-typecheck summary ({t1 - t0} ms) ==="
  IO.println s!"Checked {S.src.algs.length} algorithms, {S.src.rows.length} SDO rows, {S.src.earlyRows.length} early-error rules, {S.src.tables.length} tables."
  IO.println s!"Findings: {errCount} error(s), {warnCount} warning(s) ({filtered.size} total)."
  let sortedCats := byCat.toList.mergeSort fun a b =>
    let ta := a.2.1 + a.2.2
    let tb := b.2.1 + b.2.2
    if ta != tb then decide (tb < ta) else decide (a.1 ≤ b.1)
  for (cat, (ec, wc)) in sortedCats do
    IO.println s!"  {cat}: {ec} error(s), {wc} warning(s)"

  return 0

end Tools.Typecheck

def main (args : List String) : IO UInt32 :=
  Tools.Typecheck.runCli args
