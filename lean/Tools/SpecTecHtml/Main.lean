module

public import Tools.SpecTec.Ast
public import Tools.SpecTec.Parse
public import Tools.SpecTecHtml.HtmlScan
public import Tools.SpecTecHtml.Meta
public import Tools.SpecTecHtml.CallTemplates
public import Tools.SpecTecHtml.GrammarBiject
public import Tools.SpecTecHtml.AlgRender
public import Tools.SpecTecHtml.AlgBiject

@[expose] public section

namespace Tools.SpecTecHtml

open Tools.SpecTec
open Tools.SpecTec.Parse (loadSpecDir)

def usage : String :=
  "usage: spectec-html [--spec-dir=DIR] [--meta-dir=DIR] [--spec=FILE] (bootstrap | check [--json=FILE] | render-spec --out=FILE | render-clause --clause=ID)"

def fmtPct1 (num den : Nat) : String :=
  if den == 0 then
    "100.0"
  else
    let q := (1000 * num) / den
    let rem := (1000 * num) % den
    let tenths :=
      if 2 * rem > den then q + 1
      else if 2 * rem == den && q % 2 == 1 then q + 1
      else q
    s!"{tenths / 10}.{tenths % 10}"

def loadAll (specDir htmlPath : System.FilePath) : IO (Except String (Spec × HtmlSpec)) := do
  let spec ← match ← loadSpecDir specDir with
    | .ok s => pure s
    | .error e => return .error e
  let htmlSrc ← try
    IO.FS.readFile htmlPath
  catch e =>
    return .error s!"{htmlPath}: {e}"
  match HtmlSpec.scan htmlSrc with
  | .ok html => return .ok (spec, html)
  | .error e => return .error e

def cmdBootstrap (specDir metaDir htmlPath : System.FilePath) : IO (Except String Unit) := do
  let (spec, html) ← match ← loadAll specDir htmlPath with
    | .ok res => pure res
    | .error e => return .error e
  try
    IO.FS.createDirAll metaDir
  catch e =>
    return .error s!"{metaDir}: {e}"
  let callPath := metaDir / "call-templates.txt"
  let templates ← match ← CallTemplates.load callPath with
    | .ok t => pure t
    | .error e => return .error e
  let (gmeta, gstats) ← match bootstrapGrammar spec html with
    | .ok res => pure res
    | .error e => return .error e
  if let .error e ← gmeta.save (metaDir / "grammar-meta.txt") then
    return .error e
  let (imeta, patches, astats) ← match bootstrapAll spec html templates with
    | .ok res => pure res
    | .error e => return .error e
  if let .error e ← imeta.save (metaDir / "item-meta.txt") then
    return .error e
  if let .error e ← patches.save (metaDir / "step-patches.txt") then
    return .error e
  IO.println s!"ok  bootstrap: {gstats.htmlBlocks} grammar blocks ({gstats.ruleOverrides} rule overrides), {astats.htmlAlgs} algs, {astats.htmlEqs} eqs, {astats.htmlEarly} early rules; {astats.structuralSteps}/{astats.totalHtmlSteps} steps matched structurally ({astats.attrOnlySteps} attr-only, {astats.patchesCount} patches)"
  return .ok ()

def cmdCheck
    (specDir metaDir htmlPath : System.FilePath)
    (jsonOut : Option System.FilePath) : IO (Except String Unit) := do
  let (spec, html) ← match ← loadAll specDir htmlPath with
    | .ok res => pure res
    | .error e => return .error e
  let templates ← match ← CallTemplates.load (metaDir / "call-templates.txt") with
    | .ok t => pure t
    | .error e => return .error e
  let gmeta ← match ← GrammarMeta.load (metaDir / "grammar-meta.txt") with
    | .ok g => pure g
    | .error e => return .error e
  let imeta ← match ← ItemMeta.load (metaDir / "item-meta.txt") with
    | .ok m => pure m
    | .error e => return .error e
  let patches ← match ← StepPatches.load (metaDir / "step-patches.txt") with
    | .ok p => pure p
    | .error e => return .error e

  let gstats ← match checkGrammarBackward spec html gmeta with
    | .ok s => pure s
    | .error e => return .error e
  let (gsplices, _, _, _) ← match renderGrammarSplices spec html gmeta with
    | .ok res => pure res
    | .error e => return .error e
  let (asplices, astats) ← match renderAndCheckAll spec html templates imeta patches with
    | .ok res => pure res
    | .error e => return .error e

  let allSplices := gsplices ++ asplices
  let regenerated ← match html.splice allSplices with
    | .ok r => pure r
    | .error e => return .error e
  if regenerated != html.src then
    return .error "spliced spec.html differs from input spec.html"

  let pctSteps := fmtPct1 astats.structuralSteps astats.totalHtmlSteps
  let structRules := gstats.totalRules - gstats.ruleOverrides
  let pctRules := fmtPct1 structRules gstats.totalRules

  IO.println s!"ok  grammars: {gstats.htmlBlocks}/{gstats.htmlBlocks} HTML blocks ({gstats.spectecOnlyBlocks} spectec-only JSON), {structRules}/{gstats.totalRules} rules structural ({gstats.ruleOverrides} overrides, {pctRules}%)"
  IO.println s!"ok  algorithms: {astats.htmlAlgs} HTML algs ({astats.tmplSlots} template slots / {astats.tmplInstances} instances), {astats.htmlEqs} eqs ({astats.structuralEqs} structural), {astats.htmlEarly} early ({astats.structuralEarly} structural), {astats.algKeys} alg keys, {astats.earlyKeys} early keys, {astats.spectecOnlyDefs} spectec-only defs, {astats.spectecOnlyRows} spectec-only rows"
  IO.println s!"ok  steps: {astats.structuralSteps}/{astats.totalHtmlSteps} HTML steps rendered structurally ({pctSteps}%, {astats.attrOnlySteps} attr-only, {astats.patchesCount} patches)"
  IO.println s!"ok  spec.html bijection: 0 problems ({regenerated.utf8ByteSize} bytes verified byte-for-byte via splice)"

  if let some jp := jsonOut then
    let json :=
      "{\n" ++
      s!"  \"html_blocks\": {gstats.htmlBlocks},\n" ++
      s!"  \"rule_overrides\": {gstats.ruleOverrides},\n" ++
      s!"  \"html_algs\": {astats.htmlAlgs},\n" ++
      s!"  \"html_eqs\": {astats.htmlEqs},\n" ++
      s!"  \"html_early\": {astats.htmlEarly},\n" ++
      s!"  \"alg_keys\": {astats.algKeys},\n" ++
      s!"  \"early_keys\": {astats.earlyKeys},\n" ++
      s!"  \"structural_steps\": {astats.structuralSteps},\n" ++
      s!"  \"total_html_steps\": {astats.totalHtmlSteps},\n" ++
      s!"  \"patches\": {astats.patchesCount},\n" ++
      s!"  \"spec_bytes\": {regenerated.utf8ByteSize}\n" ++
      "}\n"
    try
      IO.FS.writeFile jp json
    catch e =>
      return .error s!"{jp}: {e}"
  return .ok ()

def cmdRenderSpec
    (specDir metaDir htmlPath outPath : System.FilePath) : IO (Except String Unit) := do
  let (spec, html) ← match ← loadAll specDir htmlPath with
    | .ok res => pure res
    | .error e => return .error e
  let templates ← match ← CallTemplates.load (metaDir / "call-templates.txt") with
    | .ok t => pure t
    | .error e => return .error e
  let gmeta ← match ← GrammarMeta.load (metaDir / "grammar-meta.txt") with
    | .ok g => pure g
    | .error e => return .error e
  let imeta ← match ← ItemMeta.load (metaDir / "item-meta.txt") with
    | .ok m => pure m
    | .error e => return .error e
  let patches ← match ← StepPatches.load (metaDir / "step-patches.txt") with
    | .ok p => pure p
    | .error e => return .error e

  let (gsplices, _, _, _) ← match renderGrammarSplices spec html gmeta with
    | .ok res => pure res
    | .error e => return .error e
  let (asplices, _) ← match renderAndCheckAll spec html templates imeta patches with
    | .ok res => pure res
    | .error e => return .error e

  let allSplices := gsplices ++ asplices
  let out ← match html.splice allSplices with
    | .ok r => pure r
    | .error e => return .error e
  try
    IO.FS.writeFile outPath out
  catch e =>
    return .error s!"{outPath}: {e}"
  IO.println s!"ok  rendered spec written to {outPath}"
  return .ok ()

partial def printRenderUnits (units : Array RenderUnit) (ind : Nat) : IO Unit := do
  for x in units do
    IO.println s!"{repeatSpaces ind}1. {x.text}"
    match x.kind with
    | .none => pure ()
    | .stmts _ | .closure _ => printRenderUnits x.kids (ind + 2)

def cmdRenderClause
    (specDir metaDir : System.FilePath)
    (clause : String) : IO (Except String Unit) := do
  let spec ← match ← loadSpecDir specDir with
    | .ok s => pure s
    | .error e => return .error e
  let templates ← match ← CallTemplates.load (metaDir / "call-templates.txt") with
    | .ok t => pure t
    | .error e => return .error e
  let decls := DeclsCtx.fromSpec spec templates
  let mut found := 0
  for f in spec.files do
    for item in f.items do
      match item with
      | .def_ a =>
        if a.id.clause == clause then
          found := found + 1
          let cx : Ctx := { d := decls, closures := a.closures.toArray, depth := 0 }
          let units := renderUnitsAt cx a.body.toArray 2 "root"
          IO.println s!"<emu-alg id=\"{a.id.clause}\">"
          printRenderUnits units 2
          IO.println "</emu-alg>\n"
      | .sdoRow r =>
        if r.id.clause == clause then
          found := found + 1
          let cx : Ctx := { d := decls, closures := r.closures.toArray, depth := 0 }
          if r.form == .equation then
            if let some ln := renderEquationLine cx r then
              IO.println s!"<li>{ln}</li>"
          else
            IO.println s!"<emu-grammar>{" / ".intercalate r.keys}</emu-grammar>"
            let units := renderUnitsAt cx r.steps.toArray 4 "root"
            for x in units do
              IO.println s!"  1. {x.text}"
      | .early e =>
        if e.id.clause == clause then
          found := found + 1
          let cx : Ctx := { d := decls, closures := #[], depth := 0 }
          IO.println s!"<li>{renderEarlyBody cx e "inline" 0}</li>"
      | .block b =>
        if b.clause == clause then
          found := found + 1
          IO.println "<emu-grammar type=\"definition\">"
          for lhs in b.rules do
            for ff in spec.files do
              for it in ff.items do
                if let .rule r := it then
                  if r.grammar == b.grammar && r.lhs == lhs then
                    if let .ok txt := renderRuleExact r then
                      IO.println s!"{txt}\n"
          IO.println "</emu-grammar>"
      | _ => pure ()
  if found == 0 then
    return .error s!"no clause `{clause}` found"
  return .ok ()

def runCli (args : List String) : IO UInt32 := do
  let argsArr := args.toArray
  let mut specDir : System.FilePath := "spec/spectec"
  let mut metaDir : System.FilePath := "spec/html"
  let mut htmlPath : System.FilePath := "external/ecma262/spec.html"
  let mut jsonOut : Option System.FilePath := none
  let mut outPath : Option System.FilePath := none
  let mut clause : Option String := none
  let mut cmd : Option String := none

  let mut i := 0
  while i < argsArr.size do
    let a := argsArr[i]!
    if let some v := stripPrefix? a "--spec-dir=" then
      specDir := v
    else if a == "--spec-dir" && i + 1 < argsArr.size then
      i := i + 1
      specDir := argsArr[i]!
    else if let some v := stripPrefix? a "--meta-dir=" then
      metaDir := v
    else if a == "--meta-dir" && i + 1 < argsArr.size then
      i := i + 1
      metaDir := argsArr[i]!
    else if let some v := stripPrefix? a "--spec=" then
      htmlPath := v
    else if a == "--spec" && i + 1 < argsArr.size then
      i := i + 1
      htmlPath := argsArr[i]!
    else if let some v := stripPrefix? a "--json=" then
      jsonOut := some v
    else if a == "--json" && i + 1 < argsArr.size then
      i := i + 1
      jsonOut := some argsArr[i]!
    else if let some v := stripPrefix? a "--out=" then
      outPath := some v
    else if a == "--out" && i + 1 < argsArr.size then
      i := i + 1
      outPath := some argsArr[i]!
    else if let some v := stripPrefix? a "--clause=" then
      clause := some v
    else if a == "--clause" && i + 1 < argsArr.size then
      i := i + 1
      clause := some argsArr[i]!
    else if !a.startsWith "-" && cmd.isNone then
      cmd := some a
    else
      IO.eprintln usage
      return 2
    i := i + 1

  let res ← match cmd with
    | some "bootstrap" => cmdBootstrap specDir metaDir htmlPath
    | some "check" => cmdCheck specDir metaDir htmlPath jsonOut
    | some "render-spec" =>
      match outPath with
      | some o => cmdRenderSpec specDir metaDir htmlPath o
      | none =>
        IO.eprintln usage
        return 2
    | some "render-clause" =>
      match clause with
      | some c => cmdRenderClause specDir metaDir c
      | none =>
        IO.eprintln usage
        return 2
    | _ =>
      IO.eprintln usage
      return 2

  match res with
  | .ok () => return 0
  | .error e =>
    IO.eprintln s!"spectec-html error: {e}"
    return 1

end Tools.SpecTecHtml

def main (args : List String) : IO UInt32 :=
  Tools.SpecTecHtml.runCli args
