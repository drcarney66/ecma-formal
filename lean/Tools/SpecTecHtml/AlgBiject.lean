module

public import Tools.SpecTec.Ast
public import Tools.SpecTec.Parse
public import Tools.SpecTec.Print
public import Tools.SpecTecHtml.HtmlScan
public import Tools.SpecTecHtml.Meta
public import Tools.SpecTecHtml.CallTemplates
public import Tools.SpecTecHtml.AlgRender
public import Std.Data.TreeMap
public import Std.Data.TreeSet

@[expose] public section

namespace Tools.SpecTecHtml

open Tools.SpecTec
open Tools.SpecTec.Parse (parseStr)
open Tools.SpecTec.Print (printEarlyRow)

scoped instance : Inhabited AlgDef :=
  ⟨{ id := default, name := "", header := { kind := .ao, recv := none, params := [], ret := none }, vars := [], body := [], closures := [] }⟩

def algEmbedPrefix : String := "{{ALG:@"

structure AlgStats where
  htmlAlgs : Nat
  htmlEqs : Nat
  htmlEarly : Nat
  algKeys : Nat
  earlyKeys : Nat
  tmplSlots : Nat
  tmplInstances : Nat
  spectecOnlyDefs : Nat
  spectecOnlyRows : Nat
  structuralSteps : Nat
  totalHtmlSteps : Nat
  attrOnlySteps : Nat
  patchesCount : Nat
  structuralEqs : Nat
  structuralEarly : Nat
  deriving Repr, Inhabited

def trimNewlines (s : String) : String := Id.run do
  let sb := s.toUTF8
  let mut lo := 0
  let mut hi := sb.size
  while lo < hi && sb[lo]! == 0x0A do
    lo := lo + 1
  while hi > lo && sb[hi - 1]! == 0x0A do
    hi := hi - 1
  return sliceStr sb lo hi

def formatHtmlStepsRel (steps : Array HtmlStep) : String :=
  trimNewlines (printStepTree 0 0 steps)

def lcsPairs (units : Array RenderUnit) (html : Array HtmlStep) : Array (Nat × Nat) := Id.run do
  let m := units.size
  let n := html.size
  let stride := n + 1
  let mut dp := Array.replicate ((m + 1) * stride) 0
  for ri in [0:m] do
    let i := m - 1 - ri
    for rj in [0:n] do
      let j := n - 1 - rj
      let v :=
        if units[i]!.text == html[j]!.text then
          1 + dp[(i + 1) * stride + (j + 1)]!
        else
          Nat.max dp[(i + 1) * stride + j]! dp[i * stride + (j + 1)]!
      dp := dp.set! (i * stride + j) v
  let mut pairs : Array (Nat × Nat) := #[]
  let mut i := 0
  let mut j := 0
  while i < m && j < n do
    if units[i]!.text == html[j]!.text then
      pairs := pairs.push (i, j)
      i := i + 1
      j := j + 1
    else if dp[(i + 1) * stride + j]! ≥ dp[i * stride + (j + 1)]! then
      i := i + 1
    else
      j := j + 1
  return pairs

def spectecSliceSrc (stmts : Array Stmt) (units : Array RenderUnit) (si sj ind : Nat) (path : String) : String :=
  if si ≥ sj then
    s!"<empty {path}:{si}..{sj}>"
  else
    let u0 := units[si]!
    let u1 := units[sj - 1]!
    let startsStmt := u0.armIdx == 0
    let endsStmt := sj == units.size || units[sj]!.stmtIdx != u1.stmtIdx
    if startsStmt && endsStmt then
      renderStmtsCanonical ind (stmts.extract u0.stmtIdx (u1.stmtIdx + 1))
    else
      let sub := units.extract si sj
      "\n".intercalate (sub.toList.map (·.spectecSrc))

structure AlignState where
  patches : StepPatches
  kind : String
  key : ItemKey
  totalSteps : Nat := 0
  structuralSteps : Nat := 0
  attrSteps : Nat := 0
  deriving Inhabited

partial def countStepsTree (hs : Array HtmlStep) : Nat := Id.run do
  let mut total := 0
  for s in hs do
    total := total + 1 + countStepsTree s.kids
  return total

partial def countStepsInfo (hs : Array HtmlStep) : Nat × Nat := Id.run do
  let mut tot := 0
  let mut att := 0
  for s in hs do
    tot := tot + 1
    if s.attrs.isSome then
      att := att + 1
    let (ct, ca) := countStepsInfo s.kids
    tot := tot + ct
    att := att + ca
  return (tot, att)

def childStmtsOf (s : Stmt) (armIdx : Nat) : Array Stmt :=
  match s with
  | .if_ _ bd arms els =>
    let armsArr := arms.toArray
    if armIdx == 0 then
      match bd with
      | .block ns => ns.toArray
      | .inline _ => #[]
    else if armIdx ≤ armsArr.size then
      let (.mk _ armBd) := armsArr[armIdx - 1]!
      match armBd with
      | .block ns => ns.toArray
      | .inline _ => #[]
    else
      match els with
      | some (.mk _ (.block ns)) => ns.toArray
      | _ => #[]
  | .repeat_ ns | .repeatWhile _ ns | .repeatUntil _ ns | .repeatN _ ns | .block ns =>
    ns.toArray
  | .forEach _ _ _ _ body
  | .forEachRec _ _ _ body
  | .forRange _ _ _ _ _ _ body
  | .forKeys _ _ _ _ body
  | .forIndex _ _ body
  | .forChildren _ body
  | .forChildrenOf _ _ body =>
    match body with
    | .block ns => ns.toArray
    | .inline _ => #[]
  | _ => #[]

partial def alignBlockWithClosures
    (st0 : AlignState)
    (stmts : Array Stmt)
    (closures : Array CloLit)
    (units : Array RenderUnit)
    (html : Array HtmlStep)
    (ind : Nat)
    (blockPath : String)
    (htmlPrefix : String) : AlignState := Id.run do
  let mut st := st0
  let matchesArr := lcsPairs units html
  let sentinels := matchesArr.push (units.size, html.size)
  let mut curU := 0
  let mut curH := 0

  for (mu, mh) in sentinels do
    if curU < mu || curH < mh then
      let subH := html.extract curH mh
      let ppath := s!"{blockPath}:{curU}..{mu}"
      let spectec := spectecSliceSrc stmts units curU mu ind blockPath
      let htext := if subH.isEmpty then "<none>" else formatHtmlStepsRel subH
      let newPatches := st.patches.patches.insert (st.kind, st.key, ppath) {
        kind := st.kind
        key := st.key
        path := ppath
        spectec
        html := htext
      }
      st := { st with
        patches := { st.patches with patches := newPatches }
        totalSteps := st.totalSteps + countStepsTree subH
      }
    if mu < units.size && mh < html.size then
      let u := units[mu]!
      let h := html[mh]!
      let spath := if htmlPrefix.isEmpty then s!"{mh + 1}" else s!"{htmlPrefix}.{mh + 1}"
      st := { st with
        totalSteps := st.totalSteps + 1
        structuralSteps := st.structuralSteps + 1
      }
      if let some a := h.attrs then
        let newAttrs := st.patches.attrs.insert (st.kind, st.key, spath) {
          kind := st.kind
          key := st.key
          path := spath
          attrs := a
        }
        st := { st with
          patches := { st.patches with attrs := newAttrs }
          attrSteps := st.attrSteps + 1
        }
      if !h.cont.isEmpty then
        let newConts := st.patches.conts.insert (st.kind, st.key, spath) {
          kind := st.kind
          key := st.key
          path := spath
          cont := "\n".intercalate h.cont.toList
        }
        st := { st with patches := { st.patches with conts := newConts } }
      match u.kind with
      | .none =>
        if !h.kids.isEmpty then
          let ppath := s!"{blockPath}/extra_kids:{mu}"
          let newPatches := st.patches.patches.insert (st.kind, st.key, ppath) {
            kind := st.kind
            key := st.key
            path := ppath
            spectec := s!"<no kids on {u.spectecSrc}>"
            html := formatHtmlStepsRel h.kids
          }
          st := { st with
            patches := { st.patches with patches := newPatches }
            totalSteps := st.totalSteps + countStepsTree h.kids
          }
      | .stmts kidPath =>
        let kidStmts := childStmtsOf stmts[u.stmtIdx]! u.armIdx
        st := alignBlockWithClosures st kidStmts closures u.kids h.kids (ind + 2) kidPath spath
      | .closure clSite =>
        let clPath := s!"cl{clSite}"
        let kidStmts := closures[clSite]!.body.toArray
        st := alignBlockWithClosures st kidStmts closures u.kids h.kids 2 clPath spath
    curU := mu + 1
    curH := mh + 1
  return st

partial def shiftStepDepth (hs : Array HtmlStep) (add : Nat) : Array HtmlStep :=
  hs.map fun s =>
    { s with depth := add + s.depth, kids := shiftStepDepth s.kids add }

structure RenderCheckUsed where
  usedPatches : Std.TreeSet (String × ItemKey × String) := {}
  usedAttrs : Std.TreeSet (String × ItemKey × String) := {}
  usedConts : Std.TreeSet (String × ItemKey × String) := {}
  deriving Inhabited

partial def renderBlockFromPatches
    (kind : String)
    (key : ItemKey)
    (stmts : Array Stmt)
    (closures : Array CloLit)
    (units : Array RenderUnit)
    (ind : Nat)
    (blockPath : String)
    (htmlPrefix : String)
    (patches : StepPatches)
    (used0 : RenderCheckUsed)
    (depth : Nat) : Except String (Array HtmlStep × RenderCheckUsed) := Id.run do
  let mut used := used0
  let prefixColon := s!"{blockPath}:"
  let mut rangePatches : Array (Nat × Nat × StepPatch × String) := #[]
  for ((pk, pkey, ppath), pat) in patches.patches do
    if pk == kind && pkey == key then
      if let some rest := stripPrefix? ppath prefixColon then
        if !containsSubstr rest "/" then
          let some (aS, bS) := splitOnce? rest ".."
            | return .error s!"bad patch range {ppath}"
          let some a := aS.toNat?
            | return .error s!"bad patch start {ppath}: invalid digit"
          let some b := bS.toNat?
            | return .error s!"bad patch end {ppath}: invalid digit"
          rangePatches := rangePatches.push (a, b, pat, ppath)

  rangePatches := rangePatches.qsort fun (a1, b1, _, _) (a2, b2, _, _) =>
    if a1 != a2 then a1 < a2 else b1 < b2

  let mut outSteps : Array HtmlStep := #[]
  let mut curU := 0
  let mut rpIdx := 0

  while curU < units.size || rpIdx < rangePatches.size do
    if rpIdx < rangePatches.size && rangePatches[rpIdx]!.1 == curU then
      let (si, sj, pat, ppath) := rangePatches[rpIdx]!
      rpIdx := rpIdx + 1
      used := { used with usedPatches := used.usedPatches.insert (kind, key, ppath) }
      let expectedSt := spectecSliceSrc stmts units si sj ind blockPath
      if expectedSt != pat.spectec then
        return .error s!"{kind} {key.fmtRef} {ppath}: SpecTec AST changed vs @@spectec in step-patches.txt:\n  live:  {rustDebugStr expectedSt}\n  patch: {rustDebugStr pat.spectec}"
      if si < sj && units[si]!.armIdx == 0 && (sj == units.size || units[sj]!.stmtIdx != units[sj - 1]!.stmtIdx) then
        let slice := stmts.extract units[si]!.stmtIdx (units[sj - 1]!.stmtIdx + 1)
        if let .error e := checkCanRenderStmts pat.spectec slice ind then
          return .error e
      if pat.html != "<none>" then
        let wrapped := "\n" ++ pat.html ++ "\n"
        let (_, parsedSub, _) ← match stepTree wrapped with
          | .ok res => pure res
          | .error e => return .error s!"{kind} {key.fmtRef} {ppath} @@html: {e}"
        outSteps := outSteps ++ shiftStepDepth parsedSub depth
      curU := sj
    else
      if curU ≥ units.size then
        return .error s!"{kind} {key.fmtRef}: out-of-order patch range in {blockPath}"
      let u := units[curU]!
      let mh := outSteps.size
      let spath := if htmlPrefix.isEmpty then s!"{mh + 1}" else s!"{htmlPrefix}.{mh + 1}"
      let attrs ← match patches.attrs.get? (kind, key, spath) with
        | some a =>
          used := { used with usedAttrs := used.usedAttrs.insert (kind, key, spath) }
          pure (some a.attrs)
        | none => pure none
      let cont ← match patches.conts.get? (kind, key, spath) with
        | some c =>
          used := { used with usedConts := used.usedConts.insert (kind, key, spath) }
          pure (c.cont.splitOn "\n").toArray
        | none => pure #[]
      let kids ← match u.kind with
        | .none =>
          let ekPath := s!"{blockPath}/extra_kids:{curU}"
          match patches.patches.get? (kind, key, ekPath) with
          | some pat =>
            used := { used with usedPatches := used.usedPatches.insert (kind, key, ekPath) }
            let wrapped := "\n" ++ pat.html ++ "\n"
            match stepTree wrapped with
            | .ok (_, parsedSub, _) => pure (shiftStepDepth parsedSub (depth + 1))
            | .error e => return .error e
          | none => pure #[]
        | .stmts kidPath =>
          let kidStmts := childStmtsOf stmts[u.stmtIdx]! u.armIdx
          match renderBlockFromPatches kind key kidStmts closures u.kids (ind + 2) kidPath spath patches used (depth + 1) with
          | .ok (ks, used') =>
            used := used'
            pure ks
          | .error e => return .error e
        | .closure clSite =>
          let clPath := s!"cl{clSite}"
          let kidStmts := closures[clSite]!.body.toArray
          match renderBlockFromPatches kind key kidStmts closures u.kids 2 clPath spath patches used (depth + 1) with
          | .ok (ks, used') =>
            used := used'
            pure ks
          | .error e => return .error e
      outSteps := outSteps.push {
        depth
        attrs
        text := u.text
        cont
        kids
      }
      curU := curU + 1

  return .ok (outSteps, used)

def bootstrapAll
    (spec : Spec)
    (html : HtmlSpec)
    (templates : CallTemplates) : Except String (ItemMeta × StepPatches × AlgStats) := Id.run do
  let decls := DeclsCtx.fromSpec spec templates
  let mut itemMeta : ItemMeta := {}
  let mut patches : StepPatches := {}

  let mut defs : Std.TreeMap ItemKey AlgDef := {}
  let mut rows : Std.TreeMap ItemKey SdoRowDef := {}
  let mut earlies : Std.TreeMap ItemKey EarlyRow := {}

  for f in spec.files do
    for item in f.items do
      match item with
      | .def_ a => defs := defs.insert (ItemKey.new a.id.clause a.id.idx) a
      | .sdoRow r => rows := rows.insert (ItemKey.new r.id.clause r.id.idx) r
      | .early e => earlies := earlies.insert (ItemKey.new e.id.clause e.id.idx) e
      | _ => pure ()

  let mut stats : AlgStats := {
    htmlAlgs := html.algs.size
    htmlEqs := html.eqs.size
    htmlEarly := html.early.size
    algKeys := 0
    earlyKeys := 0
    tmplSlots := 0
    tmplInstances := 0
    spectecOnlyDefs := 0
    spectecOnlyRows := 0
    structuralSteps := 0
    totalHtmlSteps := 0
    attrOnlySteps := 0
    patchesCount := 0
    structuralEqs := 0
    structuralEarly := 0
  }

  let mut tmplInstances : Std.TreeMap ItemKey (Array (ItemKey × AlgDef)) := {}

  for (key, a) in defs do
    if key.clause.startsWith "ph-" ||
       key.clause.startsWith "sort-" ||
       key.clause.startsWith "formal-" ||
       key.clause.startsWith "spec-" then
      itemMeta := { items := itemMeta.items.insert ("spectec_only_def", key) .spectecOnlyDef }
      stats := { stats with spectecOnlyDefs := stats.spectecOnlyDefs + 1 }
      continue
    if let some (tmplC, _) := splitOnce? key.clause "/" then
      let tmplKey := ItemKey.new tmplC key.idx
      let prev := tmplInstances.getD tmplKey #[]
      tmplInstances := tmplInstances.insert tmplKey (prev.push (key, a))
      itemMeta := { items := itemMeta.items.insert ("tmpl_inst", key) .tmplInst }
      stats := { stats with tmplInstances := stats.tmplInstances + 1 }

      let some instRaw := html.instance_ key.clause key.idx
        | return .error s!"missing template instance HTML for {key.fmtRef}"
      let (_, hsteps, _) ← match stepTree instRaw with
        | .ok res => pure res
        | .error e => return .error e
      let closuresArr := a.closures.toArray
      let bodyArr := a.body.toArray
      let cx : Ctx := { d := decls, closures := closuresArr, depth := 0 }
      let units := renderUnitsAt cx bodyArr 2 "root"
      let ast0 : AlignState := { patches, kind := "alg", key }
      let ast := alignBlockWithClosures ast0 bodyArr closuresArr units hsteps 2 "root" ""
      patches := ast.patches
      stats := { stats with
        structuralSteps := stats.structuralSteps + ast.structuralSteps
        totalHtmlSteps := stats.totalHtmlSteps + ast.totalSteps
        attrOnlySteps := stats.attrOnlySteps + ast.attrSteps
      }
      continue

    let some ai := html.algMap.get? (key.clause, key.idx)
      | return .error s!"def {key.fmtRef} missing in spec.html"
    let ha := html.algs[ai]!
    itemMeta := { items := itemMeta.items.insert ("alg", key) (.alg ha.base ha.closeIndent) }
    let closuresArr := a.closures.toArray
    let bodyArr := a.body.toArray
    let cx : Ctx := { d := decls, closures := closuresArr, depth := 0 }
    let units := renderUnitsAt cx bodyArr 2 "root"
    let ast0 : AlignState := { patches, kind := "alg", key }
    let ast := alignBlockWithClosures ast0 bodyArr closuresArr units ha.steps 2 "root" ""
    patches := ast.patches
    stats := { stats with
      structuralSteps := stats.structuralSteps + ast.structuralSteps
      totalHtmlSteps := stats.totalHtmlSteps + ast.totalSteps
      attrOnlySteps := stats.attrOnlySteps + ast.attrSteps
    }

  -- Handle template base slots (`sec-nativeerror#0`, `sec-typedarray#0`)
  for (tkey, insts) in tmplInstances do
    let some ai := html.algMap.get? (tkey.clause, tkey.idx)
      | return .error s!"template slot {tkey.fmtRef} missing in spec.html"
    let ha := html.algs[ai]!
    let some c := html.clauses.find? (·.id == tkey.clause)
      | return .error "missing template clause"
    let some param := findH1TemplateParam c.h1
      | return .error s!"template {tkey.fmtRef} header lacks _P_"
    itemMeta := { items := itemMeta.items.insert ("tmpl", tkey) (.tmpl param ha.base ha.closeIndent) }
    stats := { stats with tmplSlots := stats.tmplSlots + 1 }
    let (firstKey, firstDef) := insts[0]!
    let specBody := renderStmtsCanonical 2 firstDef.body.toArray
    patches := { patches with patches := patches.patches.insert ("tmpl", tkey, firstKey.fmtRef) {
      kind := "tmpl"
      key := tkey
      path := firstKey.fmtRef
      spectec := specBody
      html := ha.text
    } }

  -- SDO rows (`form alg` & `form equation`)
  for (key, r) in rows do
    if key.clause.startsWith "row-" then
      itemMeta := { items := itemMeta.items.insert ("spectec_only_row", key) .spectecOnlyRow }
      stats := { stats with spectecOnlyRows := stats.spectecOnlyRows + 1 }
      continue
    match r.form with
    | .alg =>
      let some ai := html.algMap.get? (key.clause, key.idx)
        | return .error s!"sdo_row {key.fmtRef} missing in spec.html"
      let ha := html.algs[ai]!
      if ha.keyText != r.keys.head? || r.keys.length != 1 then
        return .error s!"sdo_row {key.fmtRef} grammar key mismatch"
      stats := { stats with algKeys := stats.algKeys + 1 }
      itemMeta := { items := itemMeta.items.insert ("row", key) (.row ha.base ha.closeIndent) }
      let closuresArr := r.closures.toArray
      let stepsArr := r.steps.toArray
      let cx : Ctx := { d := decls, closures := closuresArr, depth := 0 }
      let units := renderUnitsAt cx stepsArr 4 "root"
      let ast0 : AlignState := { patches, kind := "row", key }
      let ast := alignBlockWithClosures ast0 stepsArr closuresArr units ha.steps 4 "root" ""
      patches := ast.patches
      stats := { stats with
        structuralSteps := stats.structuralSteps + ast.structuralSteps
        totalHtmlSteps := stats.totalHtmlSteps + ast.totalSteps
        attrOnlySteps := stats.attrOnlySteps + ast.attrSteps
      }
    | .equation =>
      let some ei := html.eqMap.get? (key.clause, key.idx)
        | return .error s!"equation {key.fmtRef} missing in spec.html"
      let heq := html.eqs[ei]!
      itemMeta := { items := itemMeta.items.insert ("eq", key) (.eq heq.indent) }
      let cx : Ctx := { d := decls, closures := r.closures.toArray, depth := 0 }
      let structural := renderEquationLine cx r
      if structural == some heq.lineText then
        stats := { stats with structuralEqs := stats.structuralEqs + 1 }
      else
        patches := { patches with patches := patches.patches.insert ("eq", key, "body") {
          kind := "eq"
          key
          path := "body"
          spectec := renderStmtsCanonical 4 r.steps.toArray
          html := heq.lineText
        } }

  -- Early Errors
  for (key, er) in earlies do
    if key.idx ≥ 1000 then
      let base := ItemKey.new key.clause (key.idx - 1000)
      itemMeta := { items := itemMeta.items.insert ("twin", key) (.twin base) }
      continue
    let some ei := html.earlyMap.get? (key.clause, key.idx)
      | return .error s!"early {key.fmtRef} missing in spec.html"
    let he := html.early[ei]!
    let keyStrs := he.keys.toList.map (·.2)
    if er.keys != keyStrs then
      return .error s!"early {key.fmtRef} grammar keys mismatch"
    stats := { stats with earlyKeys := stats.earlyKeys + 1 }
    let layoutStr := match he.layout with
      | .inline => "inline"
      | .block => "block"
      | .raw => "raw"
    itemMeta := { items := itemMeta.items.insert ("early", key) (.early he.indent layoutStr) }
    let cx : Ctx := { d := decls, closures := #[], depth := 0 }
    let structural := renderEarlyBody cx er layoutStr he.indent
    if layoutStr != "raw" && structural == he.text then
      stats := { stats with structuralEarly := stats.structuralEarly + 1 }
    else
      let mut hbody := he.text
      for s in er.sentences do
        if let .syntaxError _ (.and cs) _ := s then
          for c in cs do
            if let .alg a := c then
              if let some ai := html.algMap.get? (a.clause, a.idx) then
                let ha := html.algs[ai]!
                let needle := s!"<emu-alg>{ha.text}</emu-alg>"
                let repl := "<emu-alg>" ++ algEmbedPrefix ++ (ItemKey.new a.clause a.idx).fmtRef ++ "}}</emu-alg>"
                hbody := hbody.replace needle repl
      patches := { patches with patches := patches.patches.insert ("early", key, "body") {
        kind := "early"
        key
        path := "body"
        spectec := renderEarlyCanonical er
        html := hbody
      } }

  stats := { stats with patchesCount := patches.patches.size }
  return .ok (itemMeta, patches, stats)

def renderAndCheckAll
    (spec : Spec)
    (html : HtmlSpec)
    (templates : CallTemplates)
    (itemMeta : ItemMeta)
    (patches : StepPatches) : Except String (Array SpliceItem × AlgStats) := Id.run do
  let decls := DeclsCtx.fromSpec spec templates
  let mut defs : Std.TreeMap ItemKey AlgDef := {}
  let mut rows : Std.TreeMap ItemKey SdoRowDef := {}
  let mut earlies : Std.TreeMap ItemKey EarlyRow := {}

  for f in spec.files do
    for item in f.items do
      match item with
      | .def_ a =>
        let k := ItemKey.new a.id.clause a.id.idx
        if defs.contains k then
          return .error s!"duplicate def {k.fmtRef}"
        defs := defs.insert k a
      | .sdoRow r =>
        let k := ItemKey.new r.id.clause r.id.idx
        if rows.contains k then
          return .error s!"duplicate sdo_row {k.fmtRef}"
        rows := rows.insert k r
      | .early e =>
        let k := ItemKey.new e.id.clause e.id.idx
        if earlies.contains k then
          return .error s!"duplicate early {k.fmtRef}"
        earlies := earlies.insert k e
      | _ => pure ()

  let mut usedItems : Std.TreeSet (String × ItemKey) := {}
  let mut used : RenderCheckUsed := {}
  let mut splices : Array SpliceItem := #[]
  let mut coveredHtmlAlgs : Std.TreeSet (String × Nat) := {}
  let mut coveredHtmlEqs : Std.TreeSet (String × Nat) := {}
  let mut coveredHtmlEarly : Std.TreeSet (String × Nat) := {}
  let mut renderedAlgBodies : Std.TreeMap ItemKey String := {}

  let mut stats : AlgStats := {
    htmlAlgs := html.algs.size
    htmlEqs := html.eqs.size
    htmlEarly := html.early.size
    algKeys := 0
    earlyKeys := 0
    tmplSlots := 0
    tmplInstances := 0
    spectecOnlyDefs := 0
    spectecOnlyRows := 0
    structuralSteps := 0
    totalHtmlSteps := 0
    attrOnlySteps := 0
    patchesCount := patches.patches.size
    structuralEqs := 0
    structuralEarly := 0
  }

  -- 1. Render & verify all Defs (`alg`, `tmpl_inst`, `spectec_only_def`)
  for (key, a) in defs do
    if itemMeta.items.contains ("spectec_only_def", key) then
      usedItems := usedItems.insert ("spectec_only_def", key)
      stats := { stats with spectecOnlyDefs := stats.spectecOnlyDefs + 1 }
      continue
    if itemMeta.items.contains ("tmpl_inst", key) then
      usedItems := usedItems.insert ("tmpl_inst", key)
      stats := { stats with tmplInstances := stats.tmplInstances + 1 }
      let closuresArr := a.closures.toArray
      let bodyArr := a.body.toArray
      let cx : Ctx := { d := decls, closures := closuresArr, depth := 0 }
      let units := renderUnitsAt cx bodyArr 2 "root"
      let (renderedSteps, used') ← match renderBlockFromPatches "alg" key bodyArr closuresArr units 2 "root" "" patches used 0 with
        | .ok res => pure res
        | .error e => return .error e
      used := used'
      let some want := html.instance_ key.clause key.idx
        | return .error s!"missing HTML template instance for {key.fmtRef}"
      let (base, _, close) ← match stepTree want with
        | .ok res => pure res
        | .error e => return .error e
      let got := printStepTree base close renderedSteps
      if got != want then
        return .error s!"template instance {key.fmtRef} rendered HTML differs:\ngot:  {rustDebugStr got}\nwant: {rustDebugStr want}"
      let (tot, att) := countStepsInfo renderedSteps
      stats := { stats with
        totalHtmlSteps := stats.totalHtmlSteps + tot
        attrOnlySteps := stats.attrOnlySteps + att
      }
      continue
    let some (.alg base close) := itemMeta.items.get? ("alg", key)
      | return .error s!"SpecTec def {key.fmtRef} missing in spec/html/item-meta.txt"
    usedItems := usedItems.insert ("alg", key)
    let some ai := html.algMap.get? (key.clause, key.idx)
      | return .error s!"HTML alg {key.fmtRef} not found"
    let ha := html.algs[ai]!
    let closuresArr := a.closures.toArray
    let bodyArr := a.body.toArray
    let cx : Ctx := { d := decls, closures := closuresArr, depth := 0 }
    let units := renderUnitsAt cx bodyArr 2 "root"
    let (renderedSteps, used') ← match renderBlockFromPatches "alg" key bodyArr closuresArr units 2 "root" "" patches used 0 with
      | .ok res => pure res
      | .error e => return .error e
    used := used'
    let body := printStepTree base close renderedSteps
    if body != ha.text then
      return .error s!"alg {key.fmtRef} (spec.html:{ha.line}) rendered HTML differs:\ngot:  {rustDebugStr body}\nwant: {rustDebugStr ha.text}"
    let (tot, att) := countStepsInfo renderedSteps
    stats := { stats with
      totalHtmlSteps := stats.totalHtmlSteps + tot
      attrOnlySteps := stats.attrOnlySteps + att
    }
    coveredHtmlAlgs := coveredHtmlAlgs.insert (key.clause, key.idx)
    renderedAlgBodies := renderedAlgBodies.insert key body
    splices := splices.push {
      start := ha.span.1
      end_ := ha.span.2
      text := body
      label := s!"alg {key.fmtRef}"
    }

  -- 2. Verify & render Template slots (`tmpl @tmpl#idx`)
  for ((tag, tkey), metaVal) in itemMeta.items do
    if tag != "tmpl" then
      continue
    let .tmpl param base close := metaVal
      | return .error s!"unexpected meta kind for tmpl {tkey.fmtRef}"
    usedItems := usedItems.insert (tag, tkey)
    stats := { stats with tmplSlots := stats.tmplSlots + 1 }
    let some ai := html.algMap.get? (tkey.clause, tkey.idx)
      | return .error s!"HTML template alg {tkey.fmtRef} not found"
    let ha := html.algs[ai]!
    let mut patEntry : Option (String × StepPatch) := none
    for ((pk, pkey, ppath), pat) in patches.patches do
      if pk == "tmpl" && pkey == tkey then
        patEntry := some (ppath, pat)
        used := { used with usedPatches := used.usedPatches.insert (pk, pkey, ppath) }
        break
    let some (anchorRef, pat) := patEntry
      | return .error s!"tmpl {tkey.fmtRef} missing @@patch"
    let anchorKey ← match ItemKey.parseRef anchorRef with
      | .ok k => pure k
      | .error e => return .error e
    let some anchorDef := defs.get? anchorKey
      | return .error s!"tmpl {tkey.fmtRef} anchor {anchorRef} missing in SpecTec"
    let anchorBodyArr := anchorDef.body.toArray
    let liveSt := renderStmtsCanonical 2 anchorBodyArr
    if liveSt != pat.spectec then
      return .error s!"tmpl {tkey.fmtRef} anchor {anchorRef} SpecTec drifted vs @@spectec"
    if let .error e := checkCanRenderStmts pat.spectec anchorBodyArr 2 then
      return .error e
    let (hb, _, hc) ← match stepTree pat.html with
      | .ok res => pure res
      | .error e => return .error e
    if hb != base || hc != close then
      return .error s!"tmpl {tkey.fmtRef} base/close indent mismatch"
    if pat.html != ha.text then
      return .error s!"tmpl {tkey.fmtRef} HTML differs from spec.html:{ha.line}"
    for (ikey, _) in defs do
      if let some (tc, name) := splitOnce? ikey.clause "/" then
        if tc == tkey.clause && ikey.idx == tkey.idx then
          let instantiated := instanceAlgText pat.html param name
          let some want := html.instance_ ikey.clause ikey.idx
            | return .error s!"tmpl {tkey.fmtRef} missing HTML instance for `{name}`"
          if instantiated != want then
            return .error s!"tmpl {tkey.fmtRef} instantiating `{name}` does not match HTML instance"
    coveredHtmlAlgs := coveredHtmlAlgs.insert (tkey.clause, tkey.idx)
    splices := splices.push {
      start := ha.span.1
      end_ := ha.span.2
      text := pat.html
      label := s!"tmpl {tkey.fmtRef}"
    }

  -- 3. Render & verify SDO rows (`row`, `eq`, `spectec_only_row`)
  for (key, r) in rows do
    if itemMeta.items.contains ("spectec_only_row", key) then
      usedItems := usedItems.insert ("spectec_only_row", key)
      stats := { stats with spectecOnlyRows := stats.spectecOnlyRows + 1 }
      continue
    match r.form with
    | .alg =>
      let some (.row base close) := itemMeta.items.get? ("row", key)
        | return .error s!"SpecTec sdo_row {key.fmtRef} missing in item-meta.txt"
      usedItems := usedItems.insert ("row", key)
      let some ai := html.algMap.get? (key.clause, key.idx)
        | return .error s!"HTML row {key.fmtRef} not found"
      let ha := html.algs[ai]!
      let some (kspanStart, kspanEnd) := ha.keySpan
        | return .error s!"HTML row {key.fmtRef} missing preceding <emu-grammar> key"
      if r.keys.length != 1 || r.keys.head? != ha.keyText then
        return .error s!"row {key.fmtRef} grammar key differs from spec.html"
      let key0 := r.keys.head!
      stats := { stats with algKeys := stats.algKeys + 1 }
      splices := splices.push {
        start := kspanStart
        end_ := kspanEnd
        text := key0
        label := s!"alg_key {key.fmtRef}"
      }
      let closuresArr := r.closures.toArray
      let stepsArr := r.steps.toArray
      let cx : Ctx := { d := decls, closures := closuresArr, depth := 0 }
      let units := renderUnitsAt cx stepsArr 4 "root"
      let (renderedSteps, used') ← match renderBlockFromPatches "row" key stepsArr closuresArr units 4 "root" "" patches used 0 with
        | .ok res => pure res
        | .error e => return .error e
      used := used'
      let body := printStepTree base close renderedSteps
      if body != ha.text then
        return .error s!"row {key.fmtRef} (spec.html:{ha.line}) rendered HTML differs:\ngot:  {rustDebugStr body}\nwant: {rustDebugStr ha.text}"
      let (tot, att) := countStepsInfo renderedSteps
      stats := { stats with
        totalHtmlSteps := stats.totalHtmlSteps + tot
        attrOnlySteps := stats.attrOnlySteps + att
      }
      coveredHtmlAlgs := coveredHtmlAlgs.insert (key.clause, key.idx)
      splices := splices.push {
        start := ha.span.1
        end_ := ha.span.2
        text := body
        label := s!"row {key.fmtRef}"
      }
    | .equation =>
      let some (.eq indent) := itemMeta.items.get? ("eq", key)
        | return .error s!"SpecTec equation {key.fmtRef} missing in item-meta.txt"
      usedItems := usedItems.insert ("eq", key)
      let some ei := html.eqMap.get? (key.clause, key.idx)
        | return .error s!"HTML equation {key.fmtRef} not found"
      let heq := html.eqs[ei]!
      let pkey := ("eq", key, "body")
      let lineTxt ←
        if let some pat := patches.patches.get? pkey then
          used := { used with usedPatches := used.usedPatches.insert pkey }
          let stepsArr := r.steps.toArray
          let live := renderStmtsCanonical 4 stepsArr
          if live != pat.spectec then
            return .error s!"eq {key.fmtRef} SpecTec drifted vs @@spectec"
          if let .error e := checkCanRenderStmts pat.spectec stepsArr 4 then
            return .error e
          pure pat.html
        else
          stats := { stats with structuralEqs := stats.structuralEqs + 1 }
          let cx : Ctx := { d := decls, closures := r.closures.toArray, depth := 0 }
          match renderEquationLine cx r with
          | some ln => pure ln
          | none => return .error s!"eq {key.fmtRef} failed structural equation rendering"
      let fullRaw := "\n" ++ repeatSpaces (indent + 2) ++ lineTxt ++ "\n" ++ repeatSpaces indent
      if fullRaw != heq.text then
        return .error s!"eq {key.fmtRef} (spec.html:{heq.line}) rendered HTML differs:\ngot:  {rustDebugStr fullRaw}\nwant: {rustDebugStr heq.text}"
      coveredHtmlEqs := coveredHtmlEqs.insert (key.clause, key.idx)
      splices := splices.push {
        start := heq.span.1
        end_ := heq.span.2
        text := fullRaw
        label := s!"eq {key.fmtRef}"
      }

  -- 4. Verify & render Early Errors (`early`, `twin`)
  for (key, er) in earlies do
    if key.idx ≥ 1000 then
      let some (.twin of_) := itemMeta.items.get? ("twin", key)
        | return .error s!"early twin {key.fmtRef} missing in item-meta.txt"
      usedItems := usedItems.insert ("twin", key)
      if !earlies.contains of_ then
        return .error s!"early twin {key.fmtRef} base {of_.fmtRef} missing"
      continue
    let some (.early indent layout) := itemMeta.items.get? ("early", key)
      | return .error s!"SpecTec early {key.fmtRef} missing in item-meta.txt"
    usedItems := usedItems.insert ("early", key)
    let some ei := html.earlyMap.get? (key.clause, key.idx)
      | return .error s!"HTML early {key.fmtRef} not found"
    let he := html.early[ei]!
    let erKeysArr := er.keys.toArray
    if erKeysArr.size != he.keys.size then
      return .error s!"early {key.fmtRef} key count differs"
    for ki in [0:erKeysArr.size] do
      let ek := erKeysArr[ki]!
      let ((ks, ke), hk) := he.keys[ki]!
      if ek != hk then
        return .error s!"early {key.fmtRef} key differs from spec.html"
      splices := splices.push {
        start := ks
        end_ := ke
        text := ek
        label := s!"early_key {key.fmtRef}"
      }
    stats := { stats with earlyKeys := stats.earlyKeys + 1 }

    let pkey := ("early", key, "body")
    let bodyRaw ←
      if let some pat := patches.patches.get? pkey then
        used := { used with usedPatches := used.usedPatches.insert pkey }
        let live := renderEarlyCanonical er
        if live != pat.spectec then
          return .error s!"early {key.fmtRef} SpecTec drifted vs @@spectec"
        let wrapped := (printEarlyRow er).replace live pat.spectec
        let sf ← match parseStr "early_patch.spectec" wrapped with
          | .ok s => pure s
          | .error e => return .error e
        let some (.early parsedEr) := sf.items.head?
          | return .error "failed to parse early patch"
        if !beqEarlyRow parsedEr er then
          return .error s!"early {key.fmtRef} parsed @@spectec differs"
        let mut txt := pat.html
        while true do
          let some pos := findSubstr? txt algEmbedPrefix | break
          let tb := txt.toUTF8
          let restStart := pos + algEmbedPrefix.utf8ByteSize
          let some endPos := findBytesIn tb restStart tb.size "}}".toUTF8
            | return .error "unclosed ALG placeholder"
          let refS := sliceStr tb restStart endPos
          let ak ← match ItemKey.parseRef refS with
            | .ok k => pure k
            | .error e => return .error e
          let some abody := renderedAlgBodies.get? ak
            | return .error s!"embedded alg {ak.fmtRef} not rendered"
          let fullPh := algEmbedPrefix ++ refS ++ "}}"
          txt := txt.replace fullPh abody
        pure txt
      else
        stats := { stats with structuralEarly := stats.structuralEarly + 1 }
        let cx : Ctx := { d := decls, closures := #[], depth := 0 }
        pure (renderEarlyBody cx er layout indent)

    if bodyRaw != he.text then
      return .error s!"early {key.fmtRef} (spec.html:{he.line}) rendered HTML differs:\ngot:  {rustDebugStr bodyRaw}\nwant: {rustDebugStr he.text}"
    coveredHtmlEarly := coveredHtmlEarly.insert (key.clause, key.idx)
    splices := splices.push {
      start := he.span.1
      end_ := he.span.2
      text := bodyRaw
      label := s!"early {key.fmtRef}"
    }

  -- 5. Verify 100% coverage & zero unused metadata!
  for ha in html.algs do
    if !coveredHtmlAlgs.contains (ha.clause, ha.idx) then
      return .error s!"spec.html alg {ha.clause}#{ha.idx} (line {ha.line}) not covered by SpecTec"
  for heq in html.eqs do
    if !coveredHtmlEqs.contains (heq.clause, heq.idx) then
      return .error s!"spec.html eq {heq.clause}#{heq.idx} (line {heq.line}) not covered by SpecTec"
  for he in html.early do
    if !coveredHtmlEarly.contains (he.clause, he.idx) then
      return .error s!"spec.html early {he.clause}#{he.idx} (line {he.line}) not covered by SpecTec"

  let mut defItems : Std.TreeSet (String × ItemKey) := {}
  for (k, _) in itemMeta.items do defItems := defItems.insert k
  let mut defPatches : Std.TreeSet (String × ItemKey × String) := {}
  for (k, _) in patches.patches do defPatches := defPatches.insert k
  let mut defAttrs : Std.TreeSet (String × ItemKey × String) := {}
  for (k, _) in patches.attrs do defAttrs := defAttrs.insert k
  let mut defConts : Std.TreeSet (String × ItemKey × String) := {}
  for (k, _) in patches.conts do defConts := defConts.insert k

  if let .error e := checkAllUsed defItems usedItems "item-meta" then return .error e
  if let .error e := checkAllUsed defPatches used.usedPatches "step-patch" then return .error e
  if let .error e := checkAllUsed defAttrs used.usedAttrs "step-attr" then return .error e
  if let .error e := checkAllUsed defConts used.usedConts "step-cont" then return .error e

  let mut patchedHtmlSteps := 0
  for (_, pat) in patches.patches do
    if (pat.kind == "alg" || pat.kind == "row") && pat.html != "<none>" then
      let wrapped := "\n" ++ pat.html ++ "\n"
      if let .ok (_, ps, _) := stepTree wrapped then
        let (t, _) := countStepsInfo ps
        patchedHtmlSteps := patchedHtmlSteps + t

  stats := { stats with
    structuralSteps := stats.totalHtmlSteps - patchedHtmlSteps
    attrOnlySteps := used.usedAttrs.size
  }
  return .ok (splices, stats)

end Tools.SpecTecHtml
