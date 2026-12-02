module

public import Tools.SpecTec.Ast
public import Tools.SpecTecHtml.HtmlScan
public import Tools.SpecTecHtml.Meta
public import Std.Data.HashMap

@[expose] public section

namespace Tools.SpecTecHtml

open Tools.SpecTec

scoped instance : Inhabited CloLit :=
  ⟨{ kind := .abstract, atomic := false, params := none, captures := [], frame := none, body := [] }⟩

scoped instance : Inhabited Arm :=
  ⟨.mk none (.block [])⟩

structure Out where
  inline : String
  trailing : String := ""
  deriving Repr, BEq, Inhabited

def Out.raw (s : String) : Out :=
  { inline := s, trailing := "" }

structure DeclsCtx where
  ops : Std.HashMap String String := {}
  templates : CallTemplates := {}
  deriving Inhabited

def DeclsCtx.fromSpec (spec : Spec) (templates : CallTemplates) : DeclsCtx := Id.run do
  let mut ops : Std.HashMap String String := {}
  for f in spec.files do
    for item in f.items do
      match item with
      | .decl (.clause id (some op)) =>
        ops := ops.insert id op
      | .def_ a =>
        if !ops.contains a.id.clause then
          ops := ops.insert a.id.clause a.name
      | _ => pure ()
  return { ops, templates }

def DeclsCtx.opName (self : DeclsCtx) (clause : String) : String :=
  self.ops.getD clause clause

structure Ctx where
  d : DeclsCtx
  closures : Array CloLit
  depth : Nat := 0
  deriving Inhabited

def Ctx.deeper (self : Ctx) : Ctx :=
  { self with depth := self.depth + 1 }

def substVars (pat : String) (params : List String) (args : Array String) : String := Id.run do
  let pb := pat.toUTF8
  let n := pb.size
  let paramsArr := params.toArray
  let mut out := ByteArray.emptyWithCapacity (n + 32)
  let mut i := 0
  while i < n do
    if pb[i]! == '_'.toNat.toUInt8 then
      if let some endPos := findByteFrom pb (i + 1) n '_'.toNat.toUInt8 then
        let name := sliceStr pb (i + 1) endPos
        let norm := name.replace " " "_"
        let mut pidxOpt : Option Nat := none
        for k in [0:paramsArr.size] do
          let p := paramsArr[k]!
          if p == name || p == norm then
            pidxOpt := some k
            break
        if let some pidx := pidxOpt then
          if pidx < args.size then
            let vb := args[pidx]!.toUTF8
            out := vb.copySlice 0 out out.size vb.size false
            i := endPos + 1
            continue
    out := pb.copySlice i out out.size 1 false
    i := i + 1
  return String.fromUTF8! out

def renderPhCallWith (renderExprFn : Ctx → Expr → Out) (cx : Ctx) (t : PhTemplate) (args : List Expr) : Option Out := Id.run do
  if args.length != t.params.length then
    return none
  let mut renderedArgs : Array String := Array.mkEmpty args.length
  for a in args do
    let o := renderExprFn cx a
    if !o.trailing.isEmpty then
      return none
    renderedArgs := renderedArgs.push o.inline
  let text := substVars t.pattern t.params renderedArgs
  return some (Out.raw text)

def englishList (items : Array String) (conj : String) : String :=
  match items.size with
  | 0 => ""
  | 1 => items[0]!
  | 2 => s!"{items[0]!} {conj} {items[1]!}"
  | n =>
    let init := (items.extract 0 (n - 1)).toList
    ", ".intercalate init ++ s!", {conj} {items[n - 1]!}"

def renderPrimCallWith
    (renderExprFn : Ctx → Expr → Out)
    (cx : Ctx)
    (templates : CallTemplates)
    (name : String)
    (args : List Expr)
    (wantStmt : Bool) : Option Out := Id.run do
  if name == "WellKnownSymbol" then
    if let [.val (.str s)] := args then
      return some (Out.raw s!"%{s}%")
  if name == "GrammarSymbol" then
    if let [.nt nt _] := args then
      return some (Out.raw s!"the |{nt}| grammar symbol")
  if name == "Component" then
    if let [obj, .fieldName f] := args then
      if let .call (.prim r) a := obj then
        if r == "Running" && a.isEmpty then
          return some (Out.raw s!"the running execution context's {f}")
      return some (Out.raw s!"the {f} of {(renderExprFn cx obj).inline}")
  if name == "CoveredBy" then
    if let [.nt nt _, sub] := args then
      return some (Out.raw s!"the |{nt}| that is covered by {(renderExprFn cx sub).inline}")
  if name == "ListElem" then
    if let [.data (.choice k), list] := args then
      let ls := (renderExprFn cx list).inline
      let ord? := match k with
        | 0 => some "sole"
        | 1 => some "first"
        | 2 => some "last"
        | _ => none
      match ord? with
      | some ord => return some (Out.raw s!"the {ord} element of {ls}")
      | none => return none
  if name == "AgentRecord" then
    if args.isEmpty then
      return some (Out.raw "the surrounding agent's Agent Record")
  if name == "CodeUnit" then
    if let [arg] := args then
      if let .codeUnit _ d (some nm) := arg then
        return some (Out.raw s!"the code unit 0x{d} ({nm})")
      return some (Out.raw s!"the code unit {(renderExprFn cx arg).inline}")

  let some pt := templates.prims.get? name
    | return none
  if wantStmt && pt.kind != "stmt" then
    return none
  if !wantStmt && pt.kind == "stmt" then
    return none

  let mut cleanArgs : Array Expr := #[]
  for a in args do
    match a with
    | .data (.choice _) => pure ()
    | _ => cleanArgs := cleanArgs.push a

  if containsSubstr pt.pattern "{list}" then
    if cleanArgs.size == 1 then
      match cleanArgs[0]! with
      | .list es =>
        let mut v : Array String := Array.mkEmpty es.length
        for e in es do
          let o := renderExprFn cx e
          if !o.trailing.isEmpty then
            return none
          v := v.push o.inline
        return some (Out.raw (pt.pattern.replace "{list}" (englishList v "and")))
      | other =>
        let o := renderExprFn cx other
        return some (Out.raw (pt.pattern.replace "{list}" o.inline))
    else
      let mut v : Array String := Array.mkEmpty cleanArgs.size
      for e in cleanArgs do
        let o := renderExprFn cx e
        if !o.trailing.isEmpty then
          return none
        v := v.push o.inline
      return some (Out.raw (pt.pattern.replace "{list}" (englishList v "and")))

  if containsSubstr pt.pattern "{args}" then
    let mut xs : Array String := Array.mkEmpty cleanArgs.size
    for a in cleanArgs do
      let o := renderExprFn cx a
      if !o.trailing.isEmpty then
        return none
      xs := xs.push o.inline
    return some (Out.raw (pt.pattern.replace "{args}" (", ".intercalate xs.toList)))

  let mut s := pt.pattern
  for i in [0:cleanArgs.size] do
    let ph := "{" ++ toString i ++ "}"
    if containsSubstr s ph then
      let o := renderExprFn cx cleanArgs[i]!
      if !o.trailing.isEmpty then
        return none
      s := s.replace ph o.inline

  if containsSubstr s "{" && containsSubstr s "}" then
    for idx in [0:8] do
      if containsSubstr s ("{" ++ toString idx ++ "}") then
        return none

  return some (Out.raw s)

end Tools.SpecTecHtml
