module

public import Tools.SpecTec.Ast
public import Std.Data.TreeSet
public import Std.Data.HashMap

@[expose] public section

/-!
# Alphabetically derived ID tables from parsed SpecTec specifications
-/

namespace Tools.SpecTec

def hexDigitUpper (d : Nat) : Char :=
  if d < 10 then Char.ofNat ('0'.toNat + d)
  else Char.ofNat ('A'.toNat + (d - 10))

partial def natToHexUpperAux (n : Nat) (acc : List Char) : List Char :=
  let d := n % 16
  let acc' := hexDigitUpper d :: acc
  if n / 16 == 0 then acc'
  else natToHexUpperAux (n / 16) acc'

def hex4Upper (n : Nat) : String :=
  let ds := natToHexUpperAux n []
  let pad := if ds.length < 4 then List.replicate (4 - ds.length) '0' else []
  String.ofList (pad ++ ds)

def spellProdChar (c : Char) : String :=
  let n := c.toNat
  if n <= 0x1F || n == 0x7F || n == 0x200C || n == 0x200D then
    s!"&#x{hex4Upper n};"
  else
    c.toString

def terminalText : Terminal → String
  | .text text _ =>
    if text == "`" then
      "```"
    else
      let inner := text.foldl (fun acc c => acc ++ spellProdChar c) ""
      s!"`{inner}`"
  | .cp name => s!"<{name}>"

def symKey : GrammarSym → String
  | .t t => terminalText t
  | .nt n args =>
    if args.isEmpty then
      n
    else
      let xs := args.map fun a =>
        let sg := match a.sign with
          | .plus => "+"
          | .tilde => "~"
          | .quest => "?"
        s!"{sg}{a.param}"
      s!"{n}[{", ".intercalate xs}]"

def lookItemKey : LookItem → String
  | .t t => terminalText t
  | .noLT => "[no LineTerminator here]"

def phraseText : String → String
  | "anyCodePoint" => "any Unicode code point"
  | "idStart" => "any Unicode code point with the Unicode property \u201cID_Start\u201d"
  | "idContinue" => "any Unicode code point with the Unicode property \u201cID_Continue\u201d"
  | "leadSurrogate" => "any Unicode code point in the inclusive interval from U+D800 to U+DBFF"
  | "trailSurrogate" => "any Unicode code point in the inclusive interval from U+DC00 to U+DFFF"
  | "mvAbove10FFFF" => "the MV of |HexDigits| > 0x10FFFF"
  | "mvAtMost10FFFF" => "the MV of |HexDigits| ≤ 0x10FFFF"
  | "mvLead" => "the MV of |Hex4Digits| is in the inclusive interval from 0xD800 to 0xDBFF"
  | "mvTrail" => "the MV of |Hex4Digits| is in the inclusive interval from 0xDC00 to 0xDFFF"
  | "mvNonSurrogate" => "the MV of |Hex4Digits| is not in the inclusive interval from 0xD800 to 0xDFFF"
  | "groupNumberAtMostCount" => "the CapturingGroupNumber of |DecimalEscape| is ≤ CountLeftCapturingParensWithin(the |Pattern| containing |DecimalEscape|)"
  | _ => ""

def altText (a : Alt) : String := Id.run do
  let mut parts : Array String := #[]
  if !a.guard.isEmpty then
    let gs := a.guard.map fun g => s!"{if g.plus then "+" else "~"}{g.param}"
    parts := parts.push s!"[{", ".intercalate gs}]"
  for item in a.rhs do
    match item with
    | .sym s opt =>
      parts := parts.push s!"{symKey s}{if opt then "?" else ""}"
    | .lookahead la =>
      let s := match la with
        | .eq xs => "[lookahead == " ++ " ".intercalate (xs.map lookItemKey) ++ "]"
        | .ne xs => "[lookahead != " ++ " ".intercalate (xs.map lookItemKey) ++ "]"
        | .mem ss =>
          let xs := ss.map fun s => " ".intercalate (s.map lookItemKey)
          "[lookahead ∈ { " ++ ", ".intercalate xs ++ " }]"
        | .notMem ss =>
          let xs := ss.map fun s => " ".intercalate (s.map lookItemKey)
          "[lookahead ∉ { " ++ ", ".intercalate xs ++ " }]"
        | .notMemNt nt => "[lookahead ∉ " ++ nt ++ "]"
      parts := parts.push s
    | .noLT => parts := parts.push "[no LineTerminator here]"
    | .empty => parts := parts.push "[empty]"
    | .butNot b (.sym ex) =>
      parts := parts.push s!"{symKey b} but not {symKey ex}"
    | .butNot b (.oneOf syms orSep) =>
      let sep := if orSep then " or " else " "
      parts := parts.push s!"{symKey b} but not one of {sep.intercalate (syms.map symKey)}"
    | .onlyIf c => parts := parts.push s!"[> but only if {phraseText c}]"
    | .phrase p => parts := parts.push s!"> {phraseText p}"
  " ".intercalate parts.toList

def colonsStr : Colons → String
  | .one => ":"
  | .two => "::"
  | .three => ":::"

def optCount (a : Alt) : Nat :=
  a.rhs.foldl (fun acc i => match i with | .sym _ true => acc + 1 | _ => acc) 0

def masks (k : Nat) : List (List Bool) :=
  (List.range (1 <<< k)).map fun m =>
    (List.range k).reverse.map fun j => ((m >>> j) &&& 1) == 1

def maskText (m : List Bool) : String :=
  if m.isEmpty then
    "-"
  else
    String.ofList (m.map fun b => if b then '1' else '0')

def collectRuleProds (r : Rule) (out : Std.TreeSet String) : Std.TreeSet String := Id.run do
  let mut out := out
  let gtitle := r.grammar.leanTitle
  let col := colonsStr r.colons
  match r.body with
  | .alts alts =>
    for a in alts do
      let txt := altText a
      let cname := s!"{r.lhs} {col} {txt}"
      let k := optCount a
      for mask in masks k do
        out := out.insert s!"{gtitle} {maskText mask} {cname}"
  | .oneOf rows =>
    for row in rows do
      for t in row do
        let cname := s!"{r.lhs} {col} {terminalText t}"
        out := out.insert s!"{gtitle} - {cname}"
  out

structure IdTable where
  kind : String
  names : Array String
  byName : Std.HashMap String Nat
  deriving Inhabited

def IdTable.fromSet (kind : String) (set : Std.TreeSet String) : IdTable := Id.run do
  let list := set.toList
  let mut names : Array String := Array.mkEmpty list.length
  let mut byName : Std.HashMap String Nat := {}
  let mut id := 0
  for name in list do
    byName := byName.insert name id
    names := names.push name
    id := id + 1
  { kind, names, byName }

def IdTable.get (t : IdTable) (name : String) : Except String Nat :=
  match t.byName[name]? with
  | some id => .ok id
  | none => .error s!"unknown entry `{name}` in {t.kind} table"

structure Ids where
  clause : IdTable
  enum_ : IdTable
  field : IdTable
  method : IdTable
  nt : IdTable
  param : IdTable
  prim : IdTable
  prod : IdTable
  sdo : IdTable
  sort : IdTable
  table : IdTable
  deriving Inhabited

structure Collector where
  clause : Std.TreeSet String := {}
  enum_ : Std.TreeSet String := {}
  field : Std.TreeSet String := {}
  method : Std.TreeSet String := {}
  nt : Std.TreeSet String := {}
  param : Std.TreeSet String := {}
  prim : Std.TreeSet String := {}
  prod : Std.TreeSet String := {}
  sdo : Std.TreeSet String := {}
  sort : Std.TreeSet String := {}
  table : Std.TreeSet String := {}

abbrev CollectM := StateM Collector

def visitAlgRef (a : AlgRef) : CollectM Unit :=
  modify fun c => { c with clause := c.clause.insert a.clause }

def visitCallee : Callee → CollectM Unit
  | .alg a => visitAlgRef a
  | .prim p =>
    if !p.isEmpty then
      modify fun c => { c with prim := c.prim.insert p }
    else
      pure ()

def visitVal : ValLit → CollectM Unit
  | .err f => modify fun c => { c with field := c.field.insert f }
  | _ => pure ()

mutual

partial def visitExpr : Expr → CollectM Unit
  | .var _ | .bnd _ | .math _ _ | .codeUnit _ _ _ | .codePoint _ _ _
  | .code _ | .term _ | .thisNode | .thisValue | .newTarget | .closure _ => pure ()
  | .val v => visitVal v
  | .enum_ en => modify fun c => { c with enum_ := c.enum_.insert en }
  | .param p => modify fun c => { c with param := c.param.insert p }
  | .intrinsic f | .fieldName f => modify fun c => { c with field := c.field.insert f }
  | .nt n args => do
    modify fun c => { c with nt := c.nt.insert n }
    for a in args do
      modify fun c => { c with param := c.param.insert a.param }
  | .prod ps => do
    for p in ps do
      modify fun c => { c with prod := c.prod.insert p }
  | .call cal args => do
    visitCallee cal
    for a in args do
      visitExpr a
  | .callAt a args => do
    visitAlgRef a
    for ar in args do
      visitExpr ar
  | .sdo sd sub args => do
    modify fun c => { c with sdo := c.sdo.insert sd }
    visitExpr sub
    for a in args do
      visitExpr a
  | .component f sub => do
    modify fun c => { c with field := c.field.insert f }
    visitExpr sub
  | .field o f => do
    visitExpr o
    modify fun c => { c with field := c.field.insert f }
  | .iMethod o f args => do
    visitExpr o
    modify fun c => { c with field := c.field.insert f }
    for a in args do
      visitExpr a
  | .cMethod o m args => do
    visitExpr o
    modify fun c => { c with method := c.method.insert m }
    for a in args do
      visitExpr a
  | .apply f args => do
    visitExpr f
    for a in args do
      visitExpr a
  | .index o i => do
    visitExpr o
    visitExpr i
  | .q x | .bang x | .un _ x | .paren x | .resumedWith x => visitExpr x
  | .bin _ a b => do
    visitExpr a
    visitExpr b
  | .list es => do
    for x in es do
      visitExpr x
  | .record so fs => do
    if let some s := so then
      modify fun c => { c with sort := c.sort.insert s }
    for .mk f v in fs do
      modify fun c => { c with field := c.field.insert f }
      visitExpr v
  | .child _ n => modify fun c => { c with nt := c.nt.insert n }
  | .childOf o n => do
    visitExpr o
    modify fun c => { c with nt := c.nt.insert n }
  | .xref cl | .definition cl => modify fun c => { c with clause := c.clause.insert cl }
  | .table t => modify fun c => { c with table := c.table.insert t }
  | .tableStep t k => do
    modify fun c => { c with table := c.table.insert t }
    visitExpr k
  | .data (.sort s) => modify fun c => { c with sort := c.sort.insert s }
  | .data _ => pure ()
  | .ofCond cond => visitCond cond

partial def visitPred : Pred → CollectM Unit
  | .isVal _ _ vals => do
    for v in vals do
      visitExpr v
  | .isTy _ _ tys => do
    for t in tys do
      visitTy t
  | .call callee args _ => do
    visitCallee callee
    for a in args do
      visitExpr a

partial def visitCond : Cond → CollectM Unit
  | .preds e p rest => do
    visitExpr e
    visitPred p
    for .mk _ pr in rest do
      visitPred pr
  | .rel _ a b => do
    visitExpr a
    visitExpr b
  | .and cs | .or cs => do
    for x in cs do
      visitCond x
  | .paren x => visitCond x
  | .alg a => visitAlgRef a
  | .expr e => visitExpr e
  | .pass _ => pure ()

partial def visitTy : TyExpr → CollectM Unit
  | .sort mods srt => do
    for m in mods do
      modify fun c => { c with sort := c.sort.insert m }
    modify fun c => { c with sort := c.sort.insert srt }
  | .listOf inner | .seqOf inner => visitTy inner
  | .union ts => do
    for x in ts do
      visitTy x
  | .completion o => do
    if let some inner := o then
      visitTy inner
  | .interval base lo hi => do
    visitTy base
    visitExpr lo
    visitExpr hi
  | .value e => visitExpr e
  | .var _ | .doc _ => pure ()
  | .nt n => modify fun c => { c with nt := c.nt.insert n }
  | .record fs => do
    for .mk f v in fs do
      modify fun c => { c with field := c.field.insert f }
      visitTy v
  | .that base p rest => do
    visitTy base
    visitPred p
    for .mk _ pr in rest do
      visitPred pr
  | .pred p => visitPred p
  | .butNot a b => do
    visitTy a
    visitTy b

end

mutual

partial def visitBody : Body → CollectM Unit
  | .inline st => visitStmt st
  | .block ns => visitStmts ns

partial def visitStmts (ns : List Stmt) : CollectM Unit := do
  for st in ns do
    visitStmt st

partial def visitStmt : Stmt → CollectM Unit
  | .let_ _ e | .perform e | .throwVal e => visitExpr e
  | .set pl e => do
    match pl with
    | .var _ => pure ()
    | .field o f =>
      visitExpr o
      modify fun c => { c with field := c.field.insert f }
    | .expr lhs => visitExpr lhs
    visitExpr e
  | .ret oe => do
    if let some e := oe then
      visitExpr e
  | .if_ c bd arms els => do
    visitCond c
    visitBody bd
    for .mk ac ab in arms do
      if let some cond := ac then
        visitCond cond
      visitBody ab
    if let some (.mk ac ab) := els then
      if let some cond := ac then
        visitCond cond
      visitBody ab
  | .ifElse c s1 s2 => do
    visitCond c
    visitStmt s1
    visitStmt s2
  | .assert c | .assertAlways c => visitCond c
  | .assertIf c d => do
    visitCond c
    visitCond d
  | .unreachable _ | .note _ | .resumeTop => pure ()
  | .repeat_ ns | .block ns => visitStmts ns
  | .repeatWhile c ns | .repeatUntil c ns => do
    visitCond c
    visitStmts ns
  | .forEach _ ty list _ body => do
    if let some t := ty then
      visitTy t
    visitExpr list
    visitBody body
  | .forEachRec fields _ list body => do
    for f in fields do
      modify fun c => { c with field := c.field.insert f }
    visitExpr list
    visitBody body
  | .forRange _ lo _ hi _ _ body => do
    visitExpr lo
    visitExpr hi
    visitBody body
  | .forKeys _ obj cond _ body => do
    visitExpr obj
    visitCond cond
    visitBody body
  | .forIndex _ list body => do
    visitExpr list
    visitBody body
  | .forChildren _ body => visitBody body
  | .forChildrenOf _ expr body => do
    visitExpr expr
    visitBody body
  | .repeatN e ns => do
    visitExpr e
    visitStmts ns
  | .suspend e _ | .push e _ | .remove e _ => visitExpr e
  | .removeRestore a b | .resume a b | .setCodeState a b => do
    visitExpr a
    visitExpr b
  | .resumeLet ctx val _ => do
    visitExpr ctx
    visitExpr val

end

def visitHeader (h : Header) : CollectM Unit := do
  if let some (_, t) := h.recv then
    visitTy t
  for p in h.params do
    if let some t := p.ty then
      visitTy t
  if let some t := h.ret then
    visitTy t

def visitClosures (cs : List CloLit) : CollectM Unit := do
  for cl in cs do
    visitStmts cl.body

def visitGsym : GrammarSym → CollectM Unit
  | .nt n args => do
    modify fun c => { c with nt := c.nt.insert n }
    for a in args do
      modify fun c => { c with param := c.param.insert a.param }
  | .t _ => pure ()

partial def visitEarlySent : EarlySent → CollectM Unit
  | .syntaxError _ cond unless_ => do
    visitCond cond
    if let some (_, d) := unless_ then
      visitCond d
  | .syntaxErrorIns a b => do
    visitCond a
    visitCond b
  | .mustCover e t => do
    visitExpr e
    visitTy t
  | .rulesApplied ps _ => do
    for p in ps do
      modify fun c => { c with prod := c.prod.insert p }
  | .ifInline c inner => do
    visitCond c
    visitEarlySent inner
  | .info st | .stmt st => visitStmt st
  | .notApplied c st => do
    visitCond c
    visitStmt st
  | .forEachIn _ ty list cond st => do
    visitTy ty
    visitExpr list
    visitCond cond
    visitStmt st

def visitTty : TTy → CollectM Unit
  | .ty t => visitTy t
  | .records fs => do
    for .mk f t in fs do
      modify fun c => { c with field := c.field.insert f }
      visitTy t

partial def visitCellBody : CellBody → CollectM Unit
  | .field f | .component f => modify fun c => { c with field := c.field.insert f }
  | .ty t => visitTty t
  | .sig g => do
    match g.kind with
    | .field => modify fun c => { c with field := c.field.insert g.name }
    | .method => modify fun c => { c with method := c.method.insert g.name }
    for p in g.params do
      visitTty p.ty
    visitTty g.ret
  | .stmt st => visitStmt st
  | .alg a => visitAlgRef a
  | .expr e => visitExpr e
  | .op cl => modify fun c => { c with clause := c.clause.insert cl }
  | .lines cs => do
    for cb in cs do
      visitCellBody cb
  | .dfn cb | .code cb | .link _ cb => visitCellBody cb
  | .name _ | .raw _ | .text _ => pure ()

def visitRval : RVal → CollectM Unit
  | .created a => visitAlgRef a
  | _ => pure ()

def visitRprop (p : RProp) : CollectM Unit := do
  modify fun c => { c with clause := c.clause.insert p.clause }
  if let .data v := p.val then
    visitRval v

def visitDecl : Decl → CollectM Unit
  | .clause id _ => modify fun c => { c with clause := c.clause.insert id }
  | .field f => modify fun c => { c with field := c.field.insert f }
  | .enum_ e => modify fun c => { c with enum_ := c.enum_.insert e }
  | .method m => modify fun c => { c with method := c.method.insert m }
  | .externDef name _ _ =>
    if !name.isEmpty then
      modify fun c => { c with prim := c.prim.insert name }
    else
      pure ()
  | .syntax_ name def_ => do
    modify fun c => { c with sort := c.sort.insert name }
    if let some sd := def_ then
      for s in sd.superSorts do
        modify fun c => { c with sort := c.sort.insert s }
      match sd.test with
      | .none => pure ()
      | .alg a => visitAlgRef a
      | .prim pname args _ =>
        if !pname.isEmpty then
          modify fun c => { c with prim := c.prim.insert pname }
        for arg in args do
          if let .enum_ e := arg then
            modify fun c => { c with enum_ := c.enum_.insert e }
  | .sdo name header default => do
    modify fun c => { c with sdo := c.sdo.insert name }
    if let some h := header then
      if let some (_, t) := h.recv then
        visitTy t
      for p in h.params do
        if let some t := p.ty then
          visitTy t
      if let some t := h.ret then
        visitTy t
    if let some a := default then
      visitAlgRef a
  | .checkedJobs cs => do
    for cl in cs do
      modify fun c => { c with clause := c.clause.insert cl }
  | .sortAlias _ to => modify fun c => { c with sort := c.sort.insert to }
  | .grammarAlt nt _ => modify fun c => { c with nt := c.nt.insert nt }
  | .clauseProds cl prods => do
    modify fun c => { c with clause := c.clause.insert cl }
    for p in prods do
      modify fun c => { c with prod := c.prod.insert p }

def visitItem : TopItem → CollectM Unit
  | .decl d => visitDecl d
  | .param p => modify fun c => { c with param := c.param.insert p }
  | .nt n => modify fun c => { c with nt := c.nt.insert n }
  | .block b => do
    modify fun c => { c with clause := c.clause.insert b.clause }
    if let .supplemental n := b.kind then
      modify fun c => { c with nt := c.nt.insert n }
    for r in b.rules do
      modify fun c => { c with nt := c.nt.insert r }
  | .goal g => do
    modify fun c => { c with nt := c.nt.insert g.nt }
    for a in g.args do
      modify fun c => { c with param := c.param.insert a.param }
  | .cover cv => do
    modify fun c =>
      { c with
        prod := c.prod.insert cv.context
        nt := (c.nt.insert cv.cover).insert cv.refined }
  | .semi s => modify fun c => { c with prod := c.prod.insert s.prod }
  | .rule r => do
    modify fun c => { c with nt := c.nt.insert r.lhs }
    for p in r.params do
      modify fun c => { c with param := c.param.insert p }
    modify fun c => { c with prod := collectRuleProds r c.prod }
    if let .alts alts := r.body then
      for a in alts do
        for g in a.guard do
          modify fun c => { c with param := c.param.insert g.param }
        for it in a.rhs do
          match it with
          | .sym s _ => visitGsym s
          | .lookahead (.notMemNt n) => modify fun c => { c with nt := c.nt.insert n }
          | .butNot s ex =>
            visitGsym s
            match ex with
            | .sym e => visitGsym e
            | .oneOf syms _ =>
              for e in syms do
                visitGsym e
          | _ => pure ()
  | .early er => do
    visitAlgRef er.id
    modify fun c => { c with sdo := c.sdo.insert er.sdo }
    for p in er.prods do
      modify fun c => { c with prod := c.prod.insert p }
    for es in er.sentences do
      visitEarlySent es
  | .table t => do
    modify fun c => { c with table := c.table.insert t.name }
    if let some b := t.body then
      modify fun c => { c with clause := c.clause.insert b.clause }
      for row in b.rows do
        for cell in row do
          visitCellBody cell.body
  | .symbols _ => pure ()
  | .rObj o => do
    modify fun c => { c with clause := c.clause.insert o.clause }
    for n in o.names do
      modify fun c => { c with field := c.field.insert n }
    for k in o.keys do
      modify fun c => { c with field := c.field.insert k }
    if let .exotic cl := o.kind then
      modify fun c => { c with clause := c.clause.insert cl }
    for (f, v) in o.slots do
      modify fun c => { c with field := c.field.insert f }
      visitRval v
    if let some fn_ := o.fn_ then
      if let some a := fn_.alg then
        visitAlgRef a
    for p in o.props do
      visitRprop p
  | .clauseProps cp => do
    modify fun c => { c with clause := c.clause.insert cp.clause }
    for p in cp.props do
      visitRprop p
  | .def_ a => do
    visitAlgRef a.id
    visitHeader a.header
    visitStmts a.body
    visitClosures a.closures
  | .sdoRow r => do
    visitAlgRef r.id
    modify fun c => { c with sdo := c.sdo.insert r.sdo }
    for p in r.prods do
      modify fun c => { c with prod := c.prod.insert p }
    visitStmts r.steps
    visitClosures r.closures
  | .specModule _ => pure ()

def Ids.fromSpec (spec : Spec) : Ids :=
  let act : CollectM Unit := do
    for (f : SpecFile) in spec.files do
      for item in f.items do
        visitItem item
  let (_, c) := act.run {}
  { clause := IdTable.fromSet "clause" c.clause
    enum_ := IdTable.fromSet "enum" c.enum_
    field := IdTable.fromSet "field" c.field
    method := IdTable.fromSet "method" c.method
    nt := IdTable.fromSet "nt" c.nt
    param := IdTable.fromSet "param" c.param
    prim := IdTable.fromSet "prim" c.prim
    prod := IdTable.fromSet "prod" c.prod
    sdo := IdTable.fromSet "sdo" c.sdo
    sort := IdTable.fromSet "sort" c.sort
    table := IdTable.fromSet "table" c.table }

end Tools.SpecTec
