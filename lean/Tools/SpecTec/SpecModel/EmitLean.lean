module

public import Tools.SpecTec.Ast
public import Tools.SpecTec.SpecModel.Ast
public import Std.Data.TreeMap

@[expose] public section

/-!
# Lean 4 code emitter for `spec_model` modules (`lean/Ecma/Gen/Prose*.lean`)
-/

namespace Tools.SpecTec.SpecModel.EmitLean

def escStr (s : String) : String :=
  let body := s.foldl (init := "") fun acc c =>
    match c with
    | '\\' => acc ++ "\\\\"
    | '"'  => acc ++ "\\\""
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '\t' => acc ++ "\\t"
    | ch   => acc.push ch
  "\"" ++ body ++ "\""

def escChar (ch : Char) : String :=
  match ch with
  | '\\' => "'\\\\'"
  | '\'' => "'\\''"
  | '\n' => "'\\n'"
  | '\r' => "'\\r'"
  | '\t' => "'\\t'"
  | c    => s!"'{c}'"

def spaces (n : Nat) : String :=
  String.ofList (List.replicate n ' ')

def pushDoc (out : String) (ind : Nat) (doc : Option String) (bang : Bool) : String := Id.run do
  let some d := doc | return out
  let pfx := spaces ind
  if bang then
    return out ++ s!"{pfx}/-!\n{d}\n{pfx}-/\n"
  else if !d.contains '\n' then
    return out ++ s!"{pfx}/-- {d} -/\n"
  else
    let mut o := out
    let parts := d.splitOn "\n"
    let first := parts.headD ""
    let rest := parts.drop 1
    o := o ++ s!"{pfx}/-- {first}\n"
    let len := rest.length
    let mut i := 0
    for line in rest do
      let last := i + 1 == len
      if last then
        if line.isEmpty then
          o := o ++ s!"{pfx}-/\n"
        else
          o := o ++ s!"{pfx}{line} -/\n"
      else if line.isEmpty then
        o := o ++ "\n"
      else
        o := o ++ s!"{pfx}{line}\n"
      i := i + 1
    return o

def emitLit : MLit → String
  | .int n => toString n
  | .hex s => s
  | .str s => escStr s
  | .char c => escChar c
  | .bool true => "true"
  | .bool false => "false"
  | .unit => "()"

partial def emitPat (p : MPat) (prec : Nat) : String :=
  match p with
  | .wild => "_"
  | .dots => ".."
  | .var v => v
  | .lit l => emitLit l
  | .tag t args =>
    if args.isEmpty then
      s!".{t}"
    else
      let xs := args.map fun a => emitPat a 100
      let res := s!".{t} {" ".intercalate xs}"
      if prec > 90 then s!"({res})" else res
  | .ctor c args =>
    if args.isEmpty then
      c
    else
      let xs := args.map fun a => emitPat a 100
      let res := s!"{c} {" ".intercalate xs}"
      if prec > 90 then s!"({res})" else res
  | .tuple ps =>
    let xs := ps.map fun a => emitPat a 0
    s!"({", ".intercalate xs})"
  | .anonCtor ps =>
    let xs := ps.map fun a => emitPat a 0
    s!"⟨{", ".intercalate xs}⟩"
  | .list ps =>
    let xs := ps.map fun a => emitPat a 0
    s!"[{", ".intercalate xs}]"
  | .cons h t =>
    let ls := emitPat h 68
    let rs := emitPat t 67
    let res := s!"{ls} :: {rs}"
    if prec > 67 then s!"({res})" else res
  | .addNat v n =>
    let res := s!"{v} + {n}"
    if prec > 65 then s!"({res})" else res
  | .or ps =>
    let xs := ps.map fun a => emitPat a 11
    let res := " | ".intercalate xs
    if prec > 10 then s!"({res})" else res
  | .as_ v inner => s!"{v}@({emitPat inner 0})"

def binOpPrec : MBinOp → Nat
  | .pow => 80
  | .mul | .div | .mod => 70
  | .cons => 67
  | .add | .sub | .append => 65
  | .boolEq | .boolNe | .lt | .le | .gt | .ge | .eq | .ne | .mem | .notMem => 50
  | .boolAnd | .and | .times => 35
  | .boolOr | .or | .sum => 30
  | .iff => 20

def binOpStr : MBinOp → String
  | .pow => "^"
  | .mul => "*"
  | .div => "/"
  | .mod => "%"
  | .add => "+"
  | .sub => "-"
  | .append => "++"
  | .cons => "::"
  | .times => "×"
  | .sum => "⊕"
  | .boolEq => "=="
  | .boolNe => "!="
  | .lt => "<"
  | .le => "≤"
  | .gt => ">"
  | .ge => "≥"
  | .eq => "="
  | .ne => "≠"
  | .mem => "∈"
  | .notMem => "∉"
  | .boolAnd => "&&"
  | .boolOr => "||"
  | .and => "∧"
  | .or => "∨"
  | .iff => "↔"

def binOpRightAssoc : MBinOp → Bool
  | .pow | .cons | .times | .sum | .and | .or => true
  | _ => false

def leanExprPrec : MExpr → Nat
  | .ident _ | .tag _ | .lit _ | .list _ | .tuple _ | .anonCtor _
  | .structLit _ _ | .ascribe _ _ => 100
  | .proj _ _ | .index _ _ | .indexOpt _ _ => 95
  | .call _ _ => 90
  | .unOp .neg _ => 75
  | .unOp .bind _ => 100
  | .unOp .boolNot _ => 40
  | .unOp .propNot x =>
    match x with
    | .quant _ _ _ => 0
    | _ => 40
  | .binOp op _ _ => binOpPrec op
  | .matches_ _ _ => 45
  | .arrow _ _ _ => 25
  | .quant _ _ _ | .fun_ _ _ | .funCases _ | .let_ _ _ _ _ _
  | .if_ _ _ _ | .match_ _ _ | .do_ _ => 0

def wrap (e : MExpr) (min : Nat) (s : String) : String :=
  if leanExprPrec e < min then s!"({s})" else s

def isNegativeLit : MExpr → Bool
  | .unOp .neg (.lit (.int _)) => true
  | .unOp .neg (.lit (.hex _)) => true
  | _ => false

mutual

partial def emitBinder (b : MBinder) : String :=
  match b with
  | .explicit names (some t) => "(" ++ " ".intercalate names ++ " : " ++ emitExpr t ++ ")"
  | .explicit names none => "(" ++ " ".intercalate names ++ ")"
  | .implicit names (some t) => "{" ++ " ".intercalate names ++ " : " ++ emitExpr t ++ "}"
  | .implicit names none => "{" ++ " ".intercalate names ++ "}"
  | .bare n => n
  | .mem name coll => s!"{name} ∈ {emitExpr coll}"
  | .rel name op bound =>
    let sym := match op with
      | .lt => "<"
      | .le => "≤"
    s!"{name} {sym} {emitExpr bound}"

partial def emitBinders (bs : List MBinder) : String :=
  " ".intercalate (bs.map emitBinder)

partial def emitFunParam (p : MFunParam) : String :=
  match p with
  | .pat pat =>
    match pat with
    | .var _ | .wild | .tuple _ | .anonCtor _ | .list _ => emitPat pat 0
    | _ => s!"({emitPat pat 0})"
  | .explicit names ty => "(" ++ " ".intercalate names ++ " : " ++ emitExpr ty ++ ")"
  | .implicit names (some t) => "{" ++ " ".intercalate names ++ " : " ++ emitExpr t ++ "}"
  | .implicit names none => "{" ++ " ".intercalate names ++ "}"

partial def emitArm (arm : MMatchArm) (ind : Nat) : String :=
  match arm with
  | .mk alts rhs =>
    let pfx := spaces ind
    let altStrs := alts.map fun row => ", ".intercalate (row.map fun p => emitPat p 0)
    s!"{pfx}| {" | ".intercalate altStrs} => {emitExprInd rhs (ind + 2)}"

partial def emitDoStmt (st : MDoStmt) (ind : Nat) : String := Id.run do
  let pfx := spaces ind
  match st with
  | .letBind pat ty val =>
    let tys := match ty with
      | some t => s!" : {emitExprInd t ind}"
      | none => ""
    return s!"{pfx}let {emitPat pat 0}{tys} ← {emitExprInd val ind}"
  | .letPure pat ty val =>
    let tys := match ty with
      | some t => s!" : {emitExprInd t ind}"
      | none => ""
    return s!"{pfx}let {emitPat pat 0}{tys} := {emitExprInd val ind}"
  | .ret e =>
    return s!"{pfx}return {emitExprInd e ind}"
  | .if_ cond thenBranch elseBranch =>
    let mut out := s!"{pfx}if {emitExprInd cond ind} then\n"
    let mut i := 0
    for s in thenBranch do
      if i > 0 then
        out := out.push '\n'
      out := out ++ emitDoStmt s (ind + 2)
      i := i + 1
    if let some eb := elseBranch then
      out := out ++ s!"\n{pfx}else\n"
      let mut j := 0
      for s in eb do
        if j > 0 then
          out := out.push '\n'
        out := out ++ emitDoStmt s (ind + 2)
        j := j + 1
    return out
  | .expr e =>
    return s!"{pfx}{emitExprInd e ind}"

partial def emitExpr (e : MExpr) : String :=
  emitExprInd e 2

partial def emitExprInd (e : MExpr) (ind : Nat) : String := Id.run do
  match e with
  | .ident s => return s
  | .tag t => return s!".{t}"
  | .lit l => return emitLit l
  | .proj base f =>
    let b := wrap base 95 (emitExprInd base ind)
    return s!"{b}.{f}"
  | .call callee args =>
    let c := wrap callee 90 (emitExprInd callee ind)
    let xs := args.map fun a =>
      match a with
      | .pos x =>
        if isNegativeLit x then
          s!"({emitExprInd x ind})"
        else
          wrap x 95 (emitExprInd x ind)
      | .named k x => s!"({k} := {emitExprInd x ind})"
    if xs.isEmpty then
      return c
    else
      return s!"{c} {" ".intercalate xs}"
  | .index base idx =>
    let b := wrap base 95 (emitExprInd base ind)
    return s!"{b}[{emitExprInd idx ind}]"
  | .indexOpt base idx =>
    let b := wrap base 95 (emitExprInd base ind)
    return s!"{b}[{emitExprInd idx ind}]?"
  | .list xs =>
    let ps := xs.map fun x => emitExprInd x ind
    return s!"[{", ".intercalate ps}]"
  | .tuple xs =>
    let ps := xs.map fun x => emitExprInd x ind
    return s!"({", ".intercalate ps})"
  | .anonCtor xs =>
    let ps := xs.map fun x => emitExprInd x ind
    return s!"⟨{", ".intercalate ps}⟩"
  | .structLit base fields =>
    let b := match base with
      | some x => s!"{emitExprInd x ind} with "
      | none => ""
    let fs := fields.map fun
      | .mk k (some v) => s!"{k} := {emitExprInd v ind}"
      | .mk k none => k
    if b.isEmpty && fs.isEmpty then
      return "{}"
    else
      return "{ " ++ b ++ ", ".intercalate fs ++ " }"
  | .unOp .neg x =>
    let s := wrap x 95 (emitExprInd x ind)
    return s!"-{s}"
  | .unOp .boolNot x =>
    let min := match x with
      | .call _ _ | .proj _ _ | .index _ _ | .indexOpt _ _ | .ident _ | .lit _ => 41
      | _ => 100
    let s := wrap x min (emitExprInd x ind)
    if s.startsWith "[" then
      return s!"!({s})"
    else
      return s!"!{s}"
  | .unOp .bind x =>
    return s!"(← {emitExprInd x ind})"
  | .unOp .propNot x =>
    match x with
    | .quant _ _ _ => return s!"¬{emitExprInd x ind}"
    | _ =>
      let s := wrap x 41 (emitExprInd x ind)
      return s!"¬ {s}"
  | .binOp op a b =>
    let p := binOpPrec op
    let lmin := if binOpRightAssoc op || p == 50 then p + 1 else p
    let bIsBinderish := match b with
      | .quant _ _ _ | .let_ _ _ _ _ _ | .if_ _ _ _ | .fun_ _ _ | .funCases _ | .match_ _ _ | .do_ _ => true
      | _ => false
    let opAllowsLowRhs := match op with
      | .eq | .ne | .and | .or | .iff => true
      | _ => false
    let bIsPropNot := match b with
      | .unOp .propNot _ => true
      | _ => false
    let opIsLogic := match op with
      | .and | .or | .iff => true
      | _ => false
    let rmin :=
      if bIsBinderish && opAllowsLowRhs then 0
      else if bIsPropNot && opIsLogic then 0
      else if binOpRightAssoc op && p != 50 then p
      else p + 1
    let ls := wrap a lmin (emitExprInd a ind)
    let rs := wrap b rmin (emitExprInd b ind)
    return s!"{ls} {binOpStr op} {rs}"
  | .arrow binder dom cod =>
    let lhs := match binder, dom with
      | some b, _ => emitBinder b
      | none, some d => wrap d 26 (emitExprInd d ind)
      | none, none => "_"
    let codMin := match cod with
      | .unOp .propNot _ => 0
      | _ => 25
    let rhs := wrap cod codMin (emitExprInd cod ind)
    return s!"{lhs} → {rhs}"
  | .quant q bs body =>
    let kw := match q with
      | .forall_ => "∀"
      | .exists_ => "∃"
    return s!"{kw} {emitBinders bs}, {emitExprInd body ind}"
  | .fun_ ps body =>
    let xs := ps.map emitFunParam
    return s!"fun {" ".intercalate xs} => {emitExprInd body ind}"
  | .funCases arms =>
    let mut out := "fun"
    for a in arms do
      out := out.push '\n'
      out := out ++ emitArm a (ind + 2)
    return out
  | .let_ pat binders ty val body =>
    let bs := if binders.isEmpty then "" else s!" {emitBinders binders}"
    let ts := match ty with
      | some t => s!" : {emitExprInd t ind}"
      | none => ""
    let valS := emitExprInd val ind
    let valS := match val with
      | .do_ _ | .match_ _ _ | .funCases _ | .let_ _ _ _ _ _ => s!"({valS})"
      | _ => valS
    return s!"let {emitPat pat 0}{bs}{ts} := {valS}; {emitExprInd body ind}"
  | .if_ c t f =>
    return s!"if {emitExprInd c ind} then {emitExprInd t ind} else {emitExprInd f ind}"
  | .match_ scrs arms =>
    let ss := scrs.map fun s => emitExprInd s ind
    let mut out := s!"match {", ".intercalate ss} with"
    for a in arms do
      out := out.push '\n'
      out := out ++ emitArm a (ind + 2)
    return out
  | .matches_ e pat =>
    let ls := wrap e 46 (emitExprInd e ind)
    return s!"{ls} matches {emitPat pat 0}"
  | .do_ stmts =>
    let mut out := "do"
    for s in stmts do
      out := out.push '\n'
      out := out ++ emitDoStmt s (ind + 2)
    return out
  | .ascribe e ty =>
    return s!"({emitExprInd e ind} : {emitExprInd ty ind})"

end

partial def emitDef (out : String) (d : MDef) (isWhere : Bool) : String := Id.run do
  match d with
  | .mk doc inline name binders ty body whereDefs =>
    let baseInd := if isWhere then 2 else 0
    let pfx := spaces baseInd
    let mut out := pushDoc out baseInd doc false
    let kw :=
      if isWhere then ""
      else if inline then "@[inline] def "
      else "def "
    let bs := if binders.isEmpty then "" else s!" {emitBinders binders}"
    let ts := match ty with
      | some t => s!" : {emitExpr t}"
      | none => ""
    let bodyInd := baseInd + 2
    match body with
    | .expr e =>
      out := out ++ s!"{pfx}{kw}{name}{bs}{ts} :=\n{spaces bodyInd}{emitExprInd e bodyInd}\n"
    | .clauses arms =>
      out := out ++ s!"{pfx}{kw}{name}{bs}{ts}\n"
      for a in arms do
        out := out ++ s!"{emitArm a bodyInd}\n"
    | .struct_ fields =>
      out := out ++ s!"{pfx}{kw}{name}{bs}{ts} where\n"
      for f in fields do
        match f with
        | .val fname fbinders fval =>
          let fbs := if fbinders.isEmpty then "" else s!" {emitBinders fbinders}"
          out := out ++ s!"{pfx}  {fname}{fbs} := {emitExprInd fval (bodyInd + 2)}\n"
        | .clauses fname arms =>
          out := out ++ s!"{pfx}  {fname}\n"
          for a in arms do
            out := out ++ s!"{emitArm a (bodyInd + 2)}\n"
    if !whereDefs.isEmpty then
      out := out ++ "where\n"
      for wd in whereDefs do
        out := emitDef out wd true
    return out

partial def emitItem (out : String) (item : MItem) : String := Id.run do
  let mut out := out
  match item with
  | .modDoc d =>
    out := pushDoc out 0 (some d) true
  | .namespace_ name items =>
    out := out ++ s!"namespace {name}\n"
    for it in items do
      out := out.push '\n'
      out := emitItem out it
    out := out ++ s!"\nend {name}\n"
  | .section_ name items =>
    match name with
    | some n => out := out ++ s!"section {n}\n"
    | none => out := out ++ "section\n"
    for it in items do
      out := out.push '\n'
      out := emitItem out it
    match name with
    | some n => out := out ++ s!"\nend {n}\n"
    | none => out := out ++ "\nend\n"
  | .mutual_ items =>
    out := out ++ "mutual\n"
    for it in items do
      out := emitItem out it
    out := out ++ "end\n"
  | .open_ ns =>
    out := out ++ s!"open {" ".intercalate ns}\n"
  | .var_ bs =>
    out := out ++ s!"variable {emitBinders bs}\n"
  | .syntax_ s =>
    out := pushDoc out 0 s.doc false
    let bs := if s.binders.isEmpty then "" else s!" {emitBinders s.binders}"
    match s.body with
    | .alias t =>
      out := out ++ s!"abbrev {s.name}{bs} := {emitExpr t}\n"
    | .variant cases =>
      out := out ++ s!"inductive {s.name}{bs} where\n"
      for c in cases do
        out := pushDoc out 2 c.doc false
        let cbs := if c.binders.isEmpty then "" else s!" {emitBinders c.binders}"
        out := out ++ s!"  | {c.name}{cbs}\n"
      if !s.deriving_.isEmpty then
        out := out ++ s!"  deriving {", ".intercalate s.deriving_}\n"
      if let some (ty, d) := s.defaultInhabited then
        let tys := wrap ty 95 (emitExpr ty)
        out := out ++ s!"\ninstance : Inhabited {tys} := ⟨{emitExpr d}⟩\n"
    | .record fields =>
      out := out ++ s!"structure {s.name}{bs} where\n"
      for f in fields do
        out := pushDoc out 2 f.doc false
        let fbs := if f.binders.isEmpty then "" else s!" {emitBinders f.binders}"
        let def_ := match f.default with
          | some d => s!" := {emitExprInd d 4}"
          | none => ""
        out := out ++ s!"  {f.name}{fbs} : {emitExprInd f.ty 4}{def_}\n"
      if !s.deriving_.isEmpty then
        out := out ++ s!"  deriving {", ".intercalate s.deriving_}\n"
  | .relation_ r =>
    out := pushDoc out 0 r.doc false
    let bs := if r.binders.isEmpty then "" else s!" {emitBinders r.binders}"
    out := out ++ s!"inductive {r.name}{bs} : {emitExpr r.sig} where\n"
    for rl in r.rules do
      out := pushDoc out 2 rl.doc false
      let rbs := if rl.binders.isEmpty then "" else s!" {emitBinders rl.binders}"
      if rl.premises.isEmpty then
        out := out ++ s!"  | {rl.name}{rbs} : {emitExprInd rl.conclusion 4}\n"
      else
        let mut parts := rl.premises.map fun p => wrap p 26 (emitExprInd p 4)
        parts := parts ++ [emitExprInd rl.conclusion 4]
        out := out ++ s!"  | {rl.name}{rbs} : {" →\n      ".intercalate parts}\n"
  | .laws ls =>
    out := pushDoc out 0 ls.doc false
    let bs := if ls.binders.isEmpty then "" else s!" {emitBinders ls.binders}"
    let ext :=
      if ls.extends_.isEmpty then ""
      else s!" extends {", ".intercalate (ls.extends_.map emitExpr)}"
    if ls.laws.isEmpty then
      out := out ++ s!"structure {ls.name}{bs} : Prop{ext}\n"
    else
      out := out ++ s!"structure {ls.name}{bs} : Prop{ext} where\n"
      for lw in ls.laws do
        out := pushDoc out 2 lw.doc false
        out := out ++ s!"  {lw.name} : {emitExprInd lw.prop 4}\n"
  | .def_ d =>
    out := emitDef out d false
  return out

def emitSpecModule (m : SpecModule) : String := Id.run do
  let mut out := "module\n\n"
  for imp in m.imports do
    out := out ++ s!"public import {imp}\n"
  if !m.imports.isEmpty then
    out := out.push '\n'
  out := out ++ "@[expose] public section\n"
  for it in m.items do
    out := out.push '\n'
    out := emitItem out it
  return out

def emit (spec : Spec) : Except String (Std.TreeMap String String) := do
  let mut out : Std.TreeMap String String := {}
  for f in spec.files do
    for item in f.items do
      if let .specModule m := item then
        if out.contains m.targetModule then
          throw s!"duplicate prose target_module `{m.targetModule}`"
        out := out.insert m.targetModule (emitSpecModule m)
  return out

end Tools.SpecTec.SpecModel.EmitLean
