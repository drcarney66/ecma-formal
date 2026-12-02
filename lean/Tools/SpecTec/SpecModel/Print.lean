module

public import Tools.SpecTec.SpecModel.Ast

@[expose] public section

/-!
# Canonical SpecTec printer and formatter for `SpecModel`
-/

namespace Tools.SpecTec.SpecModel.Print

open Tools.SpecTec.SpecModel

def escStr (s : String) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    match c with
    | '\\' => out := out ++ "\\\\"
    | '"' => out := out ++ "\\\""
    | '\n' => out := out ++ "\\n"
    | '\r' => out := out ++ "\\r"
    | '\t' => out := out ++ "\\t"
    | c => out := out.push c
  out := out.push '"'
  return out

def escChar (ch : Char) : String :=
  match ch with
  | '\\' => "'\\\\'"
  | '\'' => "'\\''"
  | '\n' => "'\\n'"
  | '\r' => "'\\r'"
  | '\t' => "'\\t'"
  | c => s!"'{c}'"

def spaces (n : Nat) : String :=
  String.ofList (List.replicate n ' ')

def splitNewlines (s : String) : List String :=
  let rec go (cs : List Char) (cur : String) (acc : List String) : List String :=
    match cs with
    | [] => (cur :: acc).reverse
    | '\n' :: rest => go rest "" (cur :: acc)
    | c :: rest => go rest (cur.push c) acc
  go s.toList "" []

def pushDoc (ind : Nat) (doc : Option String) (bang : Bool) : String :=
  match doc with
  | none => ""
  | some d => Id.run do
    let pfx := spaces ind
    let mark := if bang then "---!" else "---"
    let mut out := ""
    for line in splitNewlines d do
      if line.isEmpty then
        out := out ++ pfx ++ mark ++ "\n"
      else
        out := out ++ pfx ++ mark ++ " " ++ line ++ "\n"
    return out

def printLit : MLit → String
  | .int n => toString n
  | .hex s => s
  | .str s => escStr s
  | .char c => escChar c
  | .bool true => "true"
  | .bool false => "false"
  | .unit => "()"

partial def printPatPrec (p : MPat) (prec : Nat) : String :=
  match p with
  | .wild => "_"
  | .dots => ".."
  | .var v => v
  | .lit l => printLit l
  | .tag t args =>
    if args.isEmpty then
      "." ++ t
    else
      "." ++ t ++ "(" ++ ", ".intercalate (args.map (printPatPrec · 0)) ++ ")"
  | .ctor c args =>
    if args.isEmpty then
      c
    else
      c ++ "(" ++ ", ".intercalate (args.map (printPatPrec · 0)) ++ ")"
  | .tuple ps =>
    "(" ++ ", ".intercalate (ps.map (printPatPrec · 0)) ++ ")"
  | .anonCtor ps =>
    "ctor(" ++ ", ".intercalate (ps.map (printPatPrec · 0)) ++ ")"
  | .list ps =>
    "[" ++ ", ".intercalate (ps.map (printPatPrec · 0)) ++ "]"
  | .cons h t =>
    let l0 := printPatPrec h 68
    let l := match h with | .or _ => "(" ++ l0 ++ ")" | _ => l0
    let r := printPatPrec t 67
    let res := l ++ " :: " ++ r
    if prec > 67 then "(" ++ res ++ ")" else res
  | .addNat v n =>
    let res := s!"{v} + {n}"
    if prec > 65 then "(" ++ res ++ ")" else res
  | .or ps =>
    let res := " | ".intercalate (ps.map (printPatPrec · 11))
    if prec > 10 then "(" ++ res ++ ")" else res
  | .as_ v inner =>
    let innerS := printPatPrec inner 0
    v ++ "@(" ++ innerS ++ ")"

def printPat (p : MPat) : String :=
  printPatPrec p 0

def binPrec : MBinOp → Nat
  | .pow => 80
  | .mul | .div | .mod => 70
  | .cons => 67
  | .add | .sub | .append => 65
  | .boolEq | .boolNe | .lt | .le | .gt | .ge | .eq | .ne | .mem | .notMem => 50
  | .boolAnd | .and | .times => 35
  | .boolOr | .or | .sum => 30
  | .iff => 20

def binStr : MBinOp → String
  | .pow => "^"
  | .mul => "*"
  | .div => "/"
  | .mod => "%"
  | .add => "+"
  | .sub => "-"
  | .append => "++"
  | .cons => "::"
  | .times => "times"
  | .sum => "sum"
  | .boolEq => "=="
  | .boolNe => "!="
  | .lt => "<"
  | .le => "<="
  | .gt => ">"
  | .ge => ">="
  | .eq => "="
  | .ne => "<>"
  | .mem => "mem"
  | .notMem => "notmem"
  | .boolAnd => "&&"
  | .boolOr => "||"
  | .and => "/\\"
  | .or => "\\/"
  | .iff => "<=>"

def isRightAssoc : MBinOp → Bool
  | .pow | .cons | .times | .sum | .and | .or => true
  | _ => false

def exprPrec : MExpr → Nat
  | .ident _ | .tag _ | .lit _ | .list _ | .tuple _ | .anonCtor _ | .structLit _ _ | .do_ _ | .ascribe _ _ => 100
  | .proj _ _ | .index _ _ | .indexOpt _ _ | .call _ _ => 95
  | .unOp .neg _ | .unOp .boolNot _ | .unOp .bind _ => 75
  | .unOp .propNot x =>
    match x with
    | .quant .. => 0
    | _ => 40
  | .binOp op _ _ => binPrec op
  | .matches_ _ _ => 50
  | .arrow _ _ _ => 25
  | .quant .. | .fun_ .. | .funCases _ | .let_ .. | .if_ .. | .match_ .. => 0

def wrapPrec (e : MExpr) (min : Nat) (s : String) : String :=
  if exprPrec e < min then "(" ++ s ++ ")" else s

def isLowPrecRhs : MExpr → Bool
  | .quant .. | .let_ .. | .if_ .. | .fun_ .. | .funCases _ | .match_ .. => true
  | _ => false

mutual

partial def printBinder : MBinder → String
  | .explicit names (some t) => "(" ++ " ".intercalate names ++ " : " ++ printExprInd t 0 ++ ")"
  | .explicit names none => "(" ++ " ".intercalate names ++ ")"
  | .implicit names (some t) => "{" ++ " ".intercalate names ++ " : " ++ printExprInd t 0 ++ "}"
  | .implicit names none => "{" ++ " ".intercalate names ++ "}"
  | .bare n => n
  | .mem name coll => name ++ " mem " ++ printExprInd coll 0
  | .rel name op bound =>
    let sym := match op with | .lt => "<" | .le => "<="
    name ++ " " ++ sym ++ " " ++ printExprInd bound 0

partial def printBinders (bs : List MBinder) : String :=
  " ".intercalate (bs.map printBinder)

partial def printFunParam : MFunParam → String
  | .pat pat =>
    match pat with
    | .var _ | .wild | .tuple _ | .anonCtor _ | .list _ => printPat pat
    | _ => "(" ++ printPat pat ++ ")"
  | .explicit names ty => "(" ++ " ".intercalate names ++ " : " ++ printExprInd ty 0 ++ ")"
  | .implicit names (some t) => "{" ++ " ".intercalate names ++ " : " ++ printExprInd t 0 ++ "}"
  | .implicit names none => "{" ++ " ".intercalate names ++ "}"

partial def printArm (arm : MMatchArm) (ind : Nat) : String :=
  match arm with
  | .mk alts rhs =>
    let pfx := spaces ind
    let altStrs := alts.map fun row => ", ".intercalate (row.map printPat)
    pfx ++ "| " ++ " | ".intercalate altStrs ++ " => " ++ printExprInd rhs (ind + 2)

partial def printDoStmt (st : MDoStmt) (ind : Nat) : String :=
  let pfx := spaces ind
  match st with
  | .letBind pat ty val =>
    let tys := match ty with | some t => " : " ++ printExprInd t ind | none => ""
    pfx ++ "let " ++ printPat pat ++ tys ++ " <- " ++ printExprInd val ind ++ ";"
  | .letPure pat ty val =>
    let tys := match ty with | some t => " : " ++ printExprInd t ind | none => ""
    pfx ++ "let " ++ printPat pat ++ tys ++ " := " ++ printExprInd val ind ++ ";"
  | .ret e => pfx ++ "return " ++ printExprInd e ind ++ ";"
  | .if_ cond thenBranch elseBranch => Id.run do
    let mut out := pfx ++ "if " ++ printExprInd cond ind ++ " then {\n"
    for s in thenBranch do
      out := out ++ printDoStmt s (ind + 2) ++ "\n"
    out := out ++ pfx ++ "}"
    if let some eb := elseBranch then
      out := out ++ " else {\n"
      for s in eb do
        out := out ++ printDoStmt s (ind + 2) ++ "\n"
      out := out ++ pfx ++ "}"
    out := out ++ ";"
    return out
  | .expr e => pfx ++ printExprInd e ind ++ ";"

partial def printExprInd (e : MExpr) (ind : Nat) : String :=
  match e with
  | .ident s => s
  | .tag t => "." ++ t
  | .lit l => printLit l
  | .proj base f =>
    let b := wrapPrec base 95 (printExprInd base ind)
    b ++ "." ++ f
  | .call callee args =>
    let c := wrapPrec callee 95 (printExprInd callee ind)
    let xs := args.map fun a =>
      match a with
      | .pos x => printExprInd x ind
      | .named k x => k ++ " := " ++ printExprInd x ind
    c ++ "(" ++ ", ".intercalate xs ++ ")"
  | .index base idx =>
    let b := wrapPrec base 95 (printExprInd base ind)
    b ++ "[" ++ printExprInd idx ind ++ "]"
  | .indexOpt base idx =>
    let b := wrapPrec base 95 (printExprInd base ind)
    b ++ "[" ++ printExprInd idx ind ++ "]?"
  | .list xs =>
    "[" ++ ", ".intercalate (xs.map (printExprInd · ind)) ++ "]"
  | .tuple xs =>
    "(" ++ ", ".intercalate (xs.map (printExprInd · ind)) ++ ")"
  | .anonCtor xs =>
    "ctor(" ++ ", ".intercalate (xs.map (printExprInd · ind)) ++ ")"
  | .structLit base fields =>
    let b := match base with | some x => printExprInd x ind ++ " with " | none => ""
    let fs := fields.map fun f =>
      match f with
      | .mk k (some v) => k ++ " := " ++ printExprInd v ind
      | .mk k none => k
    if b.isEmpty && fs.isEmpty then
      "{}"
    else
      "{ " ++ b ++ ", ".intercalate fs ++ " }"
  | .unOp .neg x =>
    let s := wrapPrec x 76 (printExprInd x ind)
    "-" ++ s
  | .unOp .boolNot x =>
    let s := wrapPrec x 76 (printExprInd x ind)
    "!" ++ s
  | .unOp .bind x =>
    let s := wrapPrec x 76 (printExprInd x ind)
    "<- " ++ s
  | .unOp .propNot x =>
    match x with
    | .quant .. => "not " ++ printExprInd x ind
    | _ =>
      let s := wrapPrec x 41 (printExprInd x ind)
      "not " ++ s
  | .binOp op a b =>
    let p := binPrec op
    let lmin := if isRightAssoc op then p + 1 else p
    let rmin :=
      if isLowPrecRhs b && (op == .eq || op == .ne || op == .and || op == .or || op == .iff) then
        0
      else if (match b with | .unOp .propNot _ => true | _ => false) && (op == .and || op == .or || op == .iff) then
        0
      else if isRightAssoc op then
        p
      else
        p + 1
    let ls := wrapPrec a lmin (printExprInd a ind)
    let rs := wrapPrec b rmin (printExprInd b ind)
    ls ++ " " ++ binStr op ++ " " ++ rs
  | .arrow binder dom cod =>
    let lhs :=
      match binder, dom with
      | some b, _ => printBinder b
      | none, some d => wrapPrec d 26 (printExprInd d ind)
      | none, none => "_"
    let codMin :=
      match cod with
      | .unOp .propNot _ => 0
      | _ => 25
    let rhs := wrapPrec cod codMin (printExprInd cod ind)
    lhs ++ " -> " ++ rhs
  | .quant q bs body =>
    let kw := match q with | .forall_ => "forall" | .exists_ => "exists"
    kw ++ " " ++ printBinders bs ++ ", " ++ printExprInd body ind
  | .fun_ ps body =>
    "fun " ++ " ".intercalate (ps.map printFunParam) ++ " => " ++ printExprInd body ind
  | .funCases arms => Id.run do
    let mut out := "fun\n"
    for a in arms do
      out := out ++ printArm a (ind + 2) ++ "\n"
    out := out ++ spaces ind ++ "end"
    return out
  | .let_ pat binders ty val body =>
    let bs := if binders.isEmpty then "" else " " ++ printBinders binders
    let ts := match ty with | some t => " : " ++ printExprInd t ind | none => ""
    "let " ++ printPat pat ++ bs ++ ts ++ " := " ++ printExprInd val ind ++ " in " ++ printExprInd body ind
  | .if_ c t f =>
    "if " ++ printExprInd c ind ++ " then " ++ printExprInd t ind ++ " else " ++ printExprInd f ind
  | .match_ scrs arms => Id.run do
    let ss := scrs.map (printExprInd · ind)
    let mut out := "match " ++ ", ".intercalate ss ++ " with\n"
    for a in arms do
      out := out ++ printArm a (ind + 2) ++ "\n"
    out := out ++ spaces ind ++ "end"
    return out
  | .matches_ e pat =>
    let ls := wrapPrec e 51 (printExprInd e ind)
    ls ++ " matches " ++ printPat pat
  | .do_ stmts => Id.run do
    let mut out := "do {\n"
    for s in stmts do
      out := out ++ printDoStmt s (ind + 2) ++ "\n"
    out := out ++ spaces ind ++ "}"
    return out
  | .ascribe e ty =>
    "(" ++ printExprInd e ind ++ " : " ++ printExprInd ty ind ++ ")"

end

def printExpr (e : MExpr) : String :=
  printExprInd e 0

partial def printDef (d : MDef) (ind : Nat) (isWhere : Bool) : String :=
  match d with
  | .mk doc inline name binders ty body whereDefs => Id.run do
    let pfx := spaces ind
    let mut out := pushDoc ind doc false
    let kw :=
      if isWhere then ""
      else if inline then "inline def "
      else "def "
    let bs := if binders.isEmpty then "" else " " ++ printBinders binders
    let ts := match ty with | some t => " : " ++ printExprInd t ind | none => ""
    match body with
    | .expr e =>
      out := out ++ pfx ++ kw ++ name ++ bs ++ ts ++ " := " ++ printExprInd e ind ++ "\n"
    | .clauses arms =>
      out := out ++ pfx ++ kw ++ name ++ bs ++ ts ++ "\n"
      for a in arms do
        out := out ++ printArm a (ind + 2) ++ "\n"
      out := out ++ pfx ++ "end\n"
    | .struct_ fields =>
      out := out ++ pfx ++ kw ++ name ++ bs ++ ts ++ " {\n"
      for f in fields do
        match f with
        | .val fname fbinders val =>
          let fbs := if fbinders.isEmpty then "" else " " ++ printBinders fbinders
          out := out ++ pfx ++ "  " ++ fname ++ fbs ++ " := " ++ printExprInd val (ind + 2) ++ ";\n"
        | .clauses fname arms =>
          out := out ++ pfx ++ "  " ++ fname ++ "\n"
          for a in arms do
            out := out ++ printArm a (ind + 4) ++ "\n"
          out := out ++ pfx ++ "  end;\n"
      out := out ++ pfx ++ "}\n"
    if !whereDefs.isEmpty then
      out := out ++ pfx ++ "where {\n"
      for wd in whereDefs do
        out := out ++ printDef wd (ind + 2) true
      out := out ++ pfx ++ "}\n"
    return out

partial def printItem (item : MItem) (ind : Nat) : String := Id.run do
  let pfx := spaces ind
  match item with
  | .modDoc d =>
    return pushDoc ind (some d) true
  | .namespace_ name items =>
    let mut out := pfx ++ "namespace " ++ name ++ " {\n"
    let mut first := true
    for it in items do
      if !first then out := out ++ "\n"
      first := false
      out := out ++ printItem it (ind + 2)
    out := out ++ pfx ++ "}\n"
    return out
  | .section_ name items =>
    let mut out :=
      match name with
      | some n => pfx ++ "section " ++ n ++ " {\n"
      | none => pfx ++ "section {\n"
    let mut first := true
    for it in items do
      if !first then out := out ++ "\n"
      first := false
      out := out ++ printItem it (ind + 2)
    out := out ++ pfx ++ "}\n"
    return out
  | .mutual_ items =>
    let mut out := pfx ++ "mutual {\n"
    let mut first := true
    for it in items do
      if !first then out := out ++ "\n"
      first := false
      out := out ++ printItem it (ind + 2)
    out := out ++ pfx ++ "}\n"
    return out
  | .open_ ns =>
    return pfx ++ "open " ++ " ".intercalate ns ++ "\n"
  | .var_ bs =>
    return pfx ++ "var " ++ printBinders bs ++ "\n"
  | .syntax_ s =>
    let mut out := pushDoc ind s.doc false
    let bs := if s.binders.isEmpty then "" else " " ++ printBinders s.binders
    match s.body with
    | .alias t =>
      out := out ++ pfx ++ "syntax " ++ s.name ++ bs ++ " = " ++ printExprInd t ind ++ "\n"
    | .variant cases =>
      out := out ++ pfx ++ "syntax " ++ s.name ++ bs ++ " {\n"
      for c in cases do
        out := out ++ pushDoc (ind + 2) c.doc false
        let cbs := if c.binders.isEmpty then "" else " " ++ printBinders c.binders
        out := out ++ pfx ++ "  | " ++ c.name ++ cbs ++ "\n"
      out := out ++ pfx ++ "}\n"
    | .record fields =>
      out := out ++ pfx ++ "syntax " ++ s.name ++ bs ++ " record {\n"
      for f in fields do
        out := out ++ pushDoc (ind + 2) f.doc false
        let fbs := if f.binders.isEmpty then "" else " " ++ printBinders f.binders
        let defStr := match f.default with | some d => " := " ++ printExprInd d (ind + 2) | none => ""
        out := out ++ pfx ++ "  " ++ f.name ++ fbs ++ " : " ++ printExprInd f.ty (ind + 2) ++ defStr ++ ";\n"
      out := out ++ pfx ++ "}\n"
    if !s.deriving_.isEmpty then
      out := out ++ pfx ++ "deriving [" ++ ", ".intercalate s.deriving_ ++ "]\n"
    if let some (ty, d) := s.defaultInhabited then
      out := out ++ pfx ++ "inhabited " ++ printExprInd ty ind ++ " := " ++ printExprInd d ind ++ "\n"
    return out
  | .relation_ r =>
    let mut out := pushDoc ind r.doc false
    let bs := if r.binders.isEmpty then "" else " " ++ printBinders r.binders
    out := out ++ pfx ++ "relation " ++ r.name ++ bs ++ " : " ++ printExprInd r.sig ind ++ " {\n"
    for rl in r.rules do
      out := out ++ pushDoc (ind + 2) rl.doc false
      let rbs := if rl.binders.isEmpty then "" else " " ++ printBinders rl.binders
      if rl.premises.isEmpty then
        out := out ++ pfx ++ "  rule " ++ rl.name ++ rbs ++ " : " ++ printExprInd rl.conclusion (ind + 4) ++ ";\n"
      else
        let ps := rl.premises.map (printExprInd · (ind + 4))
        out := out ++ pfx ++ "  rule " ++ rl.name ++ rbs ++ " : " ++ printExprInd rl.conclusion (ind + 4) ++ " :- " ++ ", ".intercalate ps ++ ";\n"
    out := out ++ pfx ++ "}\n"
    return out
  | .laws ls =>
    let mut out := pushDoc ind ls.doc false
    let bs := if ls.binders.isEmpty then "" else " " ++ printBinders ls.binders
    let ext :=
      if ls.extends_.isEmpty then ""
      else " extends [" ++ ", ".intercalate (ls.extends_.map (printExprInd · ind)) ++ "]"
    if ls.laws.isEmpty then
      out := out ++ pfx ++ "laws " ++ ls.name ++ bs ++ ext ++ " {}\n"
    else
      out := out ++ pfx ++ "laws " ++ ls.name ++ bs ++ ext ++ " {\n"
      for lw in ls.laws do
        out := out ++ pushDoc (ind + 2) lw.doc false
        out := out ++ pfx ++ "  law " ++ lw.name ++ " : " ++ printExprInd lw.prop (ind + 4) ++ ";\n"
      out := out ++ pfx ++ "}\n"
    return out
  | .def_ d =>
    return printDef d ind false

def printSpecModule (headerComment : Option String) (m : SpecModule) : String := Id.run do
  let mut out := ""
  if let some c := headerComment then
    out := out ++ c ++ "\n\n"
  out := out ++ "spec_module " ++ m.targetModule ++ "\n"
  for imp in m.imports do
    out := out ++ "import " ++ imp ++ "\n"
  for it in m.items do
    out := out ++ "\n" ++ printItem it 0
  return out

end Tools.SpecTec.SpecModel.Print
