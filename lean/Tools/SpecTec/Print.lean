module

public import Tools.SpecTec.Ast
public import Tools.SpecTec.Lexer
public import Tools.SpecTec.SpecModel.Print

@[expose] public section

/-!
# Canonical byte-for-byte SpecTec printer and formatter
-/

namespace Tools.SpecTec.Print

open Tools.SpecTec
open Tools.SpecTec.Lexer

def escStr (s : String) : String := Id.run do
  let mut out := "\""
  for ch in s.toList do
    if ch == '\\' then
      out := out ++ "\\\\"
    else if ch == '"' then
      out := out ++ "\\\""
    else if ch == '\n' then
      out := out ++ "\\n"
    else if ch == '\r' then
      out := out ++ "\\r"
    else if ch == '\t' then
      out := out ++ "\\t"
    else if ch.toNat < 32 || ch.toNat == 127 then
      let hex := String.ofList ((Nat.toDigits 16 ch.toNat).map Char.toLower)
      out := out ++ "\\u{" ++ hex ++ "}"
    else
      out := out.push ch
  out := out.push '"'
  return out

def tokIdent (s : String) : String :=
  match s.toList with
  | c :: cs =>
    if isIdentStart c && cs.all isIdentCont && !isKeyword s then
      s
    else
      "#" ++ escStr s
  | [] => "#" ++ escStr s

def tokPrim (s : String) : String :=
  match s.toList with
  | c :: cs =>
    if isPrimStart c && cs.all isPrimCont && !isKeyword s then
      "$" ++ s
    else
      "$" ++ escStr s
  | [] => "$" ++ escStr s

def tokClause (s : String) : String :=
  if !s.isEmpty && s.toList.all isClauseChar then
    "@" ++ s
  else
    "@" ++ escStr s

def tokAlgRef (a : AlgRef) : String :=
  if a.idx == 0 then
    tokClause a.clause
  else
    s!"{tokClause a.clause}#{a.idx}"

def tokField (s : String) : String :=
  "[[" ++ s ++ "]]"

def tokEnum (s : String) : String :=
  "~" ++ s ++ "~"

def tokProd (s : String) : String :=
  "p" ++ escStr s

def tokTable (s : String) : String :=
  "t" ++ escStr s

def boolStr (b : Bool) : String :=
  if b then "true" else "false"

def printSign : Sign → String
  | .none => ""
  | .plus => "+"
  | .minus => "-"

def printNumeral : Numeral → String
  | .dec v => toString v
  | .hex v d => s!"hex({v}, {escStr d})"
  | .frac w f p => s!"frac({w}, {f}, {p})"

def printMag : Mag → String
  | .num n => printNumeral n
  | .inf => "∞"

def printSub : Sub → String
  | .none => "n"
  | .f => "f"
  | .z => "z"

def printVal : ValLit → String
  | .undefined => "undefined"
  | .null => "null"
  | .bool true => "true"
  | .bool false => "false"
  | .this => "this"
  | .str s => escStr s
  | .nan .none => "nan"
  | .nan .f => "nan_f"
  | .nan .z => "nan_z"
  | .num sg m sb => s!"num_{printSub sb}({printSign sg}{printMag m})"
  | .err f => "err " ++ tokField f
  | .bigN n => "bign(" ++ printNumeral n ++ ")"

def exprPrec : Expr → Nat
  | .bin .add _ _ | .bin .sub _ _ | .bin .plus _ _ => 1
  | .bin .mul _ _ | .bin .div _ _ | .bin .modulo _ _ | .bin .times _ _ => 2
  | .bin .pow _ _ => 3
  | .un _ _ | .q _ | .bang _ => 4
  | _ => 5

def binSym : BinOp → String
  | .add => "+"
  | .sub => "-"
  | .plus => "plus"
  | .mul => "*"
  | .div => "/"
  | .modulo => "modulo"
  | .times => "times"
  | .pow => "^"

def relSym : RelOp → String
  | .lt => "<"
  | .le => "<="
  | .gt => ">"
  | .ge => ">="
  | .eq => "=="
  | .ne => "!="

def printParamArgs (args : List ParamArg) : String :=
  if args.isEmpty then
    ""
  else
    let items := args.map fun a => (if a.plus then "+" else "~") ++ tokIdent a.param
    "[" ++ ", ".intercalate items ++ "]"

mutual

partial def printChild (minPrec : Nat) (e : Expr) : String :=
  if exprPrec e < minPrec then
    "{" ++ printExpr e ++ "}"
  else
    printExpr e

partial def printExpr (e : Expr) : String :=
  match e with
  | .var x => tokIdent x
  | .bnd x => "?" ++ tokIdent x
  | .val v => printVal v
  | .math .none (.num (.dec n)) => toString n
  | .math sg m => "math(" ++ printSign sg ++ printMag m ++ ")"
  | .enum_ en => tokEnum en
  | .param p => "param " ++ tokIdent p
  | .intrinsic f => "intrinsic " ++ tokField f
  | .fieldName f => tokField f
  | .nt n args => "|" ++ tokIdent n ++ printParamArgs args ++ "|"
  | .prod ps => "prods [" ++ ", ".intercalate (ps.map tokProd) ++ "]"
  | .codeUnit n d nm =>
    let ns := match nm with | none => "none" | some s => escStr s
    s!"cu({n}, {escStr d}, {ns})"
  | .codePoint n d nm =>
    let ns := match nm with | none => "none" | some s => escStr s
    s!"cp({n}, {escStr d}, {ns})"
  | .code s => "code " ++ escStr s
  | .term s => "term " ++ escStr s
  | .call (.alg a) args =>
    tokAlgRef a ++ "(" ++ ", ".intercalate (args.map printExpr) ++ ")"
  | .call (.prim p) args =>
    tokPrim p ++ "(" ++ ", ".intercalate (args.map printExpr) ++ ")"
  | .callAt a args =>
    "call_at " ++ tokAlgRef a ++ "(" ++ ", ".intercalate (args.map printExpr) ++ ")"
  | .sdo s sub args =>
    let ar := if args.isEmpty then "" else "; " ++ ", ".intercalate (args.map printExpr)
    "sdo " ++ tokIdent s ++ "(" ++ printExpr sub ++ ar ++ ")"
  | .component c sub =>
    "component " ++ tokField c ++ " of " ++ printChild 4 sub
  | .field obj f =>
    printChild 5 obj ++ tokField f
  | .iMethod obj m args =>
    printChild 5 obj ++ tokField m ++ "(" ++ ", ".intercalate (args.map printExpr) ++ ")"
  | .cMethod obj m args =>
    printChild 5 obj ++ "." ++ tokIdent m ++ "(" ++ ", ".intercalate (args.map printExpr) ++ ")"
  | .apply f args =>
    printChild 5 f ++ "(" ++ ", ".intercalate (args.map printExpr) ++ ")"
  | .index obj i =>
    printChild 5 obj ++ "[" ++ printExpr i ++ "]"
  | .q x => "? " ++ printChild 4 x
  | .bang x => "! " ++ printChild 4 x
  | .un .neg x => "neg " ++ printChild 4 x
  | .un .not x => "not " ++ printChild 4 x
  | .bin op a b =>
    let p := exprPrec e
    let lp := if op == .pow then p + 1 else p
    let rp := if op == .pow then p else p + 1
    printChild lp a ++ " " ++ binSym op ++ " " ++ printChild rp b
  | .paren x => "(" ++ printExpr x ++ ")"
  | .list es => "[" ++ ", ".intercalate (es.map printExpr) ++ "]"
  | .record sort fs =>
    let ks := match sort with | none => "" | some s => " " ++ tokIdent s
    let fstr := fs.map fun rf =>
      match rf with
      | .mk f v => tokField f ++ ": " ++ printExpr v
    if fstr.isEmpty then
      "record" ++ ks ++ " {}"
    else
      "record" ++ ks ++ " { " ++ ", ".intercalate fstr ++ " }"
  | .resumedWith x => "resumed_with(" ++ printExpr x ++ ")"
  | .thisNode => "this_node"
  | .child k n => s!"child {k} |{tokIdent n}|"
  | .childOf x n => "child_of(" ++ printExpr x ++ ", |" ++ tokIdent n ++ "|)"
  | .thisValue => "this_value"
  | .newTarget => "new_target"
  | .xref c => "clause " ++ tokClause c
  | .closure site => s!"closure {site}"
  | .table t => "table " ++ tokTable t
  | .definition c => "ref " ++ tokClause c
  | .tableStep t k => "table_step(" ++ tokTable t ++ ", " ++ printExpr k ++ ")"
  | .data (.sort s) => "data sort " ++ tokIdent s
  | .data (.choice i) => s!"data choice {i}"
  | .data .absent => "data absent"
  | .ofCond c => "bool(" ++ printCond c ++ ")"

partial def printPred : Pred → String
  | .isVal neg neither vals =>
    let n := if neg then " not" else ""
    let nei := if neither then " neither" else ""
    "is" ++ n ++ nei ++ " val {" ++ "; ".intercalate (vals.map printExpr) ++ "}"
  | .isTy neg neither tys =>
    let n := if neg then " not" else ""
    let nei := if neither then " neither" else ""
    "is" ++ n ++ nei ++ " ty {" ++ "; ".intercalate (tys.map printTy) ++ "}"
  | .call (.alg a) args neg =>
    (if neg then "fails " else "sat ") ++ tokAlgRef a ++ "(" ++ ", ".intercalate (args.map printExpr) ++ ")"
  | .call (.prim pr) args neg =>
    (if neg then "fails " else "sat ") ++ tokPrim pr ++ "(" ++ ", ".intercalate (args.map printExpr) ++ ")"

partial def printCond : Cond → String
  | .preds e p rest => Id.run do
    let mut out := printExpr e ++ " " ++ printPred p
    for cp in rest do
      match cp with
      | .mk j pr =>
        let js := match j with | .and => "and" | .or => "or"
        out := out ++ " " ++ js ++ " " ++ printPred pr
    return out
  | .rel op a b => printExpr a ++ " " ++ relSym op ++ " " ++ printExpr b
  | .and cs =>
    if cs.isEmpty then
      "all []"
    else
      let xs := cs.map fun c =>
        match c with
        | .and _ | .or _ => "{" ++ printCond c ++ "}"
        | _ => printCond c
      " and ".intercalate xs
  | .or cs =>
    if cs.isEmpty then
      "any []"
    else
      let xs := cs.map fun c =>
        match c with
        | .or _ => "{" ++ printCond c ++ "}"
        | _ => printCond c
      " or ".intercalate xs
  | .paren c => "(" ++ printCond c ++ ")"
  | .alg a => "alg " ++ tokAlgRef a
  | .expr e => "expr " ++ printExpr e
  | .pass k => "pass " ++ escStr k

partial def printTy (t : TyExpr) : String :=
  match t with
  | .union ts =>
    let xs := ts.map fun x =>
      match x with
      | .union _ => "{" ++ printTy x ++ "}"
      | _ => printTy x
    " | ".intercalate xs
  | _ => printTy2 t

partial def printTy2 (t : TyExpr) : String :=
  match t with
  | .sort mods sort =>
    if mods.isEmpty then
      tokIdent sort
    else
      "sort [" ++ ", ".intercalate (mods.map tokIdent) ++ "] " ++ tokIdent sort
  | .listOf inner => "list<" ++ printTy inner ++ ">"
  | .seqOf inner => "seq<" ++ printTy inner ++ ">"
  | .butNot a b => "butnot(" ++ printTy a ++ ", " ++ printTy b ++ ")"
  | .doc s => "doc " ++ escStr s
  | .completion none => "completion<none>"
  | .completion (some inner) => "completion<" ++ printTy inner ++ ">"
  | .interval base lo hi =>
    let bs := match base with | .union _ => "{" ++ printTy base ++ "}" | _ => printTy2 base
    "interval " ++ bs ++ " [" ++ printExpr lo ++ ", " ++ printExpr hi ++ "]"
  | .value e => "val(" ++ printExpr e ++ ")"
  | .var x => "var " ++ tokIdent x
  | .nt n => "|" ++ tokIdent n ++ "|"
  | .record fs =>
    let xs := fs.map fun rf =>
      match rf with
      | .mk f v => tokField f ++ ": " ++ printTy v
    if xs.isEmpty then "record {}" else "record { " ++ ", ".intercalate xs ++ " }"
  | .that base p rest => Id.run do
    let bs :=
      match base with
      | .union _ | .that .. => "{" ++ printTy base ++ "}"
      | _ => printTy2 base
    let mut out := bs ++ " that " ++ printPred p
    for cp in rest do
      match cp with
      | .mk j pr =>
        let js := match j with | .and => "and" | .or => "or"
        out := out ++ " " ++ js ++ " " ++ printPred pr
    return out
  | .pred p => "pred(" ++ printPred p ++ ")"
  | .union _ => printTy t

end

def indent (n : Nat) : String :=
  String.ofList (List.replicate n ' ')

mutual

partial def printBody (ind : Nat) (b : Body) : String :=
  match b with
  | .inline s => "-> " ++ printStmt ind s
  | .block ns => Id.run do
    let mut out := "{\n"
    for s in ns do
      out := out ++ indent (ind + 2) ++ printStmt (ind + 2) s ++ "\n"
    out := out ++ indent ind ++ "}"
    return out

partial def printArm (ind : Nat) (a : Arm) : String :=
  match a with
  | .mk (some c) body => indent ind ++ "else_if " ++ printCond c ++ " " ++ printBody ind body
  | .mk none body => indent ind ++ "else " ++ printBody ind body

partial def printStmt (ind : Nat) (s : Stmt) : String :=
  match s with
  | .let_ x e => "let " ++ tokIdent x ++ " = " ++ printExpr e
  | .set (.var x) e => "set var " ++ tokIdent x ++ " = " ++ printExpr e
  | .set (.field o f) e => "set field " ++ printChild 5 o ++ tokField f ++ " = " ++ printExpr e
  | .set (.expr lhs) e => "set expr " ++ printChild 5 lhs ++ " = " ++ printExpr e
  | .ret none => "return"
  | .ret (some e) => "return " ++ printExpr e
  | .perform e => "perform " ++ printExpr e
  | .if_ c bd arms els => Id.run do
    let mut out := "if " ++ printCond c ++ " " ++ printBody ind bd
    for a in arms do
      out := out ++ "\n" ++ printArm ind a
    if let some a := els then
      out := out ++ "\n" ++ printArm ind a
    return out
  | .ifElse c s1 s2 =>
    "if_else " ++ printCond c ++ " { " ++ printStmt ind s1 ++ " } else { " ++ printStmt ind s2 ++ " }"
  | .assert c => "assert " ++ printCond c
  | .assertAlways c => "assert! " ++ printCond c
  | .assertIf c d => "assert_if " ++ printCond c ++ " then " ++ printCond d
  | .unreachable v => s!"unreachable {v}"
  | .throwVal e => "throw " ++ printExpr e
  | .note t => "note " ++ escStr t
  | .repeat_ ns => Id.run do
    let mut out := "repeat {\n"
    for x in ns do
      out := out ++ indent (ind + 2) ++ printStmt (ind + 2) x ++ "\n"
    out := out ++ indent ind ++ "}"
    return out
  | .repeatWhile c ns => Id.run do
    let mut out := "repeat_while " ++ printCond c ++ " {\n"
    for x in ns do
      out := out ++ indent (ind + 2) ++ printStmt (ind + 2) x ++ "\n"
    out := out ++ indent ind ++ "}"
    return out
  | .repeatUntil c ns => Id.run do
    let mut out := "repeat_until " ++ printCond c ++ " {\n"
    for x in ns do
      out := out ++ indent (ind + 2) ++ printStmt (ind + 2) x ++ "\n"
    out := out ++ indent ind ++ "}"
    return out
  | .forEach x ty list rev body =>
    let ts := match ty with | none => "" | some t => " : " ++ printTy t
    let rs := if rev then " rev" else ""
    "for_each " ++ tokIdent x ++ ts ++ rs ++ " in " ++ printExpr list ++ " " ++ printBody ind body
  | .forEachRec fields x list body =>
    let fs := fields.map tokField
    "for_each_rec [" ++ ", ".intercalate fs ++ "] " ++ tokIdent x ++ " in " ++ printExpr list ++ " " ++ printBody ind body
  | .forRange x lo loIncl hi hiIncl desc body =>
    let lk := if loIncl then "incl" else "excl"
    let hk := if hiIncl then "incl" else "excl"
    let dk := if desc then " desc" else ""
    "for_range " ++ tokIdent x ++ " " ++ lk ++ " " ++ printExpr lo ++ " .. " ++ hk ++ " " ++ printExpr hi ++ dk ++ " " ++ printBody ind body
  | .forKeys x obj cond order body =>
    s!"for_keys {tokIdent x} of {printExpr obj} where {printCond cond} order {order} {printBody ind body}"
  | .forIndex x list body =>
    "for_index " ++ tokIdent x ++ " of " ++ printExpr list ++ " " ++ printBody ind body
  | .forChildren x body =>
    "for_children " ++ tokIdent x ++ " " ++ printBody ind body
  | .forChildrenOf x expr body =>
    "for_children_of " ++ tokIdent x ++ " in " ++ printExpr expr ++ " " ++ printBody ind body
  | .repeatN e ns => Id.run do
    let mut out := "repeat_n " ++ printExpr e ++ " {\n"
    for x in ns do
      out := out ++ indent (ind + 2) ++ printStmt (ind + 2) x ++ "\n"
    out := out ++ indent ind ++ "}"
    return out
  | .suspend e v => s!"suspend {printExpr e} kind {v}"
  | .push e v => s!"push {printExpr e} kind {v}"
  | .remove e v => s!"remove {printExpr e} kind {v}"
  | .removeRestore e r => "remove_restore " ++ printExpr e ++ " with " ++ printExpr r
  | .resumeTop => "resume_top"
  | .resumeLet ctx val x =>
    "resume_let " ++ printExpr ctx ++ " with " ++ printExpr val ++ " -> " ++ tokIdent x
  | .resume e v => "resume " ++ printExpr e ++ " with " ++ printExpr v
  | .setCodeState e f => "set_code_state " ++ printExpr e ++ " to " ++ printExpr f
  | .block ns => Id.run do
    let mut out := "block {\n"
    for x in ns do
      out := out ++ indent (ind + 2) ++ printStmt (ind + 2) x ++ "\n"
    out := out ++ indent ind ++ "}"
    return out

end

def algKindStr : AlgKind → String
  | .ao => "ao"
  | .sdo => "sdo"
  | .builtin => "builtin"
  | .internalMethod => "internal_method"
  | .concreteMethod => "concrete_method"
  | .numericMethod => "numeric_method"
  | .hostDefined => "host_defined"
  | .implDefined => "impl_defined"
  | .untyped => "untyped"

def cloKindStr : CloKind → String
  | .abstract => "abstract"
  | .job => "job"
  | .matcher => "matcher"
  | .matcherContinuation => "matcher_continuation"
  | .readModifyWrite => "read_modify_write"

def printHeader (h : Header) : String :=
  let r := match h.recv with | none => "" | some (x, t) => " recv " ++ tokIdent x ++ " : " ++ printTy t
  let ps := h.params.map fun p =>
    let t := match p.ty with | none => "" | some ty => " : " ++ printTy ty
    let o := if p.optional then " opt" else ""
    let rs := if p.rest then " rest" else ""
    tokIdent p.x ++ t ++ o ++ rs
  let ret := match h.ret with | none => "" | some t => " -> " ++ printTy t
  "kind " ++ algKindStr h.kind ++ r ++ " params [" ++ ", ".intercalate ps ++ "]" ++ ret

def printSdoHeader (h : SdoHeader) : String :=
  let r := match h.recv with | none => "" | some (s, t) => s!" recv slot {s} : {printTy t}"
  let ps := h.params.map fun p =>
    let t := match p.ty with | none => "" | some ty => " : " ++ printTy ty
    let o := if p.optional then " opt" else ""
    let rs := if p.rest then " rest" else ""
    s!"slot {p.slot}{t}{o}{rs}"
  let ret := match h.ret with | none => "" | some t => " -> " ++ printTy t
  "kind " ++ algKindStr h.kind ++ r ++ " params [" ++ ", ".intercalate ps ++ "]" ++ ret

def printClosure (ind : Nat) (c : CloLit) : String := Id.run do
  let pStr :=
    match c.params with
    | none => "none"
    | some ps => "[" ++ ", ".intercalate (ps.map tokIdent) ++ "]"
  let cStr := ", ".intercalate (c.captures.map tokIdent)
  let fStr :=
    match c.frame with
    | none => ""
    | some (a, b, d) => " frame (" ++ tokIdent a ++ ", " ++ tokIdent b ++ ", " ++ tokIdent d ++ ")"
  let atom := if c.atomic then " atomic" else ""
  let mut out := indent ind ++ "closure " ++ cloKindStr c.kind ++ atom ++ " params " ++ pStr ++ " captures [" ++ cStr ++ "]" ++ fStr ++ " {\n"
  for s in c.body do
    out := out ++ indent (ind + 2) ++ printStmt (ind + 2) s ++ "\n"
  out := out ++ indent ind ++ "}\n"
  return out

def printAlgDef (a : AlgDef) : String := Id.run do
  let vs := a.vars.map tokIdent
  let mut out := "def " ++ tokAlgRef a.id ++ " " ++ escStr a.name ++ " (" ++ printHeader a.header ++ ") vars [" ++ ", ".intercalate vs ++ "] {\n"
  for s in a.body do
    out := out ++ "  " ++ printStmt 2 s ++ "\n"
  for c in a.closures do
    out := out ++ printClosure 2 c
  out := out ++ "}\n\n"
  return out

def printSdoRow (r : SdoRowDef) : String := Id.run do
  let fstr := match r.form with | .alg => "alg" | .equation => "equation"
  let ann := if r.annex then " annex" else ""
  let ps := r.prods.map tokProd
  let ks := r.keys.map escStr
  let vs := r.vars.map tokIdent
  let mut out := "sdo_row " ++ tokAlgRef r.id ++ " " ++ tokIdent r.sdo ++ " form " ++ fstr ++ ann ++ " {\n" ++
    "  prods [" ++ ", ".intercalate ps ++ "]\n" ++
    "  keys [" ++ ", ".intercalate ks ++ "]\n" ++
    "  vars [" ++ ", ".intercalate vs ++ "]\n" ++
    "  steps {\n"
  for s in r.steps do
    out := out ++ "    " ++ printStmt 4 s ++ "\n"
  out := out ++ "  }\n"
  for c in r.closures do
    out := out ++ printClosure 2 c
  out := out ++ "}\n\n"
  return out

def printTerminal : Terminal → String
  | .text text false => escStr text
  | .text text true => "alt " ++ escStr text
  | .cp c => "cp " ++ c

def printGSym : GrammarSym → String
  | .t t => printTerminal t
  | .nt n args =>
    if args.isEmpty then
      "|" ++ tokIdent n ++ "|"
    else
      let xs := args.map fun a =>
        let sg := match a.sign with | .plus => "+" | .tilde => "~" | .quest => "?"
        sg ++ tokIdent a.param
      "|" ++ tokIdent n ++ "[" ++ ", ".intercalate xs ++ "]|"

def printLookItem : LookItem → String
  | .t t => printTerminal t
  | .noLT => "noLT"

def printGItem : GrammarItem → String
  | .sym s opt => printGSym s ++ (if opt then "?" else "")
  | .lookahead (.eq xs) => "[lookahead == " ++ " ".intercalate (xs.map printLookItem) ++ "]"
  | .lookahead (.ne xs) => "[lookahead != " ++ " ".intercalate (xs.map printLookItem) ++ "]"
  | .lookahead (.mem ss) =>
    let s := ss.map fun xs => " ".intercalate (xs.map printLookItem)
    "[lookahead in { " ++ ", ".intercalate s ++ " }]"
  | .lookahead (.notMem ss) =>
    let s := ss.map fun xs => " ".intercalate (xs.map printLookItem)
    "[lookahead not_in { " ++ ", ".intercalate s ++ " }]"
  | .lookahead (.notMemNt nt) => "[lookahead not_in |" ++ tokIdent nt ++ "|]"
  | .noLT => "[noLT]"
  | .empty => "[empty]"
  | .butNot s (.sym ex) => printGSym s ++ " butnot " ++ printGSym ex
  | .butNot s (.oneOf syms orSep) =>
    let sp := if orSep then "or" else "plain"
    printGSym s ++ " butnot one_of " ++ sp ++ " [" ++ ", ".intercalate (syms.map printGSym) ++ "]"
  | .onlyIf p => "[onlyIf " ++ p ++ "]"
  | .phrase p => "> " ++ p

def printRule (r : Rule) : String := Id.run do
  let ps := r.params.map tokIdent
  let col := match r.colons with | .one => ":" | .two => "::" | .three => ":::"
  let mut out := "rule " ++ r.grammar.asStr ++ " |" ++ tokIdent r.lhs ++ "| [" ++ ", ".intercalate ps ++ "] " ++ col ++ " "
  match r.body with
  | .alts alts =>
    out := out ++ "{\n"
    for a in alts do
      let g := if a.guard.isEmpty then "" else printParamArgs a.guard ++ " "
      let rhs := " ".intercalate (a.rhs.map printGItem)
      let lbl := match a.label with | none => "" | some l => " #label " ++ escStr l
      out := out ++ "  | " ++ g ++ rhs ++ lbl ++ "\n"
    out := out ++ "}\n\n"
  | .oneOf rows =>
    out := out ++ "one_of {\n"
    for row in rows do
      out := out ++ "  row [" ++ ", ".intercalate (row.map printTerminal) ++ "]\n"
    out := out ++ "}\n\n"
  return out

partial def printEarlySent (ind : Nat) (s : EarlySent) : String :=
  match s with
  | .syntaxError early cond unless_ =>
    let hd := if early then "early_syntax_error" else "syntax_error"
    let u :=
      match unless_ with
      | none => ""
      | some (uf, d) =>
        let ufs := match uf with | .plain => "plain" | .comma => "comma" | .optional => "opt"
        " unless " ++ ufs ++ " " ++ printCond d
    indent ind ++ hd ++ " " ++ printCond cond ++ u ++ "\n"
  | .syntaxErrorIns a b =>
    indent ind ++ "syntax_error_ins " ++ printCond a ++ " & " ++ printCond b ++ "\n"
  | .mustCover e t =>
    indent ind ++ "must_cover " ++ printExpr e ++ " : " ++ printTy t ++ "\n"
  | .rulesApplied ps raw =>
    indent ind ++ "rules_applied [" ++ ", ".intercalate (ps.map tokProd) ++ "] " ++ escStr raw ++ "\n"
  | .ifInline c inner =>
    let sInner := printEarlySent 0 inner
    let sStripped := if sInner.endsWith "\n" then (sInner.dropEnd 1).toString else sInner
    indent ind ++ "if_inline " ++ printCond c ++ " -> " ++ sStripped ++ "\n"
  | .info st =>
    indent ind ++ "info { " ++ printStmt ind st ++ " }\n"
  | .notApplied c st =>
    indent ind ++ "not_applied " ++ printCond c ++ " { " ++ printStmt ind st ++ " }\n"
  | .forEachIn x ty list cond stmt =>
    indent ind ++ "for_each_in " ++ tokIdent x ++ " : " ++ printTy ty ++ " in " ++ printExpr list ++ " where " ++ printCond cond ++ " { " ++ printStmt ind stmt ++ " }\n"
  | .stmt st =>
    indent ind ++ "stmt { " ++ printStmt ind st ++ " }\n"

def printEarlyRow (r : EarlyRow) : String := Id.run do
  let ps := r.prods.map tokProd
  let ks := r.keys.map escStr
  let vs := r.vars.map tokIdent
  let m := if r.modifies then " modifies" else ""
  let mut out := "early " ++ tokAlgRef r.id ++ " " ++ tokIdent r.sdo ++ m ++ " {\n" ++
    "  prods [" ++ ", ".intercalate ps ++ "]\n" ++
    "  keys [" ++ ", ".intercalate ks ++ "]\n" ++
    "  vars [" ++ ", ".intercalate vs ++ "]\n" ++
    "  sentences {\n"
  for s in r.sentences do
    out := out ++ printEarlySent 4 s
  out := out ++ "  }\n}\n\n"
  return out

def printTTy : TTy → String
  | .ty ty => printTy ty
  | .records fs =>
    let xs := fs.map fun rf =>
      match rf with
      | .mk f ty => tokField f ++ ": " ++ printTy ty
    "records [" ++ ", ".intercalate xs ++ "]"

def printSig (g : Sig) : String :=
  let hd :=
    match g.kind with
    | .field => "field " ++ tokField g.name
    | .method => "method " ++ tokIdent g.name
  let ps := g.params.map fun p =>
    tokIdent p.x ++ ": " ++ printTTy p.ty ++ (if p.optional then " opt" else "")
  hd ++ " (" ++ ", ".intercalate ps ++ ") -> " ++ printTTy g.ret

partial def printCellBody : CellBody → String
  | .field f => "field " ++ tokField f
  | .ty t => "ty (" ++ printTTy t ++ ")"
  | .sig g => "sig (" ++ printSig g ++ ")"
  | .stmt st => "stmt { " ++ printStmt 0 st ++ " }"
  | .alg a => "alg " ++ tokAlgRef a
  | .expr e => "expr (" ++ printExpr e ++ ")"
  | .op c => "op " ++ tokClause c
  | .component f => "component " ++ tokField f
  | .name s => "name " ++ escStr s
  | .lines cs => "lines [" ++ ", ".intercalate (cs.map printCellBody) ++ "]"
  | .dfn c => "dfn (" ++ printCellBody c ++ ")"
  | .code c => "code (" ++ printCellBody c ++ ")"
  | .link h c => "link " ++ escStr h ++ " (" ++ printCellBody c ++ ")"
  | .raw s => "raw " ++ escStr s
  | .text s => "text " ++ escStr s

def printTable (t : TableDef) : String := Id.run do
  let some b := t.body | return "table " ++ tokTable t.name ++ " retired\n\n"
  let k :=
    match b.kind with
    | .fields => "fields"
    | .slots => "slots"
    | .internalMethods => "internal_methods"
    | .abstractMethods => "abstract_methods"
    | .components => "components"
    | .properties => "properties"
    | .intrinsics => "intrinsics"
    | .conversion => "conversion"
    | .data => "data"
  let cap := match b.caption with | none => "" | some s => "  caption " ++ escStr s ++ "\n"
  let sch := match b.schema with | none => "" | some (s, hd) => "  schema (" ++ escStr s ++ ", " ++ boolStr hd ++ ")\n"
  let vs := b.vars.map tokIdent
  let mut out :=
    "table " ++ tokTable t.name ++ " " ++ tokClause b.clause ++ s!"#{b.idx} \{\n" ++
    "  kind " ++ k ++ "\n" ++
    "  thead " ++ boolStr b.thead ++ "\n" ++
    cap ++ sch ++
    "  vars [" ++ ", ".intercalate vs ++ "]\n" ++
    "  rows [\n"
  for r in b.rows do
    out := out ++ "    row [\n"
    for c in r do
      let sp := if c.rowspan == 1 && c.colspan == 1 then "" else s!" span ({c.rowspan}, {c.colspan})"
      out := out ++ "      cell" ++ sp ++ " { " ++ printCellBody c.body ++ " }\n"
    out := out ++ "    ]\n"
  out := out ++ "  ]\n}\n\n"
  return out

def printRKey : RKey → String
  | .str s => "str " ++ escStr s
  | .sym s => "sym " ++ escStr s

def printRVal : RVal → String
  | .undefined => "undefined"
  | .null => "null"
  | .bool b => boolStr b
  | .str s => escStr s
  | .number bits => s!"number {bits}"
  | .obj i => s!"obj {i}"
  | .sym d => "sym " ++ escStr d
  | .globalThis => "global_this"
  | .created a => "created " ++ tokAlgRef a

def printRAttrs (a : RAttrs) : String :=
  "{ w: " ++ boolStr a.w ++ ", e: " ++ boolStr a.e ++ ", c: " ++ boolStr a.c ++ " }"

def printRProp (p : RProp) : String :=
  let vs :=
    match p.val with
    | .data v => "data (" ++ printRVal v ++ ")"
    | .accessor g s =>
      let optStr (o : Option Nat) : String := match o with | none => "none" | some n => s!"some {n}"
      "accessor (" ++ optStr g ++ ", " ++ optStr s ++ ")"
  let flags :=
    (if p.annexB then " annexB" else "") ++
    (if p.opt then " opt" else "") ++
    (if p.omittable then " omittable" else "")
  "      prop " ++ printRKey p.key ++ " = " ++ vs ++ " attrs " ++ printRAttrs p.attrs ++ " " ++ tokClause p.clause ++ flags ++ "\n"

def printRObj (o : RObj) : String := Id.run do
  let ns := o.names.map tokField
  let ks := o.keys.map tokField
  let kstr :=
    match o.kind with
    | .ordinary => "ordinary"
    | .exotic c => "exotic " ++ tokClause c
  let proto := match o.proto with | none => "none" | some p => s!"some {p}"
  let slots := o.slots.map fun (f, v) => "(" ++ tokField f ++ ", " ++ printRVal v ++ ")"
  let fstr :=
    match o.fn_ with
    | none => ""
    | some f =>
      let astr := match f.alg with | none => "none" | some a => "some " ++ tokAlgRef a
      let pstr := match f.pfx with | none => "none" | some p => "some " ++ escStr p
      s!"  fn \{ alg {astr} len {f.len} name {printRKey f.name} pfx {pstr} ctor {boolStr f.ctor} async {boolStr f.isAsync} len_attrs {printRAttrs f.lenAttrs} name_attrs {printRAttrs f.nameAttrs} }\n"
  let flags := (if o.annexB then " annexB" else "") ++ (if o.opt then " opt" else "")
  let mut out :=
    s!"obj {o.idx} {escStr o.path} {tokClause o.clause}{flags} \{\n" ++
    "  names [" ++ ", ".intercalate ns ++ "]\n" ++
    "  keys [" ++ ", ".intercalate ks ++ "]\n" ++
    "  kind " ++ kstr ++ "\n" ++
    "  proto " ++ proto ++ " extensible " ++ boolStr o.extensible ++ "\n" ++
    "  slots [" ++ ", ".intercalate slots ++ "]\n" ++
    fstr
  if o.props.isEmpty then
    out := out ++ "  props []\n}\n\n"
  else
    out := out ++ "  props [\n"
    for p in o.props do
      out := out ++ printRProp p
    out := out ++ "  ]\n}\n\n"
  return out

def printClauseProps (cp : ClauseProps) : String := Id.run do
  let mut out := "clause_props " ++ tokClause cp.clause ++ " [\n"
  for p in cp.props do
    out := out ++ printRProp p
  out := out ++ "]\n\n"
  return out

def printSortTest : SortTest → String
  | .none => "none"
  | .alg a => "alg " ++ tokAlgRef a
  | .prim name args neg =>
    let as_ := args.map fun a =>
      match a with
      | .subject => "subject"
      | .enum_ e => tokEnum e
    (if neg then "not " else "") ++ tokPrim name ++ "(" ++ ", ".intercalate as_ ++ ")"

def printDecl : Decl → String
  | .clause id none => "clause " ++ tokClause id ++ "\n"
  | .clause id (some op) => "clause " ++ tokClause id ++ " op " ++ escStr op ++ "\n"
  | .field f => "field " ++ tokField f ++ "\n"
  | .enum_ e => "enum " ++ tokEnum e ++ "\n"
  | .method m => "method " ++ tokIdent m ++ "\n"
  | .externDef name none none => "extern def " ++ tokPrim name ++ "\n"
  | .externDef name sig meaning =>
    "extern def " ++ tokPrim name ++ " { sig " ++ escStr (sig.getD "") ++ " meaning " ++ escStr (meaning.getD "") ++ " }\n"
  | .syntax_ name none => "syntax " ++ tokIdent name ++ "\n"
  | .syntax_ name (some sd) =>
    if sd.superSorts.isEmpty && !sd.record && sd.test == .none then
      "syntax " ++ tokIdent name ++ " defined {}\n"
    else
      let su := sd.superSorts.map tokIdent
      "syntax " ++ tokIdent name ++ " defined { super [" ++ ", ".intercalate su ++ "] record " ++ boolStr sd.record ++ " test " ++ printSortTest sd.test ++ " }\n"
  | .sdo name none none => "sdo " ++ tokIdent name ++ "\n"
  | .sdo name header default =>
    let h := match header with | none => "" | some hd => " header (" ++ printSdoHeader hd ++ ")"
    let d := match default with | none => "" | some a => " default " ++ tokAlgRef a
    "sdo " ++ tokIdent name ++ " {" ++ h ++ d ++ " }\n"
  | .checkedJobs cs =>
    "checked_jobs [" ++ ", ".intercalate (cs.map tokClause) ++ "]\n"
  | .sortAlias from_ to =>
    "sort_alias " ++ escStr from_ ++ " -> " ++ tokIdent to ++ "\n"
  | .grammarAlt nt items =>
    let xs := items.map fun i =>
      match i with
      | .text x => escStr x
      | .cp n => "cp " ++ escStr n
    "grammar_alt |" ++ tokIdent nt ++ "| = [" ++ ", ".intercalate xs ++ "]\n"
  | .clauseProds clause prods =>
    "clause_prods " ++ tokClause clause ++ " = [" ++ ", ".intercalate (prods.map tokProd) ++ "]\n"

def itemGroupTag : TopItem → Nat
  | .decl (.clause _ _) => 1
  | .decl (.field _) => 2
  | .decl (.enum_ _) => 3
  | .decl (.method _) => 4
  | .decl (.externDef _ _ _) => 5
  | .decl (.syntax_ _ _) => 6
  | .decl (.sdo _ _ _) => 7
  | .decl (.checkedJobs _) => 8
  | .decl (.sortAlias _ _) => 9
  | .decl (.grammarAlt _ _) => 10
  | .decl (.clauseProds _ _) => 11
  | .param _ => 12
  | .nt _ => 13
  | .block _ => 14
  | .goal _ => 15
  | .cover _ => 16
  | .semi _ => 17
  | _ => 0

def printFile (f : SpecFile) : String :=
  match f.items with
  | [.specModule m] => SpecModel.Print.printSpecModule f.headerComment m
  | _ => Id.run do
    let mut out := ""
    if let some c := f.headerComment then
      out := out ++ c ++ "\n\n"
    if let some g := f.grammarDecl then
      out := out ++ "grammar " ++ g.asStr ++ "\n\n"
    let mut prevTag : Option Nat := none
    for item in f.items do
      let tag := itemGroupTag item
      if tag != 0 then
        if let some pt := prevTag then
          if pt != tag && pt != 0 then
            out := out ++ "\n"
      prevTag := some tag
      match item with
      | .decl d => out := out ++ printDecl d
      | .param p => out := out ++ "param " ++ tokIdent p ++ "\n"
      | .nt n => out := out ++ "nt " ++ tokIdent n ++ "\n"
      | .block b =>
        let k :=
          match b.kind with
          | .main => "main"
          | .supplemental n => "supplemental |" ++ tokIdent n ++ "|"
          | .overlay section_ mode cond => "overlay " ++ section_ ++ " " ++ mode ++ " " ++ cond
        let rs := b.rules.map fun r => "|" ++ tokIdent r ++ "|"
        out := out ++ "block " ++ b.grammar.asStr ++ " " ++ tokClause b.clause ++ " " ++ k ++ " [" ++ ", ".intercalate rs ++ "]\n"
      | .goal g =>
        out := out ++ "goal |" ++ tokIdent g.nt ++ "| " ++ printParamArgs g.args ++ " src " ++ g.src ++ "\n"
      | .cover c =>
        out := out ++ "cover " ++ tokProd c.context ++ " cover |" ++ tokIdent c.cover ++ "| refined |" ++ tokIdent c.refined ++ "|\n"
      | .semi s =>
        out := out ++ s!"semi {tokProd s.prod} pos {s.pos} {s.kind}\n"
      | .rule r => out := out ++ printRule r
      | .early e => out := out ++ printEarlyRow e
      | .table t => out := out ++ printTable t
      | .symbols syms =>
        out := out ++ "symbols [" ++ ", ".intercalate (syms.map escStr) ++ "]\n\n"
      | .rObj o => out := out ++ printRObj o
      | .clauseProps cp => out := out ++ printClauseProps cp
      | .def_ a => out := out ++ printAlgDef a
      | .sdoRow r => out := out ++ printSdoRow r
      | .specModule m => out := out ++ SpecModel.Print.printSpecModule none m
    return out

end Tools.SpecTec.Print
