module

public import Tools.SpecTec.Ast
public import Tools.SpecTec.Lexer
public import Tools.SpecTec.SpecModel.Parse

@[expose] public section

/-!
# Recursive-descent parser for ECMA-262 SpecTec `.spectec` files
-/

namespace Tools.SpecTec.Parse

open Tools.SpecTec
open Tools.SpecTec.Lexer

structure PState where
  toks : Array Token
  pos : Nat := 0

abbrev P (α : Type) := StateT PState (Except String) α

@[inline] def curTok : P Token := do
  let s ← get
  return s.toks[s.pos]!

@[inline] def peek : P TokKind := do
  return (← curTok).kind

@[inline] def peekAt (off : Nat) : P TokKind := do
  let s ← get
  let idx := s.pos + off
  if idx < s.toks.size then
    return s.toks[idx]!.kind
  else
    return .eof

@[inline] def savePos : P Nat := do
  return (← get).pos

@[inline] def restorePos (p : Nat) : P Unit := do
  modify fun s => { s with pos := p }

def pErr (msg : String) : P α := do
  let t ← curTok
  throw s!"line {t.line}:{t.col}: {msg} (found {repr t.kind})"

@[inline] def bump : P Token := do
  let s ← get
  let t := s.toks[s.pos]!
  if t.kind != .eof then
    set { s with pos := s.pos + 1 }
  return t

@[inline] def atKw (kw : String) : P Bool := do
  match ← peek with
  | .ident name false => return name == kw
  | _ => return false

@[inline] def eatKw (kw : String) : P Bool := do
  if ← atKw kw then
    let _ ← bump
    return true
  else
    return false

def expectKw (kw : String) : P Unit := do
  if !(← eatKw kw) then
    pErr s!"expected keyword `{kw}`"

def expect (want : TokKind) : P Unit := do
  if (← peek) == want then
    let _ ← bump
  else
    pErr s!"expected {repr want}"

def parseIdent : P String := do
  match ← peek with
  | .ident name _ =>
    let _ ← bump
    return name
  | _ => pErr "expected identifier"

def parseStrTok : P String := do
  match ← peek with
  | .str s =>
    let _ ← bump
    return s
  | _ => pErr "expected string literal"

def parseInt : P UInt64 := do
  match ← peek with
  | .int n =>
    let _ ← bump
    return n
  | _ => pErr "expected integer"

def parseNat : P Nat := do
  return (← parseInt).toNat

def parseBool : P Bool := do
  if ← eatKw "true" then
    return true
  else if ← eatKw "false" then
    return false
  else
    pErr "expected boolean"

def parseField : P String := do
  match ← peek with
  | .field f =>
    let _ ← bump
    return f
  | _ => pErr "expected field token [[...]]"

def parseEnum : P String := do
  match ← peek with
  | .enum_ e =>
    let _ ← bump
    return e
  | _ => pErr "expected enum token ~...~"

def parsePrim : P String := do
  match ← peek with
  | .prim p =>
    let _ ← bump
    return p
  | _ => pErr "expected primitive token $..."

def parseClause : P String := do
  match ← peek with
  | .clause c =>
    let _ ← bump
    return c
  | _ => pErr "expected clause token @..."

def parseAlgRef : P AlgRef := do
  let clause ← parseClause
  let idx ←
    match ← peek with
    | .hashIdx i =>
      let _ ← bump
      pure i
    | _ => pure 0
  return { clause, idx }

def parseProd : P String := do
  match ← peek with
  | .prod p =>
    let _ ← bump
    return p
  | _ => pErr "expected prod token p\"...\""

def parseTableTok : P String := do
  match ← peek with
  | .table t =>
    let _ ← bump
    return t
  | _ => pErr "expected table token t\"...\""

def parseCommaList (item : P α) : P (List α) := do
  expect .lBracket
  if (← peek) == .rBracket then
    let _ ← bump
    return []
  let mut out : Array α := #[]
  repeat do
    out := out.push (← item)
    if (← peek) == .comma then
      let _ ← bump
    else
      break
  expect .rBracket
  return out.toList

def parseSign : P Sign := do
  match ← peek with
  | .plus => let _ ← bump; return .plus
  | .minus => let _ ← bump; return .minus
  | _ => return .none

def parseNumeral : P Numeral := do
  if ← eatKw "hex" then
    expect .lParen
    let n ← parseInt
    expect .comma
    let d ← parseStrTok
    expect .rParen
    return .hex n d
  else if ← eatKw "frac" then
    expect .lParen
    let w ← parseInt
    expect .comma
    let f ← parseInt
    expect .comma
    let p ← parseInt
    expect .rParen
    return .frac w f p.toUInt32
  else
    return .dec (← parseInt)

def parseMag : P Mag := do
  if (← peek) == .inf then
    let _ ← bump
    return .inf
  else
    return .num (← parseNumeral)

def tokenAfterMatchingBrace : P (Option TokKind) := do
  let s ← get
  let mut depth : Nat := 0
  let mut i := s.pos
  while i < s.toks.size do
    match s.toks[i]!.kind with
    | .lBrace => depth := depth + 1
    | .rBrace =>
      depth := depth - 1
      if depth == 0 then
        if i + 1 < s.toks.size then
          return some s.toks[i + 1]!.kind
        else
          return none
    | .eof => return none
    | _ => pure ()
    i := i + 1
  return none

def tokenAfterMatchingParen : P (Option TokKind) := do
  let s ← get
  let mut depth : Nat := 0
  let mut i := s.pos
  while i < s.toks.size do
    match s.toks[i]!.kind with
    | .lParen => depth := depth + 1
    | .rParen =>
      depth := depth - 1
      if depth == 0 then
        if i + 1 < s.toks.size then
          return some s.toks[i + 1]!.kind
        else
          return none
    | .eof => return none
    | _ => pure ()
    i := i + 1
  return none

def isRelTok : TokKind → Option RelOp
  | .lt => some .lt
  | .le => some .le
  | .gt => some .gt
  | .ge => some .ge
  | .eqEq => some .eq
  | .ne => some .ne
  | _ => none

def isPredStartTok : TokKind → Bool
  | .ident "is" false | .ident "sat" false | .ident "fails" false => true
  | _ => false

def atPredStart : P Bool := do
  return isPredStartTok (← peek)

mutual

partial def parseParenArgs : P (List Expr) := do
  expect .lParen
  if (← peek) == .rParen then
    let _ ← bump
    return []
  let mut out : Array Expr := #[]
  repeat do
    out := out.push (← parseExpr)
    if (← peek) == .comma then
      let _ ← bump
    else
      break
  expect .rParen
  return out.toList

partial def parseExpr : P Expr :=
  parseAdd

partial def parseAdd : P Expr := do
  let mut e ← parseMul
  repeat do
    let opOpt : Option BinOp ←
      match ← peek with
      | .plus => pure (some .add)
      | .minus => pure (some .sub)
      | .ident "plus" false => pure (some .plus)
      | _ => pure none
    match opOpt with
    | none => break
    | some op =>
      let _ ← bump
      let rhs ← parseMul
      e := .bin op e rhs
  return e

partial def parseMul : P Expr := do
  let mut e ← parsePow
  repeat do
    let opOpt : Option BinOp ←
      match ← peek with
      | .star => pure (some .mul)
      | .slash => pure (some .div)
      | .ident "modulo" false => pure (some .modulo)
      | .ident "times" false => pure (some .times)
      | _ => pure none
    match opOpt with
    | none => break
    | some op =>
      let _ ← bump
      let rhs ← parsePow
      e := .bin op e rhs
  return e

partial def parsePow : P Expr := do
  let e ← parseUnary
  if (← peek) == .caret then
    let _ ← bump
    let rhs ← parsePow
    return .bin .pow e rhs
  else
    return e

partial def parseUnary : P Expr := do
  if (← peek) == .quest then
    let _ ← bump
    return .q (← parseUnary)
  else if (← peek) == .bang then
    let _ ← bump
    return .bang (← parseUnary)
  else if ← eatKw "neg" then
    return .un .neg (← parseUnary)
  else if ← eatKw "not" then
    return .un .not (← parseUnary)
  else
    parsePostfix

partial def parsePostfix : P Expr := do
  let mut e ← parseAtom
  repeat do
    match ← peek with
    | .field f =>
      let _ ← bump
      if (← peek) == .lParen then
        let args ← parseParenArgs
        e := .iMethod e f args
      else
        e := .field e f
    | .dot =>
      let _ ← bump
      let m ← parseIdent
      let args ← parseParenArgs
      e := .cMethod e m args
    | .lParen =>
      let args ← parseParenArgs
      e := .apply e args
    | .lBracket =>
      let _ ← bump
      let idx ← parseExpr
      expect .rBracket
      e := .index e idx
    | _ => break
  return e

partial def parseAtom : P Expr := do
  if (← peek) == .lBrace then
    let _ ← bump
    let e ← parseExpr
    expect .rBrace
    return e
  if (← peek) == .lParen then
    let _ ← bump
    let e ← parseExpr
    expect .rParen
    return .paren e
  if (← peek) == .lBracket then
    let es ← parseCommaList parseExpr
    return .list es
  match ← peek with
  | .bnd v => let _ ← bump; return .bnd v
  | .str s => let _ ← bump; return .val (.str s)
  | .int n => let _ ← bump; return .math .none (.num (.dec n))
  | .enum_ e => let _ ← bump; return .enum_ e
  | .field f => let _ ← bump; return .fieldName f
  | .nt n args =>
    let _ ← bump
    let pargs := args.map fun a => { param := a.param, plus := a.sign == .plus }
    return .nt n pargs
  | .clause _ =>
    let r ← parseAlgRef
    let args ← parseParenArgs
    return .call (.alg r) args
  | .prim p =>
    let _ ← bump
    let args ← parseParenArgs
    return .call (.prim p) args
  | .ident name true =>
    let _ ← bump
    return .var name
  | .ident name false =>
    match name with
    | "undefined" => let _ ← bump; return .val .undefined
    | "null" => let _ ← bump; return .val .null
    | "true" => let _ ← bump; return .val (.bool true)
    | "false" => let _ ← bump; return .val (.bool false)
    | "this" => let _ ← bump; return .val .this
    | "nan" => let _ ← bump; return .val (.nan .none)
    | "nan_f" => let _ ← bump; return .val (.nan .f)
    | "nan_z" => let _ ← bump; return .val (.nan .z)
    | "err" => let _ ← bump; return .val (.err (← parseField))
    | "bign" =>
      if (← peekAt 1) == .lParen then
        let _ ← bump
        expect .lParen
        let n ← parseNumeral
        expect .rParen
        return .val (.bigN n)
      else
        let _ ← bump
        return .var name
    | "num_n" | "num_f" | "num_z" =>
      let sub := match name with | "num_n" => Sub.none | "num_f" => Sub.f | _ => Sub.z
      let _ ← bump
      expect .lParen
      let sg ← parseSign
      let m ← parseMag
      expect .rParen
      return .val (.num sg m sub)
    | "math" =>
      let _ ← bump
      expect .lParen
      let sg ← parseSign
      let m ← parseMag
      expect .rParen
      return .math sg m
    | "param" => let _ ← bump; return .param (← parseIdent)
    | "intrinsic" => let _ ← bump; return .intrinsic (← parseField)
    | "prods" => let _ ← bump; return .prod (← parseCommaList parseProd)
    | "cu" | "cp" =>
      let isCp := name == "cp"
      let _ ← bump
      expect .lParen
      let n ← parseInt
      expect .comma
      let d ← parseStrTok
      expect .comma
      let nm ← if ← eatKw "none" then pure none else some <$> parseStrTok
      expect .rParen
      return if isCp then .codePoint n d nm else .codeUnit n d nm
    | "code" =>
      match ← peekAt 1 with
      | .str _ => let _ ← bump; return .code (← parseStrTok)
      | _ => let _ ← bump; return .var name
    | "term" =>
      match ← peekAt 1 with
      | .str _ => let _ ← bump; return .term (← parseStrTok)
      | _ => let _ ← bump; return .var name
    | "call_at" =>
      let _ ← bump
      let a ← parseAlgRef
      let args ← parseParenArgs
      return .callAt a args
    | "sdo" =>
      let _ ← bump
      let sdo ← parseIdent
      expect .lParen
      let sub ← parseExpr
      let mut args : Array Expr := #[]
      if (← peek) == .semi then
        let _ ← bump
        repeat do
          args := args.push (← parseExpr)
          if (← peek) == .comma then
            let _ ← bump
          else
            break
      expect .rParen
      return .sdo sdo sub args.toList
    | "component" =>
      let _ ← bump
      let f ← parseField
      expectKw "of"
      let sub ← parseUnary
      return .component f sub
    | "record" =>
      let _ ← bump
      let sort ← if (← peek) == .lBrace then pure none else some <$> parseIdent
      expect .lBrace
      let mut fs : Array RecordFieldExpr := #[]
      if (← peek) != .rBrace then
        repeat do
          let f ← parseField
          expect .colon
          let e ← parseExpr
          fs := fs.push (.mk f e)
          if (← peek) == .comma then
            let _ ← bump
          else
            break
      expect .rBrace
      return .record sort fs.toList
    | "resumed_with" =>
      let _ ← bump
      expect .lParen
      let e ← parseExpr
      expect .rParen
      return .resumedWith e
    | "this_node" => let _ ← bump; return .thisNode
    | "this_value" => let _ ← bump; return .thisValue
    | "new_target" => let _ ← bump; return .newTarget
    | "child" =>
      let _ ← bump
      let k ← parseNat
      match ← peek with
      | .nt nt args =>
        if !args.isEmpty then pErr "unexpected args on child |NT|"
        let _ ← bump
        return .child k nt
      | _ => pErr "expected |NT| after child index"
    | "child_of" =>
      let _ ← bump
      expect .lParen
      let e ← parseExpr
      expect .comma
      match ← peek with
      | .nt nt args =>
        if !args.isEmpty then pErr "unexpected args on child_of |NT|"
        let _ ← bump
        expect .rParen
        return .childOf e nt
      | _ => pErr "expected |NT| in child_of"
    | "clause" => let _ ← bump; return .xref (← parseClause)
    | "ref" => let _ ← bump; return .definition (← parseClause)
    | "closure" => let _ ← bump; return .closure (← parseNat)
    | "table" => let _ ← bump; return .table (← parseTableTok)
    | "table_step" =>
      let _ ← bump
      expect .lParen
      let t ← parseTableTok
      expect .comma
      let k ← parseExpr
      expect .rParen
      return .tableStep t k
    | "data" =>
      let _ ← bump
      if ← eatKw "sort" then
        return .data (.sort (← parseIdent))
      else if ← eatKw "choice" then
        return .data (.choice (← parseNat))
      else if ← eatKw "absent" then
        return .data .absent
      else
        pErr "expected sort, choice, or absent after data"
    | "bool" =>
      if (← peekAt 1) == .lParen then
        let _ ← bump
        expect .lParen
        let c ← parseCond
        expect .rParen
        return .ofCond c
      else
        let _ ← bump
        return .var name
    | _ =>
      let _ ← bump
      return .var name
  | _ => pErr "expected expression"

partial def parsePred : P Pred := do
  if ← eatKw "is" then
    let neg ← eatKw "not"
    let neither ← eatKw "neither"
    if ← eatKw "val" then
      expect .lBrace
      let mut vs : Array Expr := #[]
      if (← peek) != .rBrace then
        repeat do
          vs := vs.push (← parseExpr)
          if (← peek) == .semi then
            let _ ← bump
          else
            break
      expect .rBrace
      return .isVal neg neither vs.toList
    else if ← eatKw "ty" then
      expect .lBrace
      let mut ts : Array TyExpr := #[]
      if (← peek) != .rBrace then
        repeat do
          ts := ts.push (← parseTy)
          if (← peek) == .semi then
            let _ ← bump
          else
            break
      expect .rBrace
      return .isTy neg neither ts.toList
    else
      pErr "expected val or ty in is predicate"
  else if (← atKw "sat") || (← atKw "fails") then
    let neg ← eatKw "fails"
    if !neg then
      expectKw "sat"
    let callee ←
      match ← peek with
      | .clause _ => Callee.alg <$> parseAlgRef
      | .prim p => let _ ← bump; pure (Callee.prim p)
      | _ => pErr "expected @clause or $prim after sat/fails"
    let args ← parseParenArgs
    return .call callee args neg
  else
    pErr "expected predicate (is/sat/fails)"

partial def parsePredChain : P (Pred × List ConjPred) := do
  let p ← parsePred
  let mut rest : Array ConjPred := #[]
  repeat do
    let conjOpt : Option Conj ←
      if ← atKw "and" then pure (some .and)
      else if ← atKw "or" then pure (some .or)
      else pure none
    match conjOpt with
    | none => break
    | some conj =>
      if !(isPredStartTok (← peekAt 1)) then
        break
      let _ ← bump
      rest := rest.push (.mk conj (← parsePred))
  return (p, rest.toList)

partial def parseCond : P Cond := do
  let first ← parseCondAnd
  let mut cs : Array Cond := #[first]
  while ← eatKw "or" do
    cs := cs.push (← parseCondAnd)
  if cs.size == 1 then
    return cs[0]!
  else
    return .or cs.toList

partial def parseCondAnd : P Cond := do
  let first ← parseCondAtom
  let mut cs : Array Cond := #[first]
  while ← eatKw "and" do
    cs := cs.push (← parseCondAtom)
  if cs.size == 1 then
    return cs[0]!
  else
    return .and cs.toList

partial def parseCondAtom : P Cond := do
  if (← peek) == .lBrace then
    let after ← tokenAfterMatchingBrace
    let isExprLhs :=
      match after with
      | some k => (isRelTok k).isSome || isPredStartTok k
      | none => false
    if !isExprLhs then
      let _ ← bump
      let c ← parseCond
      expect .rBrace
      return c
  if (← atKw "all") && (← peekAt 1) == .lBracket then
    let _ ← bump
    expect .lBracket
    expect .rBracket
    return .and []
  if (← atKw "any") && (← peekAt 1) == .lBracket then
    let _ ← bump
    expect .lBracket
    expect .rBracket
    return .or []
  if (← peek) == .lParen then
    let after ← tokenAfterMatchingParen
    let isExprLhs :=
      match after with
      | some k =>
        (isRelTok k).isSome || isPredStartTok k ||
        (match k with
         | .plus | .minus | .star | .slash | .caret | .field _ | .dot | .lBracket => true
         | .ident "plus" false | .ident "modulo" false | .ident "times" false => true
         | _ => false)
      | none => false
    if !isExprLhs then
      let _ ← bump
      let c ← parseCond
      expect .rParen
      return .paren c
  if ← atKw "alg" then
    if let .clause _ ← peekAt 1 then
      let _ ← bump
      return .alg (← parseAlgRef)
  if ← atKw "pass" then
    if let .str _ ← peekAt 1 then
      let _ ← bump
      return .pass (← parseStrTok)
  if ← atKw "expr" then
    let save ← savePos
    let lhsOpt ← try some <$> parseExpr catch _ => pure none
    if let some lhs := lhsOpt then
      if let some op := isRelTok (← peek) then
        let _ ← bump
        let rhs ← parseExpr
        return .rel op lhs rhs
      else if ← atPredStart then
        let (p, rest) ← parsePredChain
        return .preds lhs p rest
    restorePos save
    let _ ← bump
    return .expr (← parseExpr)
  let lhs ← parseExpr
  if let some op := isRelTok (← peek) then
    let _ ← bump
    let rhs ← parseExpr
    return .rel op lhs rhs
  else if ← atPredStart then
    let (p, rest) ← parsePredChain
    return .preds lhs p rest
  else
    pErr "expected relational op or predicate in condition"

partial def parseTy : P TyExpr := do
  let first ← parseTy2
  let mut ts : Array TyExpr := #[first]
  while (← peek) == .pipe do
    let _ ← bump
    ts := ts.push (← parseTy2)
  if ts.size == 1 then
    return ts[0]!
  else
    return .union ts.toList

partial def parseTy2 : P TyExpr := do
  let mut t ←
    if (← peek) == .lBrace then
      let _ ← bump
      let inner ← parseTy
      expect .rBrace
      pure inner
    else if ← eatKw "sort" then
      let mods ← parseCommaList parseIdent
      let sort ← parseIdent
      pure (.sort mods sort)
    else if ← eatKw "list" then
      expect .lt
      let inner ← parseTy
      expect .gt
      pure (.listOf inner)
    else if ← eatKw "seq" then
      expect .lt
      let inner ← parseTy
      expect .gt
      pure (.seqOf inner)
    else if ← eatKw "butnot" then
      expect .lParen
      let a ← parseTy
      expect .comma
      let b ← parseTy
      expect .rParen
      pure (.butNot a b)
    else if ← eatKw "doc" then
      TyExpr.doc <$> parseStrTok
    else if ← eatKw "completion" then
      expect .lt
      let inner ← if ← eatKw "none" then pure none else some <$> parseTy
      expect .gt
      pure (.completion inner)
    else if ← eatKw "interval" then
      let base ← parseTy2
      expect .lBracket
      let lo ← parseExpr
      expect .comma
      let hi ← parseExpr
      expect .rBracket
      pure (.interval base lo hi)
    else if ← eatKw "val" then
      expect .lParen
      let e ← parseExpr
      expect .rParen
      pure (.value e)
    else if ← eatKw "var" then
      TyExpr.var <$> parseIdent
    else if let .nt nt args ← peek then
      if !args.isEmpty then pErr "unexpected args on type |NT|"
      let _ ← bump
      pure (.nt nt)
    else if ← eatKw "record" then
      expect .lBrace
      let mut fs : Array RecordFieldTy := #[]
      if (← peek) != .rBrace then
        repeat do
          let f ← parseField
          expect .colon
          let ft ← parseTy
          fs := fs.push (.mk f ft)
          if (← peek) == .comma then
            let _ ← bump
          else
            break
      expect .rBrace
      pure (.record fs.toList)
    else if ← eatKw "pred" then
      expect .lParen
      let p ← parsePred
      expect .rParen
      pure (.pred p)
    else
      let sort ← parseIdent
      pure (.sort [] sort)
  while ← eatKw "that" do
    let (p, rest) ← parsePredChain
    t := .that t p rest
  return t

end

mutual

partial def parseBody : P Body := do
  if (← peek) == .arrow then
    let _ ← bump
    return .inline (← parseStmt)
  else if (← peek) == .lBrace then
    let _ ← bump
    let mut ns : Array Stmt := #[]
    while (← peek) != .rBrace do
      ns := ns.push (← parseStmt)
    let _ ← bump
    return .block ns.toList
  else
    pErr "expected '->' or '{' for body"

partial def parseBracedStmts : P (List Stmt) := do
  expect .lBrace
  let mut ns : Array Stmt := #[]
  while (← peek) != .rBrace do
    ns := ns.push (← parseStmt)
  let _ ← bump
  return ns.toList

partial def parseStmt : P Stmt := do
  let .ident name false ← peek | pErr "expected statement keyword"
  let kwTok ← bump
  match name with
  | "let" =>
    let x ← parseIdent
    expect .eq
    let e ← parseExpr
    return .let_ x e
  | "set" =>
    let place ←
      if ← eatKw "var" then
        Place.var <$> parseIdent
      else if ← eatKw "field" then
        let o ← parsePostfix
        match o with
        | .field obj f => pure (.field obj f)
        | _ => pErr "expected object[[field]] in set field"
      else if ← eatKw "expr" then
        Place.expr <$> parsePostfix
      else
        pErr "expected var, field, or expr after set"
    expect .eq
    let rhs ← parseExpr
    return .set place rhs
  | "return" =>
    let cur ← curTok
    if cur.line != kwTok.line || cur.kind == .rBrace || cur.kind == .eof then
      return .ret none
    else
      return .ret (some (← parseExpr))
  | "perform" => return .perform (← parseExpr)
  | "if" =>
    let c ← parseCond
    let bd ← parseBody
    let mut arms : Array Arm := #[]
    while ← eatKw "else_if" do
      let ac ← parseCond
      let abd ← parseBody
      arms := arms.push (.mk (some ac) abd)
    let els ←
      if ← eatKw "else" then
        some <$> (.mk none <$> parseBody)
      else
        pure none
    return .if_ c bd arms.toList els
  | "if_else" =>
    let c ← parseCond
    expect .lBrace
    let s1 ← parseStmt
    expect .rBrace
    expectKw "else"
    expect .lBrace
    let s2 ← parseStmt
    expect .rBrace
    return .ifElse c s1 s2
  | "assert" =>
    if (← peek) == .bang then
      let _ ← bump
      return .assertAlways (← parseCond)
    else
      return .assert (← parseCond)
  | "assert_if" =>
    let c ← parseCond
    expectKw "then"
    let d ← parseCond
    return .assertIf c d
  | "unreachable" => return .unreachable (← parseInt)
  | "throw" => return .throwVal (← parseExpr)
  | "note" => return .note (← parseStrTok)
  | "repeat" => return .repeat_ (← parseBracedStmts)
  | "repeat_while" =>
    let c ← parseCond
    let ns ← parseBracedStmts
    return .repeatWhile c ns
  | "repeat_until" =>
    let c ← parseCond
    let ns ← parseBracedStmts
    return .repeatUntil c ns
  | "for_each" =>
    let x ← parseIdent
    let ty ← if (← peek) == .colon then let _ ← bump; some <$> parseTy else pure none
    let rev ← eatKw "rev"
    expectKw "in"
    let list ← parseExpr
    let body ← parseBody
    return .forEach x ty list rev body
  | "for_each_rec" =>
    let fields ← parseCommaList parseField
    let x ← parseIdent
    expectKw "in"
    let list ← parseExpr
    let body ← parseBody
    return .forEachRec fields x list body
  | "for_range" =>
    let x ← parseIdent
    let loIncl ← if ← eatKw "incl" then pure true else do expectKw "excl"; pure false
    let lo ← parseExpr
    expect .dotDot
    let hiIncl ← if ← eatKw "incl" then pure true else do expectKw "excl"; pure false
    let hi ← parseExpr
    let desc ← eatKw "desc"
    let body ← parseBody
    return .forRange x lo loIncl hi hiIncl desc body
  | "for_keys" =>
    let x ← parseIdent
    expectKw "of"
    let obj ← parseExpr
    expectKw "where"
    let cond ← parseCond
    expectKw "order"
    let order ← parseInt
    let body ← parseBody
    return .forKeys x obj cond order body
  | "for_index" =>
    let x ← parseIdent
    expectKw "of"
    let list ← parseExpr
    let body ← parseBody
    return .forIndex x list body
  | "for_children" =>
    let x ← parseIdent
    let body ← parseBody
    return .forChildren x body
  | "for_children_of" =>
    let x ← parseIdent
    expectKw "in"
    let expr ← parseExpr
    let body ← parseBody
    return .forChildrenOf x expr body
  | "repeat_n" =>
    let e ← parseExpr
    let ns ← parseBracedStmts
    return .repeatN e ns
  | "suspend" =>
    let e ← parseExpr
    expectKw "kind"
    let v ← parseInt
    return .suspend e v
  | "push" =>
    let e ← parseExpr
    expectKw "kind"
    let v ← parseInt
    return .push e v
  | "remove" =>
    let e ← parseExpr
    expectKw "kind"
    let v ← parseInt
    return .remove e v
  | "remove_restore" =>
    let e ← parseExpr
    expectKw "with"
    let r ← parseExpr
    return .removeRestore e r
  | "resume_top" => return .resumeTop
  | "resume_let" =>
    let ctx ← parseExpr
    expectKw "with"
    let val ← parseExpr
    expect .arrow
    let x ← parseIdent
    return .resumeLet ctx val x
  | "resume" =>
    let e ← parseExpr
    expectKw "with"
    let v ← parseExpr
    return .resume e v
  | "set_code_state" =>
    let e ← parseExpr
    expectKw "to"
    let f ← parseExpr
    return .setCodeState e f
  | "block" => return .block (← parseBracedStmts)
  | _ => pErr s!"unknown statement `{name}`"

end

def parseAlgKind : P AlgKind := do
  let s ← parseIdent
  match s with
  | "ao" => return .ao
  | "sdo" => return .sdo
  | "builtin" => return .builtin
  | "internal_method" => return .internalMethod
  | "concrete_method" => return .concreteMethod
  | "numeric_method" => return .numericMethod
  | "host_defined" => return .hostDefined
  | "impl_defined" => return .implDefined
  | "untyped" => return .untyped
  | _ => pErr s!"unknown alg kind `{s}`"

def parseHeader : P Header := do
  expect .lParen
  expectKw "kind"
  let kind ← parseAlgKind
  let recv ←
    if ← eatKw "recv" then
      let x ← parseIdent
      expect .colon
      let ty ← parseTy
      pure (some (x, ty))
    else
      pure none
  expectKw "params"
  let params ← parseCommaList do
    let x ← parseIdent
    let ty ← if (← peek) == .colon then let _ ← bump; some <$> parseTy else pure none
    let optional ← eatKw "opt"
    let rest ← eatKw "rest"
    return ({ x, ty, optional, rest } : ParamDecl)
  let ret ←
    if (← peek) == .arrow then
      let _ ← bump
      some <$> parseTy
    else
      pure none
  expect .rParen
  return { kind, recv, params, ret }

def parseSdoHeader : P SdoHeader := do
  expect .lParen
  expectKw "kind"
  let kind ← parseAlgKind
  let recv ←
    if ← eatKw "recv" then
      expectKw "slot"
      let sl ← parseNat
      expect .colon
      let ty ← parseTy
      pure (some (sl, ty))
    else
      pure none
  expectKw "params"
  let params ← parseCommaList do
    expectKw "slot"
    let slot ← parseNat
    let ty ← if (← peek) == .colon then let _ ← bump; some <$> parseTy else pure none
    let optional ← eatKw "opt"
    let rest ← eatKw "rest"
    return ({ slot, ty, optional, rest } : HeaderSlot)
  let ret ←
    if (← peek) == .arrow then
      let _ ← bump
      some <$> parseTy
    else
      pure none
  expect .rParen
  return { kind, recv, params, ret }

def parseClosure : P CloLit := do
  expectKw "closure"
  let ks ← parseIdent
  let kind ←
    match ks with
    | "abstract" => pure CloKind.abstract
    | "job" => pure CloKind.job
    | "matcher" => pure CloKind.matcher
    | "matcher_continuation" => pure CloKind.matcherContinuation
    | "read_modify_write" => pure CloKind.readModifyWrite
    | _ => pErr s!"unknown closure kind `{ks}`"
  let atomic ← eatKw "atomic"
  expectKw "params"
  let params ← if ← eatKw "none" then pure none else some <$> parseCommaList parseIdent
  expectKw "captures"
  let captures ← parseCommaList parseIdent
  let frame ←
    if ← eatKw "frame" then
      expect .lParen
      let a ← parseIdent
      expect .comma
      let b ← parseIdent
      expect .comma
      let c ← parseIdent
      expect .rParen
      pure (some (a, b, c))
    else
      pure none
  let body ← parseBracedStmts
  return { kind, atomic, params, captures, frame, body }

def parseDef : P AlgDef := do
  expectKw "def"
  let id ← parseAlgRef
  let name ← parseStrTok
  let header ← parseHeader
  expectKw "vars"
  let vars ← parseCommaList parseIdent
  expect .lBrace
  let mut body : Array Stmt := #[]
  let mut closures : Array CloLit := #[]
  while (← peek) != .rBrace do
    if ← atKw "closure" then
      closures := closures.push (← parseClosure)
    else if closures.isEmpty then
      body := body.push (← parseStmt)
    else
      pErr "statement after closure inside def"
  let _ ← bump
  return { id, name, header, vars, body := body.toList, closures := closures.toList }

def parseSdoRow : P SdoRowDef := do
  expectKw "sdo_row"
  let id ← parseAlgRef
  let sdo ← parseIdent
  expectKw "form"
  let form ←
    if ← eatKw "alg" then
      pure RowForm.alg
    else
      expectKw "equation"
      pure RowForm.equation
  let annex ← eatKw "annex"
  expect .lBrace
  expectKw "prods"
  let prods ← parseCommaList parseProd
  expectKw "keys"
  let keys ← parseCommaList parseStrTok
  expectKw "vars"
  let vars ← parseCommaList parseIdent
  expectKw "steps"
  let steps ← parseBracedStmts
  let mut closures : Array CloLit := #[]
  while ← atKw "closure" do
    closures := closures.push (← parseClosure)
  expect .rBrace
  return { id, sdo, form, annex, prods, keys, vars, steps, closures := closures.toList }

def parseSortTest : P SortTest := do
  if ← eatKw "none" then
    return .none
  else if ← eatKw "alg" then
    return .alg (← parseAlgRef)
  else
    let neg ← eatKw "not"
    let name ← parsePrim
    expect .lParen
    let mut args : Array SortTestArg := #[]
    if (← peek) != .rParen then
      repeat do
        if ← eatKw "subject" then
          args := args.push .subject
        else
          args := args.push (.enum_ (← parseEnum))
        if (← peek) == .comma then
          let _ ← bump
        else
          break
    expect .rParen
    return .prim name args.toList neg

def parseGrammarId : P GrammarId := do
  let s ← parseIdent
  match GrammarId.parse s with
  | .ok g => return g
  | .error e => pErr e

def parseTerminal : P Terminal := do
  if ← eatKw "alt" then
    return .text (← parseStrTok) true
  else if ← eatKw "cp" then
    return .cp (← parseIdent)
  else
    return .text (← parseStrTok) false

def parseGSym : P GrammarSym := do
  match ← peek with
  | .nt n args =>
    let _ ← bump
    return .nt n args
  | _ => return .t (← parseTerminal)

def parseLookItem : P LookItem := do
  if ← eatKw "noLT" then
    return .noLT
  else
    return .t (← parseTerminal)

def parseLookSeq : P (List LookItem) := do
  let mut out : Array LookItem := #[]
  repeat do
    match ← peek with
    | .comma | .rBrace | .rBracket | .eof => break
    | _ => out := out.push (← parseLookItem)
  return out.toList

def parseGrammarItem : P GrammarItem := do
  if (← peek) == .gt then
    let _ ← bump
    return .phrase (← parseIdent)
  if (← peek) == .lBracket then
    let _ ← bump
    if ← eatKw "noLT" then
      expect .rBracket
      return .noLT
    if ← eatKw "empty" then
      expect .rBracket
      return .empty
    if ← eatKw "onlyIf" then
      let p ← parseIdent
      expect .rBracket
      return .onlyIf p
    expectKw "lookahead"
    let la ←
      if (← peek) == .eqEq then
        let _ ← bump
        Lookahead.eq <$> parseLookSeq
      else if (← peek) == .ne then
        let _ ← bump
        Lookahead.ne <$> parseLookSeq
      else if ← eatKw "in" then
        expect .lBrace
        let mut sets : Array (List LookItem) := #[]
        repeat do
          sets := sets.push (← parseLookSeq)
          if (← peek) == .comma then
            let _ ← bump
          else
            break
        expect .rBrace
        pure (.mem sets.toList)
      else if ← eatKw "not_in" then
        if (← peek) == .lBrace then
          let _ ← bump
          let mut sets : Array (List LookItem) := #[]
          repeat do
            sets := sets.push (← parseLookSeq)
            if (← peek) == .comma then
              let _ ← bump
            else
              break
          expect .rBrace
          pure (.notMem sets.toList)
        else
          match ← peek with
          | .nt nt args =>
            if !args.isEmpty then pErr "unexpected args in lookahead not_in |NT|"
            let _ ← bump
            pure (.notMemNt nt)
          | _ => pErr "expected { or |NT| after lookahead not_in"
      else
        pErr "expected ==, !=, in, or not_in after lookahead"
    expect .rBracket
    return .lookahead la
  let s ← parseGSym
  if ← eatKw "butnot" then
    let ex ←
      if ← eatKw "one_of" then
        let orSep ← if ← eatKw "or" then pure true else do expectKw "plain"; pure false
        let syms ← parseCommaList parseGSym
        pure (.oneOf syms orSep)
      else
        Exclusion.sym <$> parseGSym
    return .butNot s ex
  else
    let opt := (← peek) == .quest
    if opt then let _ ← bump
    return .sym s opt

def parseGuard : P (List ParamArg) := do
  if (← peek) != .lBracket then
    return []
  parseCommaList do
    let plus ←
      match ← peek with
      | .plus => let _ ← bump; pure true
      | .tilde => let _ ← bump; pure false
      | _ => pErr "expected + or ~ in guard"
    let param ← parseIdent
    return { param, plus }

def parseRule : P Rule := do
  expectKw "rule"
  let grammar ← parseGrammarId
  let .nt lhs ntArgs ← peek | pErr "expected |LHS| after grammar id"
  if !ntArgs.isEmpty then pErr "unexpected args on rule |LHS|"
  let _ ← bump
  let params ← parseCommaList parseIdent
  let colons ←
    match ← peek with
    | .colon => let _ ← bump; pure Colons.one
    | .colons2 => let _ ← bump; pure Colons.two
    | .colons3 => let _ ← bump; pure Colons.three
    | _ => pErr "expected :, ::, or :::"
  let body ←
    if ← eatKw "one_of" then
      expect .lBrace
      let mut rows : Array (List Terminal) := #[]
      while ← eatKw "row" do
        rows := rows.push (← parseCommaList parseTerminal)
      expect .rBrace
      pure (.oneOf rows.toList)
    else
      expect .lBrace
      let mut alts : Array Alt := #[]
      while (← peek) == .pipe do
        let altLine := (← curTok).line
        let _ ← bump
        let guard ←
          if (← peek) == .lBracket && ((← peekAt 1) == .plus || (← peekAt 1) == .tilde) then
            parseGuard
          else
            pure []
        let mut rhs : Array GrammarItem := #[]
        repeat do
          let cur ← curTok
          if cur.line != altLine then break
          match cur.kind with
          | .hashLabel | .pipe | .rBrace | .eof => break
          | _ => rhs := rhs.push (← parseGrammarItem)
        let label ←
          if (← peek) == .hashLabel then
            let _ ← bump
            some <$> parseStrTok
          else
            pure none
        alts := alts.push { guard, rhs := rhs.toList, label }
      expect .rBrace
      pure (.alts alts.toList)
  return { grammar, lhs, params, colons, body }

partial def parseEarlySent : P EarlySent := do
  let .ident name false ← peek | pErr "expected early error sentence keyword"
  let _ ← bump
  match name with
  | "syntax_error" | "early_syntax_error" =>
    let early := name == "early_syntax_error"
    let cond ← parseCond
    let unless_ ←
      if ← eatKw "unless" then
        let uf ←
          if ← eatKw "plain" then pure UnlessForm.plain
          else if ← eatKw "comma" then pure UnlessForm.comma
          else do expectKw "opt"; pure UnlessForm.optional
        some <$> ((uf, ·) <$> parseCond)
      else
        pure none
    return .syntaxError early cond unless_
  | "syntax_error_ins" =>
    let a ← parseCond
    expect .amp
    let b ← parseCond
    return .syntaxErrorIns a b
  | "must_cover" =>
    let e ← parseExpr
    expect .colon
    let t ← parseTy
    return .mustCover e t
  | "rules_applied" =>
    let ps ← parseCommaList parseProd
    let raw ← parseStrTok
    return .rulesApplied ps raw
  | "if_inline" =>
    let c ← parseCond
    expect .arrow
    let s ← parseEarlySent
    return .ifInline c s
  | "info" =>
    expect .lBrace
    let s ← parseStmt
    expect .rBrace
    return .info s
  | "not_applied" =>
    let c ← parseCond
    expect .lBrace
    let s ← parseStmt
    expect .rBrace
    return .notApplied c s
  | "for_each_in" =>
    let x ← parseIdent
    expect .colon
    let ty ← parseTy
    expectKw "in"
    let list ← parseExpr
    expectKw "where"
    let cond ← parseCond
    expect .lBrace
    let stmt ← parseStmt
    expect .rBrace
    return .forEachIn x ty list cond stmt
  | "stmt" =>
    expect .lBrace
    let s ← parseStmt
    expect .rBrace
    return .stmt s
  | _ => pErr s!"unknown early sentence `{name}`"

def parseEarly : P EarlyRow := do
  expectKw "early"
  let id ← parseAlgRef
  let sdo ← parseIdent
  let modifies ← eatKw "modifies"
  expect .lBrace
  expectKw "prods"
  let prods ← parseCommaList parseProd
  expectKw "keys"
  let keys ← parseCommaList parseStrTok
  expectKw "vars"
  let vars ← parseCommaList parseIdent
  expectKw "sentences"
  expect .lBrace
  let mut sentences : Array EarlySent := #[]
  while (← peek) != .rBrace do
    sentences := sentences.push (← parseEarlySent)
  let _ ← bump
  expect .rBrace
  return { id, sdo, modifies, prods, keys, vars, sentences := sentences.toList }

def parseTTy : P TTy := do
  if ← eatKw "records" then
    let fs ← parseCommaList do
      let f ← parseField
      expect .colon
      let t ← parseTy
      return RecordFieldTy.mk f t
    return .records fs
  else
    return .ty (← parseTy)

def parseSig : P Sig := do
  let (kind, name) ←
    if ← eatKw "field" then
      pure (SigKind.field, ← parseField)
    else
      expectKw "method"
      pure (SigKind.method, ← parseIdent)
  expect .lParen
  let mut params : Array SigParam := #[]
  if (← peek) != .rParen then
    repeat do
      let x ← parseIdent
      expect .colon
      let ty ← parseTTy
      let optional ← eatKw "opt"
      params := params.push { x, ty, optional }
      if (← peek) == .comma then
        let _ ← bump
      else
        break
  expect .rParen
  expect .arrow
  let ret ← parseTTy
  return { kind, name, params := params.toList, ret }

partial def parseCellBody : P CellBody := do
  let .ident name false ← peek | pErr "expected table cell body tag"
  let _ ← bump
  match name with
  | "field" => return .field (← parseField)
  | "ty" =>
    expect .lParen
    let t ← parseTTy
    expect .rParen
    return .ty t
  | "sig" =>
    expect .lParen
    let g ← parseSig
    expect .rParen
    return .sig g
  | "stmt" =>
    expect .lBrace
    let s ← parseStmt
    expect .rBrace
    return .stmt s
  | "alg" => return .alg (← parseAlgRef)
  | "expr" =>
    expect .lParen
    let e ← parseExpr
    expect .rParen
    return .expr e
  | "op" => return .op (← parseClause)
  | "component" => return .component (← parseField)
  | "name" => return .name (← parseStrTok)
  | "lines" => return .lines (← parseCommaList parseCellBody)
  | "dfn" =>
    expect .lParen
    let inner ← parseCellBody
    expect .rParen
    return .dfn inner
  | "code" =>
    expect .lParen
    let inner ← parseCellBody
    expect .rParen
    return .code inner
  | "link" =>
    let href ← parseStrTok
    expect .lParen
    let inner ← parseCellBody
    expect .rParen
    return .link href inner
  | "raw" => return .raw (← parseStrTok)
  | "text" => return .text (← parseStrTok)
  | _ => pErr s!"unknown cell body `{name}`"

def parseTable : P TableDef := do
  expectKw "table"
  let name ← parseTableTok
  if ← eatKw "retired" then
    return { name, body := none }
  let clause ← parseClause
  let .hashIdx idx ← peek | pErr "expected #idx after table clause"
  let _ ← bump
  expect .lBrace
  expectKw "kind"
  let ks ← parseIdent
  let kind ←
    match ks with
    | "fields" => pure TableKind.fields
    | "slots" => pure TableKind.slots
    | "internal_methods" => pure TableKind.internalMethods
    | "abstract_methods" => pure TableKind.abstractMethods
    | "components" => pure TableKind.components
    | "properties" => pure TableKind.properties
    | "intrinsics" => pure TableKind.intrinsics
    | "conversion" => pure TableKind.conversion
    | "data" => pure TableKind.data
    | _ => pErr s!"unknown table kind `{ks}`"
  expectKw "thead"
  let thead ← parseBool
  let caption ← if ← eatKw "caption" then some <$> parseStrTok else pure none
  let schema ←
    if ← eatKw "schema" then
      expect .lParen
      let s ← parseStrTok
      expect .comma
      let b ← parseBool
      expect .rParen
      pure (some (s, b))
    else
      pure none
  expectKw "vars"
  let vars ← parseCommaList parseIdent
  expectKw "rows"
  expect .lBracket
  let mut rows : Array (List TableCell) := #[]
  while ← eatKw "row" do
    expect .lBracket
    let mut cells : Array TableCell := #[]
    while ← eatKw "cell" do
      let (rowspan, colspan) ←
        if ← eatKw "span" then
          expect .lParen
          let r ← parseNat
          expect .comma
          let c ← parseNat
          expect .rParen
          pure (r, c)
        else
          pure (1, 1)
      expect .lBrace
      let body ← parseCellBody
      expect .rBrace
      cells := cells.push { rowspan, colspan, body }
    expect .rBracket
    rows := rows.push cells.toList
  expect .rBracket
  expect .rBrace
  return { name, body := some { clause, idx, kind, thead, caption, schema, vars, rows := rows.toList } }

def parseRKey : P RKey := do
  if ← eatKw "str" then
    return .str (← parseStrTok)
  else
    expectKw "sym"
    return .sym (← parseStrTok)

def parseRVal : P RVal := do
  if ← eatKw "undefined" then return .undefined
  else if ← eatKw "null" then return .null
  else if ← eatKw "true" then return .bool true
  else if ← eatKw "false" then return .bool false
  else if let .str _ ← peek then return .str (← parseStrTok)
  else if ← eatKw "number" then return .number (← parseInt)
  else if ← eatKw "obj" then return .obj (← parseNat)
  else if ← eatKw "sym" then return .sym (← parseStrTok)
  else if ← eatKw "global_this" then return .globalThis
  else if ← eatKw "created" then return .created (← parseAlgRef)
  else pErr "expected RVal"

def parseRAttrs : P RAttrs := do
  expect .lBrace
  let wk ← parseIdent
  if wk != "w" then pErr "expected w:"
  expect .colon
  let w ← parseBool
  expect .comma
  let ek ← parseIdent
  if ek != "e" then pErr "expected e:"
  expect .colon
  let e ← parseBool
  expect .comma
  let ck ← parseIdent
  if ck != "c" then pErr "expected c:"
  expect .colon
  let c ← parseBool
  expect .rBrace
  return { w, e, c }

def parseOptNat : P (Option Nat) := do
  if ← eatKw "some" then
    return some (← parseNat)
  else
    expectKw "none"
    return none

def parseRProp : P RProp := do
  expectKw "prop"
  let key ← parseRKey
  expect .eq
  let val ←
    if ← eatKw "data" then
      expect .lParen
      let v ← parseRVal
      expect .rParen
      pure (.data v)
    else
      expectKw "accessor"
      expect .lParen
      let g ← parseOptNat
      expect .comma
      let s ← parseOptNat
      expect .rParen
      pure (.accessor g s)
  expectKw "attrs"
  let attrs ← parseRAttrs
  let clause ← parseClause
  let annexB ← eatKw "annexB"
  let opt ← eatKw "opt"
  let omittable ← eatKw "omittable"
  return { key, val, attrs, clause, annexB, opt, omittable }

def parseRObj : P RObj := do
  expectKw "obj"
  let idx ← parseNat
  let path ← parseStrTok
  let clause ← parseClause
  let annexB ← eatKw "annexB"
  let opt ← eatKw "opt"
  expect .lBrace
  expectKw "names"
  let names ← parseCommaList parseField
  expectKw "keys"
  let keys ← parseCommaList parseField
  expectKw "kind"
  let kind ←
    if ← eatKw "ordinary" then
      pure RKind.ordinary
    else
      expectKw "exotic"
      RKind.exotic <$> parseClause
  expectKw "proto"
  let proto ← parseOptNat
  expectKw "extensible"
  let extensible ← parseBool
  expectKw "slots"
  let slots ← parseCommaList do
    expect .lParen
    let f ← parseField
    expect .comma
    let v ← parseRVal
    expect .rParen
    return (f, v)
  let fn_ ←
    if ← eatKw "fn" then
      expect .lBrace
      expectKw "alg"
      let alg ←
        if ← eatKw "some" then
          some <$> parseAlgRef
        else
          expectKw "none"
          pure none
      let lk ← parseIdent
      if lk != "len" then pErr "expected len in fn"
      let len ← parseNat
      let nk ← parseIdent
      if nk != "name" then pErr "expected name in fn"
      let name ← parseRKey
      let pk ← parseIdent
      if pk != "pfx" then pErr "expected pfx in fn"
      let pfx ← if ← eatKw "some" then some <$> parseStrTok else do expectKw "none"; pure none
      let ck ← parseIdent
      if ck != "ctor" then pErr "expected ctor in fn"
      let ctor ← parseBool
      let ak ← parseIdent
      if ak != "async" then pErr "expected async in fn"
      let isAsync ← parseBool
      let lak ← parseIdent
      if lak != "len_attrs" then pErr "expected len_attrs in fn"
      let lenAttrs ← parseRAttrs
      let nak ← parseIdent
      if nak != "name_attrs" then pErr "expected name_attrs in fn"
      let nameAttrs ← parseRAttrs
      expect .rBrace
      pure (some ({ alg, len, name, pfx, ctor, isAsync, lenAttrs, nameAttrs } : RFn))
    else
      pure none
  expectKw "props"
  expect .lBracket
  let mut props : Array RProp := #[]
  while ← atKw "prop" do
    props := props.push (← parseRProp)
  expect .rBracket
  expect .rBrace
  return { idx, path, clause, annexB, opt, names, keys, kind, proto, extensible, slots, fn_, props := props.toList }

def parseClauseProps : P ClauseProps := do
  expectKw "clause_props"
  let clause ← parseClause
  expect .lBracket
  let mut props : Array RProp := #[]
  while ← atKw "prop" do
    props := props.push (← parseRProp)
  expect .rBracket
  return { clause, props := props.toList }

def parseGoalArgs : P (List ParamArg) := do
  if (← peek) != .lBracket then
    return []
  parseCommaList do
    let plus ←
      match ← peek with
      | .plus => let _ ← bump; pure true
      | .tilde => let _ ← bump; pure false
      | _ => pErr "expected + or ~ in goal arg"
    let param ← parseIdent
    return { param, plus }

def parseDecl : P Decl := do
  let .ident name false ← peek | pErr "expected declaration keyword"
  let _ ← bump
  match name with
  | "clause" =>
    let id ← parseClause
    let op ← if ← eatKw "op" then some <$> parseStrTok else pure none
    return .clause id op
  | "field" => return .field (← parseField)
  | "enum" => return .enum_ (← parseEnum)
  | "method" => return .method (← parseIdent)
  | "extern" =>
    expectKw "def"
    let pname ← parsePrim
    let (sig, meaning) ←
      if (← peek) == .lBrace then
        let _ ← bump
        expectKw "sig"
        let s ← parseStrTok
        expectKw "meaning"
        let m ← parseStrTok
        expect .rBrace
        pure (some s, some m)
      else
        pure (none, none)
    return .externDef pname sig meaning
  | "syntax" =>
    let sname ← parseIdent
    let def_ ←
      if ← eatKw "defined" then
        expect .lBrace
        if (← peek) == .rBrace then
          let _ ← bump
          pure (some ({ superSorts := [], record := false, test := .none } : SortDef))
        else
          expectKw "super"
          let superSorts ← parseCommaList parseIdent
          expectKw "record"
          let record ← parseBool
          expectKw "test"
          let test ← parseSortTest
          expect .rBrace
          pure (some ({ superSorts, record, test } : SortDef))
      else
        pure none
    return .syntax_ sname def_
  | "sdo" =>
    let sname ← parseIdent
    let (header, default) ←
      if (← peek) == .lBrace then
        let _ ← bump
        let h ← if ← eatKw "header" then some <$> parseSdoHeader else pure none
        let d ← if ← eatKw "default" then some <$> parseAlgRef else pure none
        expect .rBrace
        pure (h, d)
      else
        pure (none, none)
    return .sdo sname header default
  | "checked_jobs" => return .checkedJobs (← parseCommaList parseClause)
  | "sort_alias" =>
    let from_ ← parseStrTok
    expect .arrow
    let to ← parseIdent
    return .sortAlias from_ to
  | "grammar_alt" =>
    let .nt nt args ← peek | pErr "expected |NT| in grammar_alt"
    if !args.isEmpty then pErr "unexpected args on grammar_alt |NT|"
    let _ ← bump
    expect .eq
    let items ← parseCommaList do
      if ← eatKw "cp" then
        GrammarAltItem.cp <$> parseStrTok
      else
        GrammarAltItem.text <$> parseStrTok
    return .grammarAlt nt items
  | "clause_prods" =>
    let clause ← parseClause
    expect .eq
    let prods ← parseCommaList parseProd
    return .clauseProds clause prods
  | _ => pErr s!"unknown declaration keyword `{name}`"

def parseFile (relPath : String) (headerComment : Option String) : P SpecFile := do
  let grammarDecl ←
    if ← eatKw "grammar" then
      some <$> parseGrammarId
    else
      pure none
  let mut items : Array TopItem := #[]
  while (← peek) != .eof do
    let .ident name false ← peek | pErr "expected top-level declaration"
    match name with
    | "clause" | "field" | "enum" | "method" | "extern" | "syntax" | "sdo"
    | "checked_jobs" | "sort_alias" | "grammar_alt" | "clause_prods" =>
      items := items.push (.decl (← parseDecl))
    | "param" =>
      let _ ← bump
      items := items.push (.param (← parseIdent))
    | "nt" =>
      let _ ← bump
      items := items.push (.nt (← parseIdent))
    | "block" =>
      let _ ← bump
      let grammar ← parseGrammarId
      let clause ← parseClause
      let kind ←
        if ← eatKw "main" then
          pure BlockKind.main
        else if ← eatKw "supplemental" then
          let .nt nt args ← peek | pErr "expected |NT| in supplemental block"
          if !args.isEmpty then pErr "unexpected args on block |NT|"
          let _ ← bump
          pure (.supplemental nt)
        else
          expectKw "overlay"
          let section_ ← parseIdent
          let mode ← parseIdent
          let cond ← parseIdent
          pure (.overlay section_ mode cond)
      let rules ← parseCommaList do
        let .nt nt args ← peek | pErr "expected |NT| in block rules"
        if !args.isEmpty then pErr "unexpected args in block rule list"
        let _ ← bump
        return nt
      items := items.push (.block { grammar, clause, kind, rules })
    | "goal" =>
      let _ ← bump
      let .nt nt args ← peek | pErr "expected |NT| in goal"
      let _ ← bump
      let pargs ←
        if args.isEmpty then
          parseGoalArgs
        else
          pure (args.map fun a => { param := a.param, plus := a.sign == .plus })
      expectKw "src"
      let src ← parseIdent
      items := items.push (.goal { nt, args := pargs, src })
    | "cover" =>
      let _ ← bump
      let context ← parseProd
      expectKw "cover"
      let .nt cover args1 ← peek | pErr "expected |NT| in cover"
      if !args1.isEmpty then pErr "unexpected args in cover"
      let _ ← bump
      expectKw "refined"
      let .nt refined args2 ← peek | pErr "expected |NT| in refined"
      if !args2.isEmpty then pErr "unexpected args in refined"
      let _ ← bump
      items := items.push (.cover { context, cover, refined })
    | "semi" =>
      let _ ← bump
      let prod ← parseProd
      let pk ← parseIdent
      if pk != "pos" then pErr "expected pos in semi"
      let pos ← parseNat
      let kind ← parseIdent
      items := items.push (.semi { prod, pos, kind })
    | "rule" => items := items.push (.rule (← parseRule))
    | "early" => items := items.push (.early (← parseEarly))
    | "table" => items := items.push (.table (← parseTable))
    | "symbols" =>
      let _ ← bump
      let syms ← parseCommaList parseStrTok
      items := items.push (.symbols syms)
    | "obj" => items := items.push (.rObj (← parseRObj))
    | "clause_props" => items := items.push (.clauseProps (← parseClauseProps))
    | "def" => items := items.push (.def_ (← parseDef))
    | "sdo_row" => items := items.push (.sdoRow (← parseSdoRow))
    | _ => pErr s!"unexpected top-level item `{name}`"
  return { relPath, headerComment, grammarDecl, items := items.toList }

def parseStr (relPath : String) (src : String) : Except String SpecFile := do
  if SpecModel.Parse.startsWithSpecModule relPath src then
    return ← SpecModel.Parse.parseSpecFile relPath src
  let lexOut ←
    match lex src with
    | .ok r => .ok r
    | .error e => .error s!"{relPath}: {e}"
  match (parseFile relPath lexOut.headerComment).run' { toks := lexOut.tokens, pos := 0 } with
  | .ok sf => .ok sf
  | .error e => .error s!"{relPath}: {e}"

partial def collectSpectecPaths (dir : System.FilePath) (relPrefix : String)
    (acc : Array (String × System.FilePath)) : IO (Except String (Array (String × System.FilePath))) := do
  let entries : Except String (Array IO.FS.DirEntry) ←
    try
      .ok <$> dir.readDir
    catch e =>
      pure (.error s!"reading {dir}: {e}")
  match entries with
  | .error err => return .error err
  | .ok rd =>
    let mut out := acc
    for entry in rd do
      let p := entry.path
      let rel := if relPrefix.isEmpty then entry.fileName else relPrefix ++ "/" ++ entry.fileName
      if ← p.isDir then
        match ← collectSpectecPaths p rel out with
        | .ok next => out := next
        | .error err => return .error err
      else if p.extension == some "spectec" then
        out := out.push (rel, p)
    return .ok out

def loadSpecDir (dir : System.FilePath) : IO (Except String Spec) := do
  match ← collectSpectecPaths dir "" #[] with
  | .error e => return .error e
  | .ok paths =>
    let sorted := paths.qsort fun a b => a.1 < b.1
    let mut files : Array SpecFile := #[]
    for (rel, full) in sorted do
      let srcRes : Except String String ←
        try
          .ok <$> IO.FS.readFile full
        catch e =>
          pure (.error s!"reading {full}: {e}")
      match srcRes with
      | .error err => return .error err
      | .ok src =>
        match parseStr rel src with
        | .ok sf => files := files.push sf
        | .error err => return .error err
    return .ok { files := files.toList }

end Tools.SpecTec.Parse
