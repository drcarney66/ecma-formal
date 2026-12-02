module

@[expose] public section

/-!
# Structured AST for SpecTec prose specification modules (`spec/spectec/prose/`)
-/

namespace Tools.SpecTec.SpecModel

inductive MRelBoundOp where
  | lt
  | le
  deriving Repr, BEq, DecidableEq, Inhabited

inductive MLit where
  | int (n : UInt64)
  | hex (s : String)
  | str (s : String)
  | char (c : Char)
  | bool (b : Bool)
  | unit
  deriving Repr, BEq, Inhabited

inductive MUnOp where
  | neg
  | boolNot
  | propNot
  | bind
  deriving Repr, BEq, DecidableEq, Inhabited

inductive MBinOp where
  | pow
  | mul
  | div
  | mod
  | add
  | sub
  | append
  | cons
  | times
  | sum
  | boolEq
  | boolNe
  | lt
  | le
  | gt
  | ge
  | eq
  | ne
  | mem
  | notMem
  | boolAnd
  | boolOr
  | and
  | or
  | iff
  deriving Repr, BEq, DecidableEq, Inhabited

inductive MQuant where
  | forall_
  | exists_
  deriving Repr, BEq, DecidableEq, Inhabited

inductive MPat where
  | wild
  | dots
  | var (name : String)
  | lit (l : MLit)
  | tag (name : String) (args : List MPat)
  | ctor (name : String) (args : List MPat)
  | tuple (pats : List MPat)
  | anonCtor (pats : List MPat)
  | list (pats : List MPat)
  | cons (hd : MPat) (tl : MPat)
  | addNat (name : String) (n : UInt64)
  | or (pats : List MPat)
  | as_ (name : String) (pat : MPat)
  deriving Repr, BEq, Inhabited

mutual

inductive MBinder where
  | explicit (names : List String) (ty : Option MExpr)
  | implicit (names : List String) (ty : Option MExpr)
  | bare (name : String)
  | mem (name : String) (coll : MExpr)
  | rel (name : String) (op : MRelBoundOp) (bound : MExpr)

inductive MArg where
  | pos (e : MExpr)
  | named (name : String) (e : MExpr)

inductive MFunParam where
  | pat (p : MPat)
  | explicit (names : List String) (ty : MExpr)
  | implicit (names : List String) (ty : Option MExpr)

inductive MDoStmt where
  | letBind (pat : MPat) (ty : Option MExpr) (val : MExpr)
  | letPure (pat : MPat) (ty : Option MExpr) (val : MExpr)
  | ret (e : MExpr)
  | if_ (cond : MExpr) (thenBranch : List MDoStmt) (elseBranch : Option (List MDoStmt))
  | expr (e : MExpr)

inductive MMatchArm where
  | mk (alts : List (List MPat)) (rhs : MExpr)

inductive MStructFieldInit where
  | mk (name : String) (val : Option MExpr)

inductive MExpr where
  | ident (name : String)
  | tag (name : String)
  | lit (l : MLit)
  | proj (base : MExpr) (field : String)
  | call (fn : MExpr) (args : List MArg)
  | index (arr : MExpr) (idx : MExpr)
  | indexOpt (arr : MExpr) (idx : MExpr)
  | list (elems : List MExpr)
  | tuple (elems : List MExpr)
  | anonCtor (elems : List MExpr)
  | structLit (base : Option MExpr) (fields : List MStructFieldInit)
  | unOp (op : MUnOp) (e : MExpr)
  | binOp (op : MBinOp) (lhs : MExpr) (rhs : MExpr)
  | arrow (binder : Option MBinder) (dom : Option MExpr) (cod : MExpr)
  | quant (q : MQuant) (binders : List MBinder) (body : MExpr)
  | fun_ (params : List MFunParam) (body : MExpr)
  | funCases (arms : List MMatchArm)
  | let_ (pat : MPat) (binders : List MBinder) (ty : Option MExpr) (val : MExpr) (body : MExpr)
  | if_ (cond : MExpr) (then_ : MExpr) (else_ : MExpr)
  | match_ (scruts : List MExpr) (arms : List MMatchArm)
  | matches_ (scrut : MExpr) (pat : MPat)
  | do_ (stmts : List MDoStmt)
  | ascribe (e : MExpr) (ty : MExpr)

end

instance : Inhabited MExpr := ⟨.lit .unit⟩

structure MVariantCase where
  doc : Option String
  name : String
  binders : List MBinder

structure MRecordField where
  doc : Option String
  name : String
  binders : List MBinder
  ty : MExpr
  default : Option MExpr

inductive MSyntaxBody where
  | variant (cases : List MVariantCase)
  | record (fields : List MRecordField)
  | alias (ty : MExpr)

structure MSyntax where
  doc : Option String
  name : String
  binders : List MBinder
  body : MSyntaxBody
  deriving_ : List String
  defaultInhabited : Option (MExpr × MExpr)

structure MRelRule where
  doc : Option String
  name : String
  binders : List MBinder
  conclusion : MExpr
  premises : List MExpr

structure MRel where
  doc : Option String
  name : String
  binders : List MBinder
  sig : MExpr
  rules : List MRelRule

structure MLaw where
  doc : Option String
  name : String
  prop : MExpr

structure MLaws where
  doc : Option String
  name : String
  binders : List MBinder
  extends_ : List MExpr
  laws : List MLaw

inductive MStructDefField where
  | val (name : String) (binders : List MBinder) (val : MExpr)
  | clauses (name : String) (arms : List MMatchArm)

inductive MDefBody where
  | expr (e : MExpr)
  | clauses (arms : List MMatchArm)
  | struct_ (fields : List MStructDefField)

inductive MDef where
  | mk (doc : Option String) (inline : Bool) (name : String) (binders : List MBinder)
       (ty : Option MExpr) (body : MDefBody) (whereDefs : List MDef)

inductive MItem where
  | modDoc (doc : String)
  | namespace_ (name : String) (items : List MItem)
  | section_ (name : Option String) (items : List MItem)
  | mutual_ (items : List MItem)
  | open_ (names : List String)
  | var_ (binders : List MBinder)
  | syntax_ (s : MSyntax)
  | relation_ (r : MRel)
  | laws (l : MLaws)
  | def_ (d : MDef)

structure SpecModule where
  targetModule : String
  imports : List String
  items : List MItem

end Tools.SpecTec.SpecModel
