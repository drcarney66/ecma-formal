module

public import Tools.SpecTec.SpecModel.Ast

@[expose] public section

/-!
# Core AST types for the ECMA-262 SpecTec DSL
-/

namespace Tools.SpecTec

structure AlgRef where
  clause : String
  idx : Nat
  deriving Repr, BEq, DecidableEq, Ord, Hashable, Inhabited

structure ParamArg where
  param : String
  plus : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

inductive ParamSign where
  | plus
  | tilde
  | quest
  deriving Repr, BEq, DecidableEq, Inhabited

structure NtArg where
  param : String
  sign : ParamSign
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Sign where
  | none
  | plus
  | minus
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Numeral where
  | dec (n : UInt64)
  | hex (n : UInt64) (raw : String)
  | frac (whole : UInt64) (fracDigits : UInt64) (scale : UInt32)
  deriving Repr, BEq, Inhabited

inductive Mag where
  | num (n : Numeral)
  | inf
  deriving Repr, BEq, Inhabited

inductive Sub where
  | none
  | f
  | z
  deriving Repr, BEq, DecidableEq, Inhabited

inductive ValLit where
  | undefined
  | null
  | bool (b : Bool)
  | this
  | str (s : String)
  | nan (sub : Sub)
  | num (sign : Sign) (mag : Mag) (sub : Sub)
  | err (name : String)
  | bigN (n : Numeral)
  deriving Repr, BEq, Inhabited

inductive UnOp where
  | neg
  | not
  deriving Repr, BEq, DecidableEq, Inhabited

inductive BinOp where
  | add
  | sub
  | plus
  | mul
  | div
  | modulo
  | times
  | pow
  deriving Repr, BEq, DecidableEq, Inhabited

inductive RelOp where
  | lt
  | le
  | gt
  | ge
  | eq
  | ne
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Conj where
  | and
  | or
  deriving Repr, BEq, DecidableEq, Inhabited

inductive AltForm where
  | or
  | neither
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Callee where
  | alg (r : AlgRef)
  | prim (name : String)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive DataLit where
  | sort (name : String)
  | choice (idx : Nat)
  | absent
  deriving Repr, BEq, DecidableEq, Inhabited

mutual

inductive RecordFieldExpr where
  | mk (name : String) (val : Expr)

inductive RecordFieldTy where
  | mk (name : String) (ty : TyExpr)

inductive ConjPred where
  | mk (conj : Conj) (pred : Pred)

inductive Expr where
  | var (name : String)
  | bnd (name : String)
  | val (v : ValLit)
  | math (sign : Sign) (mag : Mag)
  | enum_ (name : String)
  | param (name : String)
  | intrinsic (name : String)
  | fieldName (name : String)
  | nt (name : String) (args : List ParamArg)
  | prod (prods : List String)
  | codeUnit (code : UInt64) (hex : String) (label : Option String)
  | codePoint (code : UInt64) (hex : String) (label : Option String)
  | code (text : String)
  | term (text : String)
  | call (callee : Callee) (args : List Expr)
  | callAt (alg : AlgRef) (args : List Expr)
  | sdo (name : String) (subj : Expr) (args : List Expr)
  | component (name : String) (subj : Expr)
  | field (obj : Expr) (name : String)
  | iMethod (obj : Expr) (name : String) (args : List Expr)
  | cMethod (obj : Expr) (name : String) (args : List Expr)
  | apply (fn : Expr) (args : List Expr)
  | index (arr : Expr) (idx : Expr)
  | q (e : Expr)
  | bang (e : Expr)
  | un (op : UnOp) (e : Expr)
  | bin (op : BinOp) (lhs : Expr) (rhs : Expr)
  | paren (e : Expr)
  | list (elems : List Expr)
  | record (sort : Option String) (fields : List RecordFieldExpr)
  | resumedWith (e : Expr)
  | thisNode
  | child (idx : Nat) (nt : String)
  | childOf (subj : Expr) (nt : String)
  | thisValue
  | newTarget
  | xref (clause : String)
  | closure (idx : Nat)
  | table (name : String)
  | definition (clause : String)
  | tableStep (table : String) (key : Expr)
  | data (d : DataLit)
  | ofCond (c : Cond)

inductive Pred where
  | isVal (neg : Bool) (neither : Bool) (vals : List Expr)
  | isTy (neg : Bool) (neither : Bool) (tys : List TyExpr)
  | call (callee : Callee) (args : List Expr) (neg : Bool)

inductive Cond where
  | preds (subj : Expr) (first : Pred) (rest : List ConjPred)
  | rel (op : RelOp) (lhs : Expr) (rhs : Expr)
  | and (cs : List Cond)
  | or (cs : List Cond)
  | paren (c : Cond)
  | alg (r : AlgRef)
  | expr (e : Expr)
  | pass (text : String)

inductive TyExpr where
  | sort (mods : List String) (sort : String)
  | listOf (inner : TyExpr)
  | seqOf (inner : TyExpr)
  | union (tys : List TyExpr)
  | completion (inner : Option TyExpr)
  | interval (base : TyExpr) (lo : Expr) (hi : Expr)
  | value (e : Expr)
  | var (name : String)
  | nt (name : String)
  | record (fields : List RecordFieldTy)
  | that (base : TyExpr) (first : Pred) (rest : List ConjPred)
  | pred (p : Pred)
  | butNot (base : TyExpr) (excl : TyExpr)
  | doc (text : String)

end

instance : Inhabited Expr := ⟨.thisNode⟩
instance : Inhabited Cond := ⟨.pass ""⟩
instance : Inhabited TyExpr := ⟨.doc ""⟩

inductive Place where
  | var (name : String)
  | field (obj : Expr) (name : String)
  | expr (e : Expr)

mutual

inductive Body where
  | inline (s : Stmt)
  | block (stmts : List Stmt)

inductive Arm where
  | mk (cond : Option Cond) (body : Body)

inductive Stmt where
  | let_ (x : String) (val : Expr)
  | set (place : Place) (val : Expr)
  | ret (val : Option Expr)
  | perform (e : Expr)
  | if_ (cond : Cond) (body : Body) (arms : List Arm) (elseArm : Option Arm)
  | ifElse (cond : Cond) (thenStmt : Stmt) (elseStmt : Stmt)
  | assert (cond : Cond)
  | assertAlways (cond : Cond)
  | assertIf (guard : Cond) (cond : Cond)
  | unreachable (code : UInt64)
  | throwVal (val : Expr)
  | note (text : String)
  | repeat_ (stmts : List Stmt)
  | repeatWhile (cond : Cond) (stmts : List Stmt)
  | repeatUntil (cond : Cond) (stmts : List Stmt)
  | forEach (x : String) (ty : Option TyExpr) (list : Expr) (rev : Bool) (body : Body)
  | forEachRec (fields : List String) (x : String) (list : Expr) (body : Body)
  | forRange (x : String) (lo : Expr) (loIncl : Bool) (hi : Expr) (hiIncl : Bool) (desc : Bool) (body : Body)
  | forKeys (x : String) (obj : Expr) (cond : Cond) (order : UInt64) (body : Body)
  | forIndex (x : String) (list : Expr) (body : Body)
  | forChildren (x : String) (body : Body)
  | forChildrenOf (x : String) (expr : Expr) (body : Body)
  | repeatN (count : Expr) (stmts : List Stmt)
  | suspend (ctx : Expr) (mode : UInt64)
  | push (ctx : Expr) (mode : UInt64)
  | remove (ctx : Expr) (mode : UInt64)
  | removeRestore (ctx : Expr) (restore : Expr)
  | resumeTop
  | resumeLet (ctx : Expr) (val : Expr) (x : String)
  | resume (ctx : Expr) (val : Expr)
  | setCodeState (ctx : Expr) (fn : Expr)
  | block (stmts : List Stmt)

end

instance : Inhabited Stmt := ⟨.resumeTop⟩
instance : Inhabited Body := ⟨.block []⟩

inductive AlgKind where
  | ao
  | sdo
  | builtin
  | internalMethod
  | concreteMethod
  | numericMethod
  | hostDefined
  | implDefined
  | untyped
  deriving Repr, BEq, DecidableEq, Inhabited

structure ParamDecl where
  x : String
  ty : Option TyExpr
  optional : Bool
  rest : Bool

structure Header where
  kind : AlgKind
  recv : Option (String × TyExpr)
  params : List ParamDecl
  ret : Option TyExpr

inductive CloKind where
  | abstract
  | job
  | matcher
  | matcherContinuation
  | readModifyWrite
  deriving Repr, BEq, DecidableEq, Inhabited

structure CloLit where
  kind : CloKind
  atomic : Bool
  params : Option (List String)
  captures : List String
  frame : Option (String × String × String)
  body : List Stmt

structure AlgDef where
  id : AlgRef
  name : String
  header : Header
  vars : List String
  body : List Stmt
  closures : List CloLit

inductive RowForm where
  | alg
  | equation
  deriving Repr, BEq, DecidableEq, Inhabited

structure SdoRowDef where
  id : AlgRef
  sdo : String
  form : RowForm
  annex : Bool
  prods : List String
  keys : List String
  vars : List String
  steps : List Stmt
  closures : List CloLit

inductive SortTestArg where
  | subject
  | enum_ (name : String)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive SortTest where
  | none
  | alg (r : AlgRef)
  | prim (name : String) (args : List SortTestArg) (neg : Bool)
  deriving Repr, BEq, DecidableEq, Inhabited

structure SortDef where
  superSorts : List String
  record : Bool
  test : SortTest

inductive GrammarAltItem where
  | text (s : String)
  | cp (s : String)
  deriving Repr, BEq, DecidableEq, Inhabited

structure HeaderSlot where
  slot : Nat
  ty : Option TyExpr
  optional : Bool
  rest : Bool

structure SdoHeader where
  kind : AlgKind
  recv : Option (Nat × TyExpr)
  params : List HeaderSlot
  ret : Option TyExpr

inductive Decl where
  | clause (id : String) (op : Option String)
  | field (name : String)
  | enum_ (name : String)
  | method (name : String)
  | externDef (name : String) (sig : Option String) (meaning : Option String)
  | syntax_ (name : String) (def_ : Option SortDef)
  | sdo (name : String) (header : Option SdoHeader) (default : Option AlgRef)
  | checkedJobs (clauses : List String)
  | sortAlias (from_ : String) (to : String)
  | grammarAlt (nt : String) (items : List GrammarAltItem)
  | clauseProds (clause : String) (prods : List String)

inductive GrammarId where
  | numericString
  | lexical
  | syntactic
  | regExp
  | annexB
  | json
  deriving Repr, BEq, DecidableEq, Ord, Hashable, Inhabited

def GrammarId.asStr : GrammarId → String
  | .numericString => "numericString"
  | .lexical => "lexical"
  | .syntactic => "syntactic"
  | .regExp => "regExp"
  | .annexB => "annexB"
  | .json => "json"

def GrammarId.leanTitle : GrammarId → String
  | .numericString => "NumericString"
  | .lexical => "Lexical"
  | .syntactic => "Syntactic"
  | .regExp => "RegExp"
  | .annexB => "AnnexB"
  | .json => "JSON"

def GrammarId.parse (s : String) : Except String GrammarId :=
  match s with
  | "numericString" => .ok .numericString
  | "lexical" => .ok .lexical
  | "syntactic" => .ok .syntactic
  | "regExp" => .ok .regExp
  | "annexB" => .ok .annexB
  | "json" => .ok .json
  | _ => .error s!"unknown grammar id `{s}`"

inductive Terminal where
  | text (text : String) (alt : Bool)
  | cp (hex : String)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive GrammarSym where
  | t (term : Terminal)
  | nt (name : String) (args : List NtArg)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive LookItem where
  | t (term : Terminal)
  | noLT
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Lookahead where
  | eq (items : List LookItem)
  | ne (items : List LookItem)
  | mem (seqs : List (List LookItem))
  | notMem (seqs : List (List LookItem))
  | notMemNt (nt : String)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Exclusion where
  | sym (s : GrammarSym)
  | oneOf (syms : List GrammarSym) (orSep : Bool)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive GrammarItem where
  | sym (s : GrammarSym) (opt : Bool)
  | lookahead (l : Lookahead)
  | noLT
  | empty
  | butNot (base : GrammarSym) (excl : Exclusion)
  | onlyIf (text : String)
  | phrase (text : String)
  deriving Repr, BEq, DecidableEq, Inhabited

structure Alt where
  guard : List ParamArg
  rhs : List GrammarItem
  label : Option String
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Colons where
  | one
  | two
  | three
  deriving Repr, BEq, DecidableEq, Inhabited

inductive RuleBody where
  | alts (alts : List Alt)
  | oneOf (rows : List (List Terminal))
  deriving Repr, BEq, DecidableEq, Inhabited

structure Rule where
  grammar : GrammarId
  lhs : String
  params : List String
  colons : Colons
  body : RuleBody
  deriving Repr, BEq, DecidableEq, Inhabited

inductive BlockKind where
  | main
  | supplemental (nt : String)
  | overlay (section_ : String) (mode : String) (cond : String)
  deriving Repr, BEq, DecidableEq, Inhabited

structure BlockDef where
  grammar : GrammarId
  clause : String
  kind : BlockKind
  rules : List String
  deriving Repr, BEq, DecidableEq, Inhabited

structure GoalDef where
  nt : String
  args : List ParamArg
  src : String
  deriving Repr, BEq, DecidableEq, Inhabited

structure CoverDef where
  context : String
  cover : String
  refined : String
  deriving Repr, BEq, DecidableEq, Inhabited

structure SemiDef where
  prod : String
  pos : Nat
  kind : String
  deriving Repr, BEq, DecidableEq, Inhabited

inductive UnlessForm where
  | plain
  | comma
  | optional
  deriving Repr, BEq, DecidableEq, Inhabited

inductive EarlySent where
  | syntaxError (early : Bool) (cond : Cond) (unless_ : Option (UnlessForm × Cond))
  | syntaxErrorIns (cond1 : Cond) (cond2 : Cond)
  | mustCover (expr : Expr) (ty : TyExpr)
  | rulesApplied (prods : List String) (clause : String)
  | ifInline (cond : Cond) (inner : EarlySent)
  | info (stmt : Stmt)
  | notApplied (cond : Cond) (stmt : Stmt)
  | forEachIn (x : String) (ty : TyExpr) (list : Expr) (cond : Cond) (stmt : Stmt)
  | stmt (s : Stmt)

structure EarlyRow where
  id : AlgRef
  sdo : String
  modifies : Bool
  prods : List String
  keys : List String
  vars : List String
  sentences : List EarlySent

inductive TTy where
  | ty (t : TyExpr)
  | records (fields : List RecordFieldTy)

inductive SigKind where
  | field
  | method
  deriving Repr, BEq, DecidableEq, Inhabited

structure SigParam where
  x : String
  ty : TTy
  optional : Bool

structure Sig where
  kind : SigKind
  name : String
  params : List SigParam
  ret : TTy

inductive CellBody where
  | field (name : String)
  | ty (t : TTy)
  | sig (s : Sig)
  | stmt (st : Stmt)
  | alg (r : AlgRef)
  | expr (e : Expr)
  | op (clause : String)
  | component (name : String)
  | name (n : String)
  | lines (items : List CellBody)
  | dfn (inner : CellBody)
  | code (inner : CellBody)
  | link (href : String) (inner : CellBody)
  | raw (text : String)
  | text (text : String)

structure TableCell where
  rowspan : Nat
  colspan : Nat
  body : CellBody

inductive TableKind where
  | fields
  | slots
  | internalMethods
  | abstractMethods
  | components
  | properties
  | intrinsics
  | conversion
  | data
  deriving Repr, BEq, DecidableEq, Inhabited

structure TableBody where
  clause : String
  idx : Nat
  kind : TableKind
  thead : Bool
  caption : Option String
  schema : Option (String × Bool)
  vars : List String
  rows : List (List TableCell)

structure TableDef where
  name : String
  body : Option TableBody

inductive RKey where
  | str (s : String)
  | sym (s : String)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive RVal where
  | undefined
  | null
  | bool (b : Bool)
  | str (s : String)
  | number (bits : UInt64)
  | obj (idx : Nat)
  | sym (name : String)
  | globalThis
  | created (alg : AlgRef)
  deriving Repr, BEq, DecidableEq, Inhabited

structure RAttrs where
  w : Bool
  e : Bool
  c : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

inductive RPVal where
  | data (v : RVal)
  | accessor (get : Option Nat) (set : Option Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

structure RProp where
  key : RKey
  val : RPVal
  attrs : RAttrs
  clause : String
  annexB : Bool
  opt : Bool
  omittable : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

inductive RKind where
  | ordinary
  | exotic (clause : String)
  deriving Repr, BEq, DecidableEq, Inhabited

structure RFn where
  alg : Option AlgRef
  len : Nat
  name : RKey
  pfx : Option String
  ctor : Bool
  isAsync : Bool
  lenAttrs : RAttrs
  nameAttrs : RAttrs
  deriving Repr, BEq, DecidableEq, Inhabited

structure RObj where
  idx : Nat
  path : String
  clause : String
  annexB : Bool
  opt : Bool
  names : List String
  keys : List String
  kind : RKind
  proto : Option Nat
  extensible : Bool
  slots : List (String × RVal)
  fn_ : Option RFn
  props : List RProp

structure ClauseProps where
  clause : String
  props : List RProp

inductive TopItem where
  | decl (d : Decl)
  | param (name : String)
  | nt (name : String)
  | block (b : BlockDef)
  | goal (g : GoalDef)
  | cover (c : CoverDef)
  | semi (s : SemiDef)
  | rule (r : Rule)
  | early (e : EarlyRow)
  | table (t : TableDef)
  | symbols (syms : List String)
  | rObj (o : RObj)
  | clauseProps (cp : ClauseProps)
  | def_ (a : AlgDef)
  | sdoRow (r : SdoRowDef)
  | specModule (m : SpecModel.SpecModule)

structure SpecFile where
  relPath : String
  headerComment : Option String
  grammarDecl : Option GrammarId
  items : List TopItem

structure Spec where
  files : List SpecFile := []
  deriving Inhabited

end Tools.SpecTec
