module

public import Ecma.Notation.Syntax

@[expose] public section

/-!
# Abstract value domain for specification type checking

`ATy` models sets of specification runtime values (`Ecma.Val`) across all §6.1 language types,
§6.2 specification types, Completion Records, Parse Nodes, Lists, Records, Data Blocks, CharSets,
Abstract Closures, and editorial meta-values, with sub-sort refinements for Numbers, mathematical
values, Booleans, enums, Object sorts, Record sorts, and Parse Node nonterminals.
-/

namespace Tools.Typecheck

open Ecma

namespace NumFlags
  def none         : UInt8 := 0
  def posZero      : UInt8 := 1
  def negZero      : UInt8 := 2
  def finiteInt    : UInt8 := 4
  def finiteNonInt : UInt8 := 8
  def posInf       : UInt8 := 16
  def negInf       : UInt8 := 32
  def nan          : UInt8 := 64
  def zero         : UInt8 := posZero ||| negZero
  def integral     : UInt8 := posZero ||| negZero ||| finiteInt
  def finite       : UInt8 := integral ||| finiteNonInt
  def inf          : UInt8 := posInf ||| negInf
  def all          : UInt8 := finite ||| inf ||| nan
end NumFlags

namespace MathFlags
  def none    : UInt8 := 0
  def zero    : UInt8 := 1
  def posInt  : UInt8 := 2
  def negInt  : UInt8 := 4
  def nonInt  : UInt8 := 8
  def posInf  : UInt8 := 16
  def negInf  : UInt8 := 32
  def nonNegInt : UInt8 := zero ||| posInt
  def int     : UInt8 := zero ||| posInt ||| negInt
  def real    : UInt8 := int ||| nonInt
  def inf     : UInt8 := posInf ||| negInf
  def xmath   : UInt8 := real ||| inf
end MathFlags

namespace BoolFlags
  def none  : UInt8 := 0
  def t     : UInt8 := 1
  def f     : UInt8 := 2
  def any   : UInt8 := 3
end BoolFlags

namespace BlockFlags
  def none   : UInt8 := 0
  def plain  : UInt8 := 1
  def shared : UInt8 := 2
  def any    : UInt8 := 3
end BlockFlags

namespace AbruptFlags
  def none      : UInt8 := 0
  def throw_    : UInt8 := 1
  def return_   : UInt8 := 2
  def break_    : UInt8 := 4
  def continue_ : UInt8 := 8
  def all       : UInt8 := 15
end AbruptFlags

namespace CloFlags
  def none        : UInt8 := 0
  def abstract    : UInt8 := 1
  def job         : UInt8 := 2
  def matcher     : UInt8 := 4
  def matcherCont : UInt8 := 8
  def rmw         : UInt8 := 16
  def all         : UInt8 := 31

  def ofKind : CloKind → UInt8
    | .abstract => abstract
    | .job => job
    | .matcher => matcher
    | .matcherContinuation => matcherCont
    | .readModifyWrite => rmw
end CloFlags

namespace MetaFlags
  def none   : UInt16 := 0
  def alg    : UInt16 := 1
  def field  : UInt16 := 2
  def nt     : UInt16 := 4
  def param  : UInt16 := 8
  def prod   : UInt16 := 16
  def sort   : UInt16 := 32
  def choice : UInt16 := 64
  def clause : UInt16 := 128
  def table  : UInt16 := 256
  def term   : UInt16 := 512
  def ty     : UInt16 := 1024
  def cond   : UInt16 := 2048
  def tuple  : UInt16 := 4096
  def all    : UInt16 := 8191
end MetaFlags

/-- Sorted deduplicated `Nat` sets for `EnumId`, `SortId`, `FieldId`, `NtId`. -/
def setInsert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x == y then y :: ys else if x < y then x :: y :: ys else y :: setInsert x ys

def setUnion : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x == y then x :: setUnion xs ys
    else if x < y then x :: setUnion xs (y :: ys)
    else y :: setUnion (x :: xs) ys

def setInter : List Nat → List Nat → List Nat
  | [], _ | _, [] => []
  | x :: xs, y :: ys =>
    if x == y then x :: setInter xs ys
    else if x < y then setInter xs (y :: ys)
    else setInter (x :: xs) ys

def setDiff : List Nat → List Nat → List Nat
  | [], _ => []
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x == y then setDiff xs ys
    else if x < y then x :: setDiff xs (y :: ys)
    else setDiff (x :: xs) ys

def setSub : List Nat → List Nat → Bool
  | [], _ => true
  | _, [] => false
  | x :: xs, y :: ys =>
    if x == y then setSub xs ys
    else if x < y then false
    else setSub (x :: xs) ys

def ofNatList (xs : List Nat) : List Nat :=
  xs.foldl (fun acc x => setInsert x acc) []

inductive EnumDom where
  | set (es : List EnumId)
  | all
  deriving BEq, Inhabited

namespace EnumDom
  def empty : EnumDom := .set []

  def isEmpty : EnumDom → Bool
    | .set [] => true
    | _ => false

  def union : EnumDom → EnumDom → EnumDom
    | .all, _ | _, .all => .all
    | .set a, .set b => .set (setUnion a b)

  def inter : EnumDom → EnumDom → EnumDom
    | .all, x | x, .all => x
    | .set a, .set b => .set (setInter a b)

  def diff : EnumDom → EnumDom → EnumDom
    | _, .all => .set []
    | .all, .set _ => .all
    | .set a, .set b => .set (setDiff a b)

  def sub : EnumDom → EnumDom → Bool
    | _, .all => true
    | .all, .set _ => false
    | .set a, .set b => setSub a b

  def contains (e : EnumId) : EnumDom → Bool
    | .all => true
    | .set es => es.contains e
end EnumDom

inductive ObjDom where
  | none
  | sorts (ss : List SortId)
  | any
  deriving BEq, Inhabited

namespace ObjDom
  def isEmpty : ObjDom → Bool
    | .none => true
    | .sorts [] => true
    | _ => false
end ObjDom

inductive NodeDom where
  | none
  | nts (ns : List NtId)
  | any
  deriving BEq, Inhabited

namespace NodeDom
  def isEmpty : NodeDom → Bool
    | .none => true
    | .nts [] => true
    | _ => false

  def union : NodeDom → NodeDom → NodeDom
    | .none, x | x, .none => x
    | .any, _ | _, .any => .any
    | .nts a, .nts b => .nts (setUnion a b)

  def inter : NodeDom → NodeDom → NodeDom
    | .none, _ | _, .none => .none
    | .any, x | x, .any => x
    | .nts a, .nts b =>
      let r := setInter a b
      if r.isEmpty then .none else .nts r

  def diff : NodeDom → NodeDom → NodeDom
    | .none, _ => .none
    | _, .any => .none
    | x, .none => x
    | .any, _ => .any
    | .nts a, .nts b =>
      let r := setDiff a b
      if r.isEmpty then .none else .nts r

  def sub : NodeDom → NodeDom → Bool
    | .none, _ | .nts [], _ => true
    | _, .any => true
    | .any, _ => false
    | .nts _, .none => false
    | .nts a, .nts b => setSub a b
end NodeDom

/-- Primitive scalar flags packed into a single non-recursive record. -/
structure ScalarFlags where
  isTop   : Bool := false
  unbound : Bool := false
  absent  : Bool := false
  missing : Bool := false
  undef   : Bool := false
  null_   : Bool := false
  bools   : UInt8 := 0
  str     : Bool := false
  sym     : Bool := false
  nums    : UInt8 := 0
  big     : Bool := false
  maths   : UInt8 := 0
  blocks  : UInt8 := 0
  charSet : Bool := false
  leafNode : Bool := false
  closures : UInt8 := 0
  abrupt  : UInt8 := 0
  metas   : UInt16 := 0
  anyRec  : Bool := false
  deriving BEq, Inhabited

namespace ScalarFlags
  def isEmpty (f : ScalarFlags) : Bool :=
    !f.isTop && !f.unbound && !f.absent && !f.missing && !f.undef && !f.null_ &&
    f.bools == 0 && !f.str && !f.sym && f.nums == 0 && !f.big && f.maths == 0 &&
    f.blocks == 0 && !f.charSet && !f.leafNode && f.closures == 0 &&
    f.abrupt == 0 && f.metas == 0 && !f.anyRec

  def union (a b : ScalarFlags) : ScalarFlags where
    isTop    := a.isTop || b.isTop
    unbound  := a.unbound || b.unbound
    absent   := a.absent || b.absent
    missing  := a.missing || b.missing
    undef    := a.undef || b.undef
    null_    := a.null_ || b.null_
    bools    := a.bools ||| b.bools
    str      := a.str || b.str
    sym      := a.sym || b.sym
    nums     := a.nums ||| b.nums
    big      := a.big || b.big
    maths    := a.maths ||| b.maths
    blocks   := a.blocks ||| b.blocks
    charSet  := a.charSet || b.charSet
    leafNode := a.leafNode || b.leafNode
    closures := a.closures ||| b.closures
    abrupt   := a.abrupt ||| b.abrupt
    metas    := a.metas ||| b.metas
    anyRec   := a.anyRec || b.anyRec

  def inter (a b : ScalarFlags) : ScalarFlags where
    isTop    := a.isTop && b.isTop
    unbound  := a.unbound && b.unbound
    absent   := a.absent && b.absent
    missing  := a.missing && b.missing
    undef    := a.undef && b.undef
    null_    := a.null_ && b.null_
    bools    := a.bools &&& b.bools
    str      := a.str && b.str
    sym      := a.sym && b.sym
    nums     := a.nums &&& b.nums
    big      := a.big && b.big
    maths    := a.maths &&& b.maths
    blocks   := a.blocks &&& b.blocks
    charSet  := a.charSet && b.charSet
    leafNode := a.leafNode && b.leafNode
    closures := a.closures &&& b.closures
    abrupt   := a.abrupt &&& b.abrupt
    metas    := a.metas &&& b.metas
    anyRec   := a.anyRec && b.anyRec

  def diff (a b : ScalarFlags) : ScalarFlags where
    isTop    := a.isTop && !b.isTop
    unbound  := a.unbound && !b.unbound
    absent   := a.absent && !b.absent
    missing  := a.missing && !b.missing
    undef    := a.undef && !b.undef
    null_    := a.null_ && !b.null_
    bools    := a.bools &&& (b.bools ^^^ 0xFF)
    str      := a.str && !b.str
    sym      := a.sym && !b.sym
    nums     := a.nums &&& (b.nums ^^^ 0xFF)
    big      := a.big && !b.big
    maths    := a.maths &&& (b.maths ^^^ 0xFF)
    blocks   := a.blocks &&& (b.blocks ^^^ 0xFF)
    charSet  := a.charSet && !b.charSet
    leafNode := a.leafNode && !b.leafNode
    closures := a.closures &&& (b.closures ^^^ 0xFF)
    abrupt   := a.abrupt &&& (b.abrupt ^^^ 0xFF)
    metas    := a.metas &&& (b.metas ^^^ 0xFFFF)
    anyRec   := a.anyRec && !b.anyRec

  def sub (a b : ScalarFlags) : Bool :=
    (!a.unbound || b.unbound) &&
    (!a.absent || b.absent) &&
    (!a.missing || b.missing) &&
    (!a.undef || b.undef) &&
    (!a.null_ || b.null_) &&
    (a.bools &&& b.bools) == a.bools &&
    (!a.str || b.str) &&
    (!a.sym || b.sym) &&
    (a.nums &&& b.nums) == a.nums &&
    (!a.big || b.big) &&
    (a.maths &&& b.maths) == a.maths &&
    (a.blocks &&& b.blocks) == a.blocks &&
    (!a.charSet || b.charSet) &&
    (!a.leafNode || b.leafNode) &&
    (a.closures &&& b.closures) == a.closures &&
    (a.abrupt &&& b.abrupt) == a.abrupt &&
    (a.metas &&& b.metas) == a.metas &&
    (!a.anyRec || b.anyRec)
end ScalarFlags

/-- Abstract specification type lattice element. -/
inductive ATy where
  | mk
    (sc : ScalarFlags)
    (enums : EnumDom)
    (objs : ObjDom)
    (objSlots : List FieldId)
    (recSorts : List SortId)
    (anonFields : List (FieldId × ATy))
    (hasAnonRec : Bool)
    (listElem : Option ATy)
    (nodes : NodeDom)
    (compNormal : Option ATy)

namespace ATy

def bot : ATy := .mk {} .empty .none [] [] [] false none .none none

def top : ATy := .mk { isTop := true } .empty .none [] [] [] false none .none none

instance : Inhabited ATy := ⟨bot⟩

def sc : ATy → ScalarFlags | .mk s .. => s
def enums : ATy → EnumDom | .mk _ e .. => e
def objs : ATy → ObjDom | .mk _ _ o .. => o
def objSlots : ATy → List FieldId | .mk _ _ _ sl .. => sl
def recSorts : ATy → List SortId | .mk _ _ _ _ rs .. => rs
def anonFields : ATy → List (FieldId × ATy) | .mk _ _ _ _ _ af .. => af
def hasAnonRec : ATy → Bool | .mk _ _ _ _ _ _ ha .. => ha
def listElem : ATy → Option ATy | .mk _ _ _ _ _ _ _ le .. => le
def nodes : ATy → NodeDom | .mk _ _ _ _ _ _ _ _ nd _ => nd
def compNormal : ATy → Option ATy | .mk _ _ _ _ _ _ _ _ _ cn => cn

def isTop (t : ATy) : Bool := t.sc.isTop

def isBot : ATy → Bool
  | .mk sc en ob _ rs _ ha le nd cn =>
    sc.isEmpty && en.isEmpty && ob.isEmpty && rs.isEmpty && !ha &&
    le.isNone && nd.isEmpty && cn.isNone

partial def beq (a b : ATy) : Bool :=
  match a, b with
  | .mk s1 e1 o1 sl1 r1 af1 ha1 l1 n1 c1, .mk s2 e2 o2 sl2 r2 af2 ha2 l2 n2 c2 =>
    if s1.isTop && s2.isTop then true
    else
      s1 == s2 && e1 == e2 && o1 == o2 && sl1 == sl2 && r1 == r2 && ha1 == ha2 && n1 == n2 &&
      af1.length == af2.length &&
      (af1.zip af2).all (fun ((f1, t1), (f2, t2)) => f1 == f2 && beq t1 t2) &&
      (match l1, l2 with
       | none, none => true
       | some x, some y => beq x y
       | _, _ => false) &&
      (match c1, c2 with
       | none, none => true
       | some x, some y => beq x y
       | _, _ => false)

instance : BEq ATy := ⟨beq⟩

/-! Constructors for atomic and compound specification types. -/

def ofScalar (f : ScalarFlags) : ATy := .mk f .empty .none [] [] [] false none .none none

def unboundTy : ATy := ofScalar { unbound := true }
def absentTy  : ATy := ofScalar { absent := true }
def missingTy : ATy := ofScalar { missing := true }
def undefTy   : ATy := ofScalar { undef := true }
def nullTy    : ATy := ofScalar { null_ := true }
def boolTy (flags : UInt8 := BoolFlags.any) : ATy := ofScalar { bools := flags }
def trueTy    : ATy := boolTy BoolFlags.t
def falseTy   : ATy := boolTy BoolFlags.f
def strTy     : ATy := ofScalar { str := true }
def symTy     : ATy := ofScalar { sym := true }
def numTy (flags : UInt8 := NumFlags.all) : ATy := ofScalar { nums := flags }
def integralNumTy : ATy := numTy NumFlags.integral
def finiteNumTy   : ATy := numTy NumFlags.finite
def nanTy     : ATy := numTy NumFlags.nan
def bigTy     : ATy := ofScalar { big := true }
def mathTy (flags : UInt8 := MathFlags.real) : ATy := ofScalar { maths := flags }
def xmathTy   : ATy := mathTy MathFlags.xmath
def intTy     : ATy := mathTy MathFlags.int
def nonNegIntTy : ATy := mathTy MathFlags.nonNegInt
def posIntTy  : ATy := mathTy MathFlags.posInt
def zeroMathTy : ATy := mathTy MathFlags.zero
def posInfMathTy : ATy := mathTy MathFlags.posInf
def negInfMathTy : ATy := mathTy MathFlags.negInf

def enumTy (e : EnumId) : ATy := .mk {} (.set [e]) .none [] [] [] false none .none none
def enumsTy (es : List EnumId) : ATy := .mk {} (.set (ofNatList es)) .none [] [] [] false none .none none
def unusedTy : ATy := enumTy Known.eUnused
def emptyEnumTy : ATy := enumTy Known.eEmpty

def anyObjTy : ATy := .mk {} .empty .any [] [] [] false none .none none
def objSortTy (s : SortId) : ATy := .mk {} .empty (.sorts [s]) [] [] [] false none .none none
def objSortsTy (ss : List SortId) : ATy :=
  if ss.isEmpty then bot else .mk {} .empty (.sorts (ofNatList ss)) [] [] [] false none .none none
def objWithSlotsTy (slots : List FieldId) : ATy :=
  .mk {} .empty .any (ofNatList slots) [] [] false none .none none

def anyRecTy : ATy := ofScalar { anyRec := true }
def recSortTy (s : SortId) : ATy := .mk {} .empty .none [] [s] [] false none .none none
def recSortsTy (ss : List SortId) : ATy :=
  if ss.isEmpty then bot else .mk {} .empty .none [] (ofNatList ss) [] false none .none none
def anonRecTy (fs : List (FieldId × ATy)) : ATy :=
  let sorted := fs.mergeSort fun a b => decide (a.1 ≤ b.1)
  .mk {} .empty .none [] [] sorted true none .none none

def listTy (elem : ATy) : ATy := .mk {} .empty .none [] [] [] false (some elem) .none none
def emptyListTy : ATy := listTy bot

def blockTy (flags : UInt8 := BlockFlags.plain) : ATy := ofScalar { blocks := flags }
def sharedBlockTy : ATy := blockTy BlockFlags.shared
def anyBlockTy : ATy := blockTy BlockFlags.any
def charSetTy : ATy := ofScalar { charSet := true }

def anyNodeTy : ATy := .mk { leafNode := true } .empty .none [] [] [] false none .any none
def nontermNodeTy : ATy := .mk {} .empty .none [] [] [] false none .any none
def ntNodeTy (n : NtId) : ATy := .mk {} .empty .none [] [] [] false none (.nts [n]) none
def ntsNodeTy (ns : List NtId) : ATy :=
  if ns.isEmpty then bot else .mk {} .empty .none [] [] [] false none (.nts (ofNatList ns)) none

def cloTy (flags : UInt8 := CloFlags.all) : ATy := ofScalar { closures := flags }
def metaTy (flags : UInt16) : ATy := ofScalar { metas := flags }

def normalCompTy (inner : ATy) : ATy := .mk {} .empty .none [] [] [] false none .none (some inner)
def abruptCompTy (flags : UInt8 := AbruptFlags.all) : ATy := ofScalar { abrupt := flags }
def throwCompTy : ATy := abruptCompTy AbruptFlags.throw_
def returnCompTy : ATy := abruptCompTy AbruptFlags.return_
def anyCompTy : ATy := .mk { abrupt := AbruptFlags.all } .empty .none [] [] [] false none .none (some top)

def propKeyTy : ATy := ofScalar { str := true, sym := true }
def langValTy : ATy :=
  .mk { undef := true, null_ := true, bools := BoolFlags.any, str := true, sym := true,
        nums := NumFlags.all, big := true } .empty .any [] [] [] false none .none none

/-- `Val.used`: `.missing` (unpassed built-in parameter) becomes `*undefined*` on read. -/
def asUsed (t : ATy) : ATy :=
  if !t.sc.missing then t
  else match t with
    | .mk s e o sl rs af ha le nd cn =>
      .mk { s with missing := false, undef := true } e o sl rs af ha le nd cn

/-- Whether `t` can be any Completion Record (`normal` or `abrupt` or `top`). -/
def mayBeComp (t : ATy) : Bool :=
  t.isTop || t.compNormal.isSome || t.sc.abrupt != 0

/-- Whether `t` can be a non-Completion value (`top` counts as possibly non-completion). -/
def mayBeNonComp (t : ATy) : Bool :=
  if t.isTop then true
  else
    let sNoAbrupt := { t.sc with abrupt := 0 }
    !sNoAbrupt.isEmpty || !t.enums.isEmpty || !t.objs.isEmpty || !t.recSorts.isEmpty ||
    t.hasAnonRec || t.listElem.isSome || !t.nodes.isEmpty

/-- Strip Completion Record components from `t`, leaving only plain values. -/
def nonCompPart : ATy → ATy
  | .mk s e o sl rs af ha le nd _ =>
    if s.isTop then top
    else .mk { s with abrupt := 0 } e o sl rs af ha le nd none

/-! Lattice join, meet, difference, and subtyping (depth-bounded at fuel `d` for finite height). -/

def clampDepth : Nat → ATy → ATy
  | 0, t => if t.isBot then bot else top
  | d + 1, .mk s e o sl rs af ha le nd cn =>
    if s.isTop then top
    else
      .mk s e o sl rs (af.map fun (f, u) => (f, clampDepth d u)) ha
        (le.map (clampDepth d)) nd (cn.map (clampDepth d))

mutual
def joinAnon (d : Nat) : List (FieldId × ATy) → List (FieldId × ATy) → List (FieldId × ATy)
  | [], _ | _, [] => []
  | (f1, t1) :: xs, (f2, t2) :: ys =>
    if f1 == f2 then (f1, joinFuel d t1 t2) :: joinAnon d xs ys
    else if f1 < f2 then joinAnon d xs ((f2, t2) :: ys)
    else joinAnon d ((f1, t1) :: xs) ys

def joinFuel : Nat → ATy → ATy → ATy
  | 0, a, b => if a.isBot then b else if b.isBot then a else top
  | d + 1, a, b =>
    if a.isBot then b
    else if b.isBot then a
    else if a.isTop || b.isTop then top
    else match a, b with
      | .mk s1 e1 o1 sl1 r1 af1 ha1 l1 n1 c1, .mk s2 e2 o2 sl2 r2 af2 ha2 l2 n2 c2 =>
        let o := match o1, o2 with
          | .none, x | x, .none => x
          | .any, _ | _, .any => .any
          | .sorts x, .sorts y => .sorts (setUnion x y)
        let sl := if o1.isEmpty then sl2 else if o2.isEmpty then sl1 else setInter sl1 sl2
        let af := if !ha1 then af2 else if !ha2 then af1 else joinAnon d af1 af2
        let le := match l1, l2 with
          | none, x | x, none => x
          | some x, some y => some (joinFuel d x y)
        let cn := match c1, c2 with
          | none, x | x, none => x
          | some x, some y => some (joinFuel d x y)
        .mk (ScalarFlags.union s1 s2) (EnumDom.union e1 e2) o sl (setUnion r1 r2) af (ha1 || ha2) le
          (NodeDom.union n1 n2) cn
end

def join (a b : ATy) : ATy := joinFuel 4 a b

def joinList (ts : List ATy) : ATy := ts.foldl join bot

/-- Subtype relation `a ⊑ b`, parameterized by subsort relation `subSort : SortId → SortId → Bool`. -/
def subWith (subSort : SortId → SortId → Bool) : Nat → ATy → ATy → Bool
  | _, a, b =>
    if a.isBot || b.isTop then true
    else if a.isTop then false
    else go 4 a b
where
  go : Nat → ATy → ATy → Bool
    | 0, a, b => a.isBot || b.isTop
    | d + 1, .mk s1 e1 o1 _ r1 af1 ha1 l1 n1 c1, .mk s2 e2 o2 sl2 r2 af2 ha2 l2 n2 c2 =>
      if b_isTop s2 then true
      else if s1.isTop then false
      else
        let scCompat :=
          let s1' := if s2.anyRec then { s1 with anyRec := false } else s1
          ScalarFlags.sub s1' s2
        let enumOk := EnumDom.sub e1 e2
        let objOk := match o1, o2 with
          | .none, _ | .sorts [], _ => true
          | _, .none => false
          | _, .any => sl2.isEmpty
          | .any, .sorts _ => false
          | .sorts xs, .sorts ys => sl2.isEmpty && xs.all fun x => ys.any (subSort x ·)
        let recSortsOk :=
          if s2.anyRec then true
          else r1.all fun x => r2.any (subSort x ·)
        let anonOk :=
          if !ha1 then true
          else if s2.anyRec then true
          else if !ha2 then false
          else af2.all fun (f, t2) => match af1.find? (·.1 == f) with
            | some (_, t1) => go d t1 t2
            | none => false
        let listOk := match l1, l2 with
          | none, _ => true
          | some _, none => false
          | some x, some y => go d x y
        let nodeOk := NodeDom.sub n1 n2
        let compOk := match c1, c2 with
          | none, _ => true
          | some _, none => false
          | some x, some y => go d x y
        scCompat && enumOk && objOk && recSortsOk && anonOk && listOk && nodeOk && compOk
  b_isTop (s : ScalarFlags) : Bool := s.isTop

/-- Whether `a` and `b` share at least one concrete runtime value (`a ⊓ b ≠ ⊥`). -/
def overlapsWith (subSort : SortId → SortId → Bool) : Nat → ATy → ATy → Bool
  | _, a, b =>
    if a.isBot || b.isBot then false
    else if a.isTop || b.isTop then true
    else go 4 a b
where
  sortsOverlap (xs ys : List SortId) : Bool :=
    xs.any fun x => ys.any fun y => subSort x y || subSort y x
  go : Nat → ATy → ATy → Bool
    | 0, a, b => !a.isBot && !b.isBot
    | d + 1, .mk s1 e1 o1 _ r1 _ ha1 l1 n1 c1, .mk s2 e2 o2 _ r2 _ ha2 l2 n2 c2 =>
      if s1.isTop || s2.isTop then true
      else
        let scInter := ScalarFlags.inter s1 s2
        let scHit := !scInter.isEmpty
        let enumHit := !(EnumDom.inter e1 e2).isEmpty
        let objHit := match o1, o2 with
          | .none, _ | _, .none | .sorts [], _ | _, .sorts [] => false
          | .any, _ | _, .any => true
          | .sorts xs, .sorts ys => sortsOverlap xs ys
        let recHit :=
          (s1.anyRec && (!r2.isEmpty || ha2 || s2.anyRec)) ||
          (s2.anyRec && (!r1.isEmpty || ha1 || s1.anyRec)) ||
          (ha1 && ha2) ||
          sortsOverlap r1 r2 ||
          (ha1 && !r2.isEmpty) || (ha2 && !r1.isEmpty)
        let listHit := match l1, l2 with
          | some x, some y => x.isBot || y.isBot || go d x y
          | _, _ => false
        let nodeHit := !(NodeDom.inter n1 n2).isEmpty
        let compHit := match c1, c2 with
          | some x, some y => x.isBot || y.isBot || go d x y
          | _, _ => false
        scHit || enumHit || objHit || recHit || listHit || nodeHit || compHit

/-- Set difference `a \ b` for type narrowing (`is not ty`, `butnot`) and residual diagnostics. -/
def diffWith (subSort : SortId → SortId → Bool) : Nat → ATy → ATy → ATy
  | 0, a, b => if b.isTop then bot else a
  | d + 1, a, b =>
    if a.isBot || b.isTop then bot
    else if b.isBot then a
    else if a.isTop then top
    else match a, b with
      | .mk s1 e1 o1 sl1 r1 af1 ha1 l1 n1 c1, .mk s2 e2 o2 sl2 r2 _ ha2 l2 n2 c2 =>
        let sc' := ScalarFlags.diff s1 s2
        let sc' := if !r2.isEmpty || ha2 then sc' else sc'
        let e' := EnumDom.diff e1 e2
        let o' := match o1, o2 with
          | .none, _ => .none
          | x, .none => x
          | _, .any => if sl2.isEmpty then .none else o1
          | .any, .sorts _ => .any
          | .sorts xs, .sorts ys =>
            if !sl2.isEmpty then .sorts xs
            else
              let rem := xs.filter fun x => !ys.any (subSort x ·)
              if rem.isEmpty then .none else .sorts rem
        let r' :=
          if s2.anyRec then []
          else r1.filter fun x => !r2.any (subSort x ·)
        let ha' := ha1 && !s2.anyRec && !ha2
        let af' := if ha' then af1 else []
        let l' := match l1, l2 with
          | none, _ => none
          | some x, none => some x
          | some x, some y =>
            if subWith subSort d x y then none else some (diffWith subSort d x y)
        let n' := NodeDom.diff n1 n2
        let c' := match c1, c2 with
          | none, _ => none
          | some x, none => some x
          | some x, some y =>
            if subWith subSort d x y then none else some (diffWith subSort d x y)
        .mk sc' e' o' (if o'.isEmpty then [] else sl1) r' af' ha' l' n' c'

/-- Intersection `a ⊓ b` for positive branch narrowing (`if x is ty {T}`). -/
def meetWith (subSort : SortId → SortId → Bool) : Nat → ATy → ATy → ATy
  | 0, a, b => if b.isTop then a else if a.isTop then b else a
  | d + 1, a, b =>
    if a.isBot || b.isBot then bot
    else if a.isTop then b
    else if b.isTop then a
    else match a, b with
      | .mk s1 e1 o1 sl1 r1 af1 ha1 l1 n1 c1, .mk s2 e2 o2 sl2 r2 af2 ha2 l2 n2 c2 =>
        let anyRec1 := s1.anyRec
        let anyRec2 := s2.anyRec
        let sc' := ScalarFlags.inter s1 s2
        let e' := EnumDom.inter e1 e2
        let o' := match o1, o2 with
          | .none, _ | _, .none => .none
          | .any, x | x, .any => x
          | .sorts xs, .sorts ys =>
            let keepX := xs.filter fun x => ys.any (subSort x ·)
            let keepY := ys.filter fun y => xs.any (subSort y ·)
            let m := setUnion keepX keepY
            if m.isEmpty then .none else .sorts m
        let sl' := if o'.isEmpty then [] else setUnion sl1 sl2
        let r' :=
          if anyRec1 && !anyRec2 then r2
          else if anyRec2 && !anyRec1 then r1
          else
            let keep1 := r1.filter fun x => r2.any (subSort x ·)
            let keep2 := r2.filter fun y => r1.any (subSort y ·)
            setUnion keep1 keep2
        let ha' := (ha1 && ha2) || (ha1 && anyRec2) || (ha2 && anyRec1)
        let af' := if ha1 then af1 else if ha2 then af2 else []
        let l' := match l1, l2 with
          | some x, some y =>
            if x.isBot then some y else if y.isBot then some x else some (meetWith subSort d x y)
          | _, _ => none
        let n' := NodeDom.inter n1 n2
        let c' := match c1, c2 with
          | some x, some y =>
            let m := meetWith subSort d x y
            if m.isBot && !x.isBot && !y.isBot then none else some m
          | _, _ => none
        .mk sc' e' o' sl' r' af' ha' l' n' c'

/-! Human-readable formatting of `ATy`. -/

partial def pretty (d : Decls) (t : ATy) : String := Id.run do
  if t.isTop then return "any"
  if t.isBot then return "⊥"
  let s := t.sc
    let mut parts : List String := []
    if s.unbound then parts := parts ++ ["<unbound>"]
    if s.absent then parts := parts ++ ["<absent>"]
    if s.missing then parts := parts ++ ["<missing>"]
    if s.undef then parts := parts ++ ["undefined"]
    if s.null_ then parts := parts ++ ["null"]
    if s.bools == BoolFlags.any then parts := parts ++ ["Boolean"]
    else if s.bools == BoolFlags.t then parts := parts ++ ["true"]
    else if s.bools == BoolFlags.f then parts := parts ++ ["false"]
    if s.str then parts := parts ++ ["String"]
    if s.sym then parts := parts ++ ["Symbol"]
    if s.nums != 0 then
      if s.nums == NumFlags.all then parts := parts ++ ["Number"]
      else if s.nums == NumFlags.finite then parts := parts ++ ["finite Number"]
      else if s.nums == NumFlags.integral then parts := parts ++ ["integral Number"]
      else if s.nums == NumFlags.nan then parts := parts ++ ["NaN"]
      else
        let mut np : List String := []
        if (s.nums &&& NumFlags.finite) == NumFlags.finite then np := np ++ ["finite Number"]
        else
          if (s.nums &&& NumFlags.integral) == NumFlags.integral then np := np ++ ["integral Number"]
          else
            if (s.nums &&& NumFlags.posZero) != 0 then np := np ++ ["+0𝔽"]
            if (s.nums &&& NumFlags.negZero) != 0 then np := np ++ ["-0𝔽"]
            if (s.nums &&& NumFlags.finiteInt) != 0 then np := np ++ ["int-Number"]
          if (s.nums &&& NumFlags.finiteNonInt) != 0 then np := np ++ ["frac-Number"]
        if (s.nums &&& NumFlags.posInf) != 0 then np := np ++ ["+∞𝔽"]
        if (s.nums &&& NumFlags.negInf) != 0 then np := np ++ ["-∞𝔽"]
        if (s.nums &&& NumFlags.nan) != 0 then np := np ++ ["NaN"]
        parts := parts ++ np
    if s.big then parts := parts ++ ["BigInt"]
    if s.maths != 0 then
      if s.maths == MathFlags.xmath then parts := parts ++ ["extended-math"]
      else if s.maths == MathFlags.real then parts := parts ++ ["math"]
      else if s.maths == MathFlags.int then parts := parts ++ ["integer"]
      else if s.maths == MathFlags.nonNegInt then parts := parts ++ ["non-negative integer"]
      else if s.maths == MathFlags.posInt then parts := parts ++ ["positive integer"]
      else if s.maths == MathFlags.zero then parts := parts ++ ["0"]
      else
        let mut mp : List String := []
        if (s.maths &&& MathFlags.int) == MathFlags.int then mp := mp ++ ["integer"]
        else if (s.maths &&& MathFlags.nonNegInt) == MathFlags.nonNegInt then mp := mp ++ ["non-negative integer"]
        else
          if (s.maths &&& MathFlags.zero) != 0 then mp := mp ++ ["0"]
          if (s.maths &&& MathFlags.posInt) != 0 then mp := mp ++ ["pos-int"]
          if (s.maths &&& MathFlags.negInt) != 0 then mp := mp ++ ["neg-int"]
        if (s.maths &&& MathFlags.nonInt) != 0 then mp := mp ++ ["frac-math"]
        if (s.maths &&& MathFlags.posInf) != 0 then mp := mp ++ ["+∞"]
        if (s.maths &&& MathFlags.negInf) != 0 then mp := mp ++ ["-∞"]
        parts := parts ++ mp
    match t.enums with
    | .all => parts := parts ++ ["enum"]
    | .set es =>
      for e in es.take 5 do
        parts := parts ++ [s!"~{d.enums[e]?.getD "?"}~"]
      if es.length > 5 then parts := parts ++ [s!"…(+{es.length - 5} enums)"]
    match t.objs with
    | .none => pure ()
    | .any =>
      if t.objSlots.isEmpty then parts := parts ++ ["Object"]
      else
        let sls := ", ".intercalate (t.objSlots.map fun f => "[[" ++ (d.fields[f]?.getD "?") ++ "]]")
        parts := parts ++ ["Object{" ++ sls ++ "}"]
    | .sorts ss =>
      for k in ss.take 4 do
        parts := parts ++ [d.sorts[k]?.getD "Object"]
      if ss.length > 4 then parts := parts ++ [s!"…(+{ss.length - 4} obj sorts)"]
    if s.anyRec then parts := parts ++ ["Record"]
    for k in t.recSorts.take 4 do
      parts := parts ++ [d.sorts[k]?.getD "Record"]
    if t.recSorts.length > 4 then parts := parts ++ [s!"…(+{t.recSorts.length - 4} rec sorts)"]
    if t.hasAnonRec then
      let fs := ", ".intercalate (t.anonFields.take 4 |>.map fun (f, _) => "[[" ++ (d.fields[f]?.getD "?") ++ "]]")
      parts := parts ++ ["Record{" ++ fs ++ "}"]
    if let some elem := t.listElem then
      parts := parts ++ [if elem.isBot then "List<∅>" else s!"List<{pretty d elem}>"]
    if s.blocks == BlockFlags.any then parts := parts ++ ["DataBlock|SharedDataBlock"]
    else if s.blocks == BlockFlags.plain then parts := parts ++ ["Data Block"]
    else if s.blocks == BlockFlags.shared then parts := parts ++ ["Shared Data Block"]
    if s.charSet then parts := parts ++ ["CharSet"]
    match t.nodes with
    | .none => if s.leafNode then parts := parts ++ ["TerminalNode"]
    | .any => parts := parts ++ ["Parse Node"]
    | .nts ns =>
      for n in ns.take 3 do
        parts := parts ++ [s!"|{d.nts[n]?.getD "?"}|"]
      if ns.length > 3 then parts := parts ++ [s!"…(+{ns.length - 3} NTs)"]
    if s.closures != 0 then
      if s.closures == CloFlags.matcher then parts := parts ++ ["Matcher"]
      else if s.closures == CloFlags.matcherCont then parts := parts ++ ["MatcherContinuation"]
      else if s.closures == CloFlags.job then parts := parts ++ ["JobClosure"]
      else if s.closures == CloFlags.rmw then parts := parts ++ ["RMWClosure"]
      else parts := parts ++ ["Abstract Closure"]
    if let some cn := t.compNormal then
      parts := parts ++ [s!"Completion<{pretty d cn}>"]
    if s.abrupt != 0 then
      if s.abrupt == AbruptFlags.all then parts := parts ++ ["AbruptCompletion"]
      else
        if (s.abrupt &&& AbruptFlags.throw_) != 0 then parts := parts ++ ["ThrowCompletion"]
        if (s.abrupt &&& AbruptFlags.return_) != 0 then parts := parts ++ ["ReturnCompletion"]
        if (s.abrupt &&& AbruptFlags.break_) != 0 then parts := parts ++ ["BreakCompletion"]
        if (s.abrupt &&& AbruptFlags.continue_) != 0 then parts := parts ++ ["ContinueCompletion"]
    if s.metas != 0 then parts := parts ++ ["<spec-meta>"]
    return if parts.isEmpty then "⊥" else " | ".intercalate parts

end ATy

end Tools.Typecheck
