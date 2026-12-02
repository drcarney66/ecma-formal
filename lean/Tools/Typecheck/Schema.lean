module

public import Tools.Typecheck.Domain
public import Ecma.Spec.Program

@[expose] public section

/-!
# Whole-program specification schema

Extracts sort hierarchies, `TyExpr` denotations, Record field / Object slot / Execution Context
component schemas from `09-tables.spectec`, internal & abstract method signatures, algorithm & SDO
headers, primitive contracts, and grammar child/production tables from `Ecma.Spec.src`.
-/

namespace Tools.Typecheck

open Ecma

structure ParamSig where
  name : String
  ty : ATy
  optional : Bool
  rest : Bool
  deriving Inhabited

structure CallableSig where
  recv : Option ATy := none
  params : List ParamSig := []
  minArity : Nat := 0
  maxArity : Option Nat := some 0
  ret : ATy := ATy.top
  hasExplicitRet : Bool := false
  rc : Bool := false
  kind : AlgKind := .ao
  deriving Inhabited

structure Schema where
  src : Src
  prog : Prog
  decls : Decls
  sortAliases : List (String × SortId)
  /-- `subMat[a][b] == true` iff `a` is `b` or a transitive subsort of `b`. -/
  subMat : Array (Array Bool)
  /-- Sort ids that denote Object subsorts (`Object`, `Array`, `Promise`, `function object`, …). -/
  objSortSet : Array Bool
  /-- Sort ids that denote Record / Environment Record subsorts. -/
  recSortSet : Array Bool
  /-- Compiled `ATy` for each bare `SortId`. -/
  sortTys : Array ATy
  /-- Per Record `SortId`, its declared fields `(field, ty)` including inherited supersort fields. -/
  recFields : Std.HashMap SortId (List (FieldId × ATy))
  /-- Per Record `SortId`, whether a complete table schema is known (inherited tables all present). -/
  completeRecSchema : Std.HashMap SortId Bool
  /-- Per Object `SortId`, its declared internal slots `(field, ty)`. -/
  objSlots : Std.HashMap SortId (List (FieldId × ATy))
  /-- Execution-context components `(field -> ty)`. -/
  ctxComponents : Std.HashMap FieldId ATy
  /-- Union of all table-declared field/slot/component types for `[[F]]`. -/
  fieldUnionTy : Std.HashMap FieldId ATy
  /-- Whether `[[F]]` appears in any Record table, Object slot table, or Context component table. -/
  fieldOwners : Std.HashMap FieldId (Bool × Bool × Bool) -- (inRecord, inObject, inContext)
  /-- Essential internal method signatures from `09-tables.spectec`. -/
  imethodSigs : Std.HashMap FieldId CallableSig
  /-- Abstract method signatures from `09-tables.spectec`. -/
  abstractMethodSigs : Std.HashMap MethodId CallableSig
  /-- Concrete method implementations `(recvSort, methodId) -> AlgId`. -/
  concreteMethods : Std.HashMap (SortId × MethodId) AlgId
  /-- Compiled algorithm signatures by `Src.algKey`. -/
  algSigs : Std.HashMap Nat CallableSig
  /-- Compiled SDO signatures by `SdoId`. -/
  sdoSigs : Array (Option CallableSig)
  /-- Expanded grammar productions by `ProdId`. -/
  prodsById : Array (Option Grammar.Prod)
  /-- Productions of each nonterminal `NtId` in non-Annex-B grammars. -/
  mainProdsOfNt : Array (List ProdId)

namespace Schema

def subSort (S : Schema) (a b : SortId) : Bool :=
  if a == b then true
  else ((S.subMat[a]?).bind (·[b]?)).getD false

def isSub (S : Schema) (a b : ATy) : Bool :=
  ATy.subWith S.subSort 4 a b

def overlaps (S : Schema) (a b : ATy) : Bool :=
  ATy.overlapsWith S.subSort 4 a b

def diff (S : Schema) (a b : ATy) : ATy :=
  ATy.diffWith S.subSort 4 a b

def meet (S : Schema) (a b : ATy) : ATy :=
  ATy.meetWith S.subSort 4 a b

def findSort? (d : Decls) (aliases : List (String × SortId)) (name : String) : Option SortId :=
  match d.sorts.idxOf? name with
  | some i => some i
  | none => (aliases.find? (·.1 == name)).map (·.2)

def findEnum? (d : Decls) (name : String) : Option EnumId :=
  d.enums.idxOf? name

def findField? (d : Decls) (name : String) : Option FieldId :=
  d.fields.idxOf? name

/-! Build the transitive subsort matrix and classify sorts. -/

def buildSortHierarchy (d : Decls) : Array (Array Bool) × Array Bool × Array Bool := Id.run do
  let n := d.sorts.size
  let idx (nm : String) : Option Nat := d.sorts.idxOf? nm
  let mut mat : Array (Array Bool) := Array.replicate n (Array.replicate n false)
  for i in [0:n] do
    mat := mat.modify i fun row => row.set! i true
    if let some (some sd) := d.sortDefs[i]? then
      for sup in sd.super do
        if sup < n then
          mat := mat.modify i fun row => row.set! sup true

  let mut addEdge := fun (subNm supNm : String) (m : Array (Array Bool)) =>
    match idx subNm, idx supNm with
    | some a, some b => m.modify a fun row => row.set! b true
    | _, _ => m

  -- Implicit ECMA-262 §6 taxonomy edges not repeated in `SortDef.super`
  for langSub in ["Undefined", "undefined", "Null", "null", "Boolean", "String", "Symbol",
                  "Number", "BigInt", "Object", "object", "property key", "property name",
                  "integer index", "array index", "integral Number", "time value", "NaN",
                  "callable", "constructor", "error", "function object",
                  "iterator object", "async iterator object", "IteratorResult object",
                  "host-defined exotic object"] do
    mat := addEdge langSub "ECMAScript language value" mat

  for objSub in ["object", "callable", "constructor", "error", "function object",
                 "iterator object", "async iterator object", "IteratorResult object",
                 "host-defined exotic object"] do
    mat := addEdge objSub "Object" mat
    mat := addEdge "Object" "object" mat

  for strSub in ["property name", "integer index", "array index"] do
    mat := addEdge strSub "String" mat

  for cpListSub in ["Unicode property name", "Unicode property value",
                    "ECMAScript source text", "sequence of Unicode code points"] do
    mat := addEdge cpListSub "List" mat

  mat := addEdge "String" "property key" mat
  mat := addEdge "Symbol" "property key" mat
  mat := addEdge "NaN" "Number" mat
  mat := addEdge "integral Number" "Number" mat
  mat := addEdge "time value" "Number" mat

  -- Record, Object & alias equivalences
  for (a, b) in [("Array", "Array exotic object"),
                 ("Array exotic object", "Array"),
                 ("PropertyDescriptor", "Property Descriptor"),
                 ("Property Descriptor", "PropertyDescriptor"),
                 ("AsyncGeneratorRequest", "AsyncGeneratorRequest Record"),
                 ("AsyncGeneratorRequest Record", "AsyncGeneratorRequest"),
                 ("candidate execution Record", "candidate execution"),
                 ("candidate execution", "candidate execution Record"),
                 ("WriteSharedMemory event", "WriteSharedMemory"),
                 ("WriteSharedMemory", "WriteSharedMemory event"),
                 ("ECMAScript code execution context", "execution context"),
                 ("Super Reference Record", "Reference Record")] do
    mat := addEdge a b mat

  -- Math / integer hierarchy
  for intSub in ["non-negative integer", "byte", "byte value", "code unit", "code point",
                 "Unicode code point", "character", "surrogate", "leading", "trailing",
                 "epoch nanoseconds count"] do
    mat := addEdge intSub "integer" mat
  mat := addEdge "integer" "mathematical value" mat
  mat := addEdge "mathematical value" "extended mathematical value" mat

  -- Closures
  for cloSub in ["Job Abstract Closure", "Matcher", "MatcherContinuation",
                 "read-modify-write modification function"] do
    mat := addEdge cloSub "Abstract Closure" mat

  -- Completions
  for cSub in ["normal completion", "abrupt completion", "throw completion",
               "return completion", "break completion", "continue completion",
               "implementation-defined Completion Record"] do
    mat := addEdge cSub "Completion Record" mat
  for aSub in ["throw completion", "return completion", "break completion", "continue completion"] do
    mat := addEdge aSub "abrupt completion" mat

  -- Floyd-Warshall transitive closure
  for k in [0:n] do
    for i in [0:n] do
      if (mat[i]!).getD k false then
        let rk := mat[k]!
        mat := mat.modify i fun ri => Id.run do
          let mut r := ri
          for j in [0:n] do
            if rk.getD j false then
              r := r.set! j true
          return r

  let objId := idx "Object" |>.getD Known.sObject
  let recId := idx "Record" |>.getD Known.sRecord
  let mut objSet := Array.replicate n false
  let mut recSet := Array.replicate n false
  for i in [0:n] do
    let nm := d.sorts[i]?.getD ""
    let isObj := (mat[i]!).getD objId false || nm == "Object" || nm == "object"
    let sdRec := match d.sortDefs[i]? with | some (some sd) => sd.record | _ => false
    let isComp := (mat[i]!).getD Known.sComp false
    let isRec := !isComp && !isObj &&
      (sdRec || (mat[i]!).getD recId false ||
       nm == "binding" || nm == "accessor property" || nm == "data property" ||
       nm.endsWith " Record" || nm == "PrivateElement" || nm == "CaptureRange")
    objSet := objSet.set! i isObj
    recSet := recSet.set! i isRec
  -- Propagate `recSet` down subsorts (except Completion/Object)
  for i in [0:n] do
    if !(objSet[i]!) && !((mat[i]!).getD Known.sComp false) then
      for j in [0:n] do
        if recSet[j]! && (mat[i]!).getD j false then
          recSet := recSet.set! i true

  return (mat, objSet, recSet)

/-! Compile bare `SortId` and full `TyExpr` into `ATy`. -/

def buildSortTys (d : Decls) (mat : Array (Array Bool))
    (objSet recSet : Array Bool) : Array ATy := Id.run do
  let n := d.sorts.size
  let mut out := Array.replicate n ATy.top
  let typedArrayEnums : List EnumId :=
    ["int8", "uint8", "uint8clamped", "int16", "uint16", "int32", "uint32",
     "bigint64", "biguint64", "float16", "float32", "float64"].filterMap (findEnum? d)

  for i in [0:n] do
    let nm := d.sorts[i]?.getD ""
    let ty : ATy :=
      if i == Known.sLangValue then ATy.langValTy
      else if i == Known.sPropKey then ATy.propKeyTy
      else if i == Known.sUndefined || nm == "Undefined" then ATy.undefTy
      else if i == Known.sNull || nm == "Null" then ATy.nullTy
      else if i == Known.sBoolean then ATy.boolTy
      else if i == Known.sString || nm == "property name" || nm == "integer index" ||
              nm == "array index" then
        ATy.strTy
      else if i == Known.sSymbol then ATy.symTy
      else if nm == "NaN" then ATy.nanTy
      else if nm == "integral Number" then ATy.integralNumTy
      else if nm == "time value" then ATy.join ATy.integralNumTy ATy.nanTy
      else if i == Known.sNumber then ATy.numTy
      else if i == Known.sBigInt then ATy.bigTy
      else if i == Known.sNonNegInt || nm == "byte" || nm == "byte value" ||
              nm == "code unit" || nm == "code point" || nm == "Unicode code point" ||
              nm == "character" || nm == "surrogate" || nm == "leading" || nm == "trailing" then
        ATy.nonNegIntTy
      else if i == Known.sInteger || nm == "epoch nanoseconds count" then ATy.intTy
      else if i == Known.sMath then ATy.mathTy
      else if i == Known.sXMath then ATy.xmathTy
      else if nm == "empty" then ATy.emptyEnumTy
      else if nm == "TypedArray element type" then ATy.enumsTy typedArrayEnums
      else if nm == "CharSet" || i == Known.sCharSet then ATy.charSetTy
      else if nm == "CharSetElement" then ATy.join ATy.nonNegIntTy (ATy.listTy ATy.nonNegIntTy)
      else if nm == "Data Block" then ATy.blockTy BlockFlags.plain
      else if nm == "Shared Data Block" then ATy.sharedBlockTy
      else if nm == "ECMAScript source text" || nm == "sequence of Unicode code points" ||
              nm == "Unicode property name" || nm == "Unicode property value" then
        ATy.listTy ATy.nonNegIntTy
      else if i == Known.sList || nm == "Set" || nm == "events" || nm == "host-specific Memory events" then
        ATy.listTy ATy.top
      else if i == Known.sNode then ATy.anyNodeTy
      else if nm == "nonterminal" then ATy.metaTy MetaFlags.nt
      else if nm == "grammar symbol" then ATy.metaTy (MetaFlags.nt ||| MetaFlags.term)
      else if nm == "production" then ATy.metaTy MetaFlags.prod
      else if nm == "internal slot name" then ATy.metaTy MetaFlags.field
      else if nm == "Matcher" then ATy.cloTy CloFlags.matcher
      else if nm == "MatcherContinuation" then ATy.cloTy CloFlags.matcherCont
      else if nm == "Job Abstract Closure" then ATy.cloTy CloFlags.job
      else if nm == "read-modify-write modification function" then ATy.cloTy CloFlags.rmw
      else if i == Known.sClosure then ATy.cloTy CloFlags.all
      else if i == Known.sComp || nm == "implementation-defined Completion Record" then ATy.anyCompTy
      else if i == Known.sNormalComp then ATy.normalCompTy ATy.top
      else if i == Known.sAbruptComp then ATy.abruptCompTy AbruptFlags.all
      else if i == Known.sThrowComp then ATy.throwCompTy
      else if i == Known.sReturnComp then ATy.returnCompTy
      else if nm == "break completion" then ATy.abruptCompTy AbruptFlags.break_
      else if nm == "continue completion" then ATy.abruptCompTy AbruptFlags.continue_
      else if nm == "MatchState" then
        match d.sorts.idxOf? "MatchState" with
        | some ms => ATy.recSortTy ms
        | none => ATy.anyRecTy
      else if i == Known.sObject || nm == "object" then ATy.anyObjTy
      else if objSet[i]! then
        -- Include `i` and all subsorts of `i` that are Object sorts so subtyping & narrowing work cleanly
        ATy.objSortTy i
      else if i == Known.sRecord || nm == "binding" || nm == "mutable" || nm == "strict" ||
              nm == "uninitialized" || nm == "indirect" || nm == "accessor property" ||
              nm == "data property" || nm == "event" || nm == "host-specific event" ||
              nm == "execution" then
        ATy.anyRecTy
      else if recSet[i]! then
        ATy.recSortTy i
      else
        -- Modifier / adjective sorts (`finite`, `positive`, `non-negative`, `odd`, `agent signifier`, …)
        let _ := mat
        ATy.top
    out := out.set! i ty
  return out

def evalConstLitTy (_d : Decls) : Expr → ATy
  | .val .undefined => ATy.undefTy
  | .val .null => ATy.nullTy
  | .val .true => ATy.trueTy
  | .val .false => ATy.falseTy
  | .val (.str _) => ATy.strTy
  | .val (.nan _) => ATy.nanTy
  | .val (.num sg .inf .f) =>
    ATy.numTy (if sg == .minus then NumFlags.negInf else NumFlags.posInf)
  | .val (.num sg (.num (.dec 0)) .f) =>
    ATy.numTy (if sg == .minus then NumFlags.negZero else NumFlags.posZero)
  | .val (.num _ (.num (.frac ..)) .f) => ATy.numTy NumFlags.finiteNonInt
  | .val (.num _ _ .f) => ATy.numTy NumFlags.finiteInt
  | .val (.num _ _ .z) | .val (.bigN _) => ATy.bigTy
  | .val (.err _) => ATy.metaTy MetaFlags.field
  | .math sg .inf => if sg == .minus then ATy.negInfMathTy else ATy.posInfMathTy
  | .math _ (.num (.dec 0)) | .math _ (.num (.hex 0 _)) => ATy.zeroMathTy
  | .math .minus (.num (.dec _)) | .math .minus (.num (.hex _ _)) => ATy.mathTy MathFlags.negInt
  | .math _ (.num (.dec _)) | .math _ (.num (.hex _ _)) => ATy.posIntTy
  | .math _ (.num (.frac ..)) => ATy.mathTy MathFlags.nonInt
  | .enum e => ATy.enumTy e
  | .nt n _ => ATy.metaTy MetaFlags.nt |>.join (ATy.ntNodeTy n)
  | .prod _ => ATy.metaTy MetaFlags.prod |>.join ATy.nontermNodeTy
  | .param _ => ATy.metaTy MetaFlags.param
  | .fieldName _ => ATy.metaTy MetaFlags.field
  | .intrinsic _ => ATy.anyObjTy
  | .codeUnit .. | .codePoint .. => ATy.nonNegIntTy
  | .code _ => ATy.join ATy.strTy (ATy.listTy ATy.nonNegIntTy)
  | .term _ => ATy.metaTy MetaFlags.term
  | .call (.prim p) _ =>
    if p == Known.pEmptyString || p == Known.pConcat then ATy.strTy
    else if p == Known.pWellKnownSymbol then ATy.symTy
    else ATy.top
  | _ => ATy.top

def compileSortWithMods (d : Decls) (sortTys : Array ATy) (mods : List SortId) (s : SortId) : ATy :=
  let base := sortTys[s]?.getD ATy.top
  let modNames := mods.map fun m => d.sorts[m]?.getD ""
  if s == Known.sInteger then
    if modNames.contains "positive" then ATy.posIntTy
    else if modNames.contains "non-negative" then ATy.nonNegIntTy
    else base
  else if s == Known.sNumber || d.sorts[s]? == some "integral Number" || d.sorts[s]? == some "time value" then
    let flags := base.sc.nums
    let flags := if modNames.contains "finite" then flags &&& NumFlags.finite else flags
    let flags := if modNames.contains "non-negative" || modNames.contains "positive" then
      flags &&& (NumFlags.finite ||| NumFlags.posInf)
    else flags
    ATy.numTy flags
  else if s == Known.sMath || s == Known.sXMath then
    let flags := base.sc.maths
    let flags := if modNames.contains "finite" then flags &&& MathFlags.real else flags
    let flags := if modNames.contains "positive" then
      flags &&& (MathFlags.posInt ||| MathFlags.nonInt ||| MathFlags.posInf)
    else if modNames.contains "non-negative" then
      flags &&& (MathFlags.zero ||| MathFlags.posInt ||| MathFlags.nonInt ||| MathFlags.posInf)
    else flags
    ATy.mathTy flags
  else base

partial def compileTy (d : Decls) (sortTys : Array ATy) (subSort : SortId → SortId → Bool) : TyExpr → ATy
  | .sort mods s => compileSortWithMods d sortTys mods s
  | .listOf inner => ATy.listTy (compileTy d sortTys subSort inner)
  | .seqOf inner =>
    let elem := compileTy d sortTys subSort inner
    -- "a sequence of code units" can be either a String or a List of code units (§6.1.4)
    let innerIsUnit := match inner with
      | .sort _ s => d.sorts[s]? == some "code unit"
      | _ => false
    if innerIsUnit then ATy.join ATy.strTy (ATy.listTy elem)
    else ATy.listTy elem
  | .butNot base exc =>
    ATy.diffWith subSort 4 (compileTy d sortTys subSort base) (compileTy d sortTys subSort exc)
  | .doc text =>
    let _ := d
    if text == "source text" then ATy.listTy ATy.nonNegIntTy
    else if text.startsWith "an Abstract Closure" || text.startsWith "a Matcher" then ATy.cloTy CloFlags.all
    else if text.startsWith "a List of" && text.endsWith "Parse Nodes" then ATy.listTy ATy.anyNodeTy
    else if text == "a List" then ATy.listTy ATy.top
    else if text == "a Boolean" then ATy.boolTy
    else if text == "a String" then ATy.strTy
    else if text == "an Object" then ATy.anyObjTy
    else ATy.top
  | .union ts => ATy.joinList (ts.map (compileTy d sortTys subSort))
  | .completion none => ATy.normalCompTy ATy.unusedTy
  | .completion (some inner) => ATy.normalCompTy (compileTy d sortTys subSort inner)
  | .interval base lo _ =>
    let bt := compileTy d sortTys subSort base
    let loTy := evalConstLitTy d lo
    if bt.sc.maths != 0 && (loTy.sc.maths == MathFlags.zero || loTy.sc.maths == MathFlags.posInt) then
      ATy.mathTy (bt.sc.maths &&& (MathFlags.zero ||| MathFlags.posInt ||| MathFlags.nonInt))
    else bt
  | .value (.val (.str _)) => ATy.strTy
  | .value v => evalConstLitTy d v
  | .var _ => ATy.top
  | .nt n => ATy.ntNodeTy n
  | .record fs =>
    ATy.anonRecTy (fs.map fun (f, t) => (f, compileTy d sortTys subSort t))
  | .that base p rest =>
    let bt := compileTy d sortTys subSort base
    let extractSlot : Pred → List FieldId
      | .call (.prim q) [.fieldName f] false =>
        if q == Known.pHasSlot || q == Known.pHasMethod then [f] else []
      | _ => []
    let slots := (p :: rest.map (·.2)).flatMap extractSlot
    if slots.isEmpty then bt
    else match bt with
      | .mk sc en ob sl rs af ha le nd cn =>
        .mk sc en ob (setUnion sl (ofNatList slots)) rs af ha le nd cn
  | .pred (.call (.alg a) args neg) =>
    let cname := d.clauses[a.clause]?.getD ""
    if cname == "ph-type-anything" then ATy.top
    else if cname == "ph-type-except" && !neg then
      match args with
      | [.data (.sort s)] =>
        if s == Known.sComp then
          -- "any value except a Completion Record"
          ATy.top
        else ATy.top
      | _ => ATy.top
    else if cname == "ph-type-promise" || cname == "ph-type-promise-for" then
      match d.sorts.idxOf? "Promise" with
      | some ps => ATy.objSortTy ps
      | none => ATy.anyObjTy
    else if cname == "ph-type-syntax-errors" then
      match d.sorts.idxOf? "error" with
      | some es => ATy.listTy (ATy.objSortTy es)
      | none => ATy.listTy ATy.anyObjTy
    else if cname == "ph-type-abstract-closure" || cname == "ph-type-closure-no-params" ||
            cname == "ph-type-closure-two-params" || cname == "ph-type-header-closure-no-params" then
      ATy.cloTy CloFlags.all
    else if cname == "ph-type-conforms-iterator-result" then ATy.anyObjTy
    else ATy.top
  | .pred (.call (.prim q) _ false) =>
    if q == Known.pIsEmpty then ATy.emptyEnumTy else ATy.top
  | .pred (.isVal false false vs) => ATy.joinList (vs.map (evalConstLitTy d))
  | .pred (.isTy false false ts) => ATy.joinList (ts.map (compileTy d sortTys subSort))
  | .pred _ => ATy.top

def compileTTy (d : Decls) (sortTys : Array ATy) (subSort : SortId → SortId → Bool) : TTy → ATy
  | .ty t => compileTy d sortTys subSort t
  | .records fs => ATy.listTy (ATy.anonRecTy (fs.map fun (f, t) => (f, compileTy d sortTys subSort t)))

/-! Compile `Header` and `Sig` into `CallableSig`. -/

def compileHeader (d : Decls) (sortTys : Array ATy) (subSort : SortId → SortId → Bool)
    (vars : Array String) (h : Header) : CallableSig :=
  let recv := h.recv.map fun (_, rt) => compileTy d sortTys subSort rt
  let params := h.params.map fun p =>
    let nm := vars[p.x]?.getD s!"arg{p.x}"
    let ty := match p.ty with
      | some t => compileTy d sortTys subSort t
      | none => if h.kind == .builtin then ATy.langValTy else ATy.top
    { name := nm, ty := if p.rest then ATy.listTy ty else ty, optional := p.optional, rest := p.rest }
  let hasRest := h.params.any (·.rest)
  let reqCount := (h.params.takeWhile fun p => !p.optional && !p.rest).length
  let minArity := if h.kind == .builtin then 0 else reqCount
  let maxArity := if h.kind == .builtin || hasRest then none else some h.params.length
  let rc := h.rc
  let (ret, hasExplicit) := match h.ret with
    | some rt => (compileTy d sortTys subSort rt, true)
    | none =>
      if h.kind == .builtin then
        (ATy.join (ATy.normalCompTy ATy.langValTy) ATy.throwCompTy, true)
      else
        (ATy.top, false)
  { recv, params, minArity, maxArity, ret, hasExplicitRet := hasExplicit, rc, kind := h.kind }

def compileTableSig (d : Decls) (sortTys : Array ATy) (subSort : SortId → SortId → Bool)
    (vars : Array String) (isInternal : Bool) (sg : Sig) : CallableSig :=
  let params := sg.params.map fun p =>
    let nm := vars[p.x]?.getD s!"arg{p.x}"
    { name := nm, ty := compileTTy d sortTys subSort p.ty, optional := p.optional, rest := false }
  let reqCount := (sg.params.takeWhile fun p => !p.optional).length
  let ret := compileTTy d sortTys subSort sg.ret
  let rc := isInternal || ret.mayBeComp
  { recv := if isInternal then some ATy.anyObjTy else some ATy.anyRecTy
    params
    minArity := reqCount
    maxArity := some sg.params.length
    ret
    hasExplicitRet := true
    rc
    kind := if isInternal then .internalMethod else .concreteMethod }

def unwrapCellBody : CellBody → CellBody
  | .dfn c | .code c | .link _ c => unwrapCellBody c
  | c => c

/-! Assemble the full `Schema` from `Src`. -/

def build (s : Src) (aliases : List (String × SortId)) : Schema := Id.run do
  let d := s.decls
  let prog := s.prog
  let (subMat, objSet, recSet) := buildSortHierarchy d
  let subFn := fun (a b : SortId) =>
    if a == b then true else ((subMat[a]?).bind (·[b]?)).getD false
  let sortTys := buildSortTys d subMat objSet recSet

  -- Extract Record fields, Object internal slots, Execution Context components, and method sigs from `s.tables`
  let mut directRecFields : Std.HashMap SortId (List (FieldId × ATy)) := {}
  let mut hasDirectRecTable : Std.HashMap SortId Bool := {}
  let mut objSlots : Std.HashMap SortId (List (FieldId × ATy)) := {}
  let mut ctxComps : Std.HashMap FieldId ATy := {}
  let mut fieldUnion : Std.HashMap FieldId ATy := {}
  let mut fieldOwners : Std.HashMap FieldId (Bool × Bool × Bool) := {}
  let mut imethodSigs : Std.HashMap FieldId CallableSig := {}
  let mut absmethodSigs : Std.HashMap MethodId CallableSig := {}

  let markOwner := fun (f : FieldId) (isR isO isC : Bool)
      (m : Std.HashMap FieldId (Bool × Bool × Bool)) =>
    let (r0, o0, c0) := m.getD f (false, false, false)
    m.insert f (r0 || isR, o0 || isO, c0 || isC)

  let addFieldUnion := fun (f : FieldId) (t : ATy) (m : Std.HashMap FieldId ATy) =>
    m.insert f (ATy.join (m.getD f ATy.bot) t)

  for tb in s.tables do
    let rows := if tb.thead then tb.rows.tail else tb.rows
    match tb.kind with
    | .fields =>
      let sortOpt := tb.schema.bind fun (nm, _) => findSort? d aliases nm
      let mut fs : List (FieldId × ATy) := []
      for r in rows do
        match r.cells with
        | c0 :: c1 :: _ =>
          match unwrapCellBody c0.body, unwrapCellBody c1.body with
          | .field f, .ty tt =>
            let fty := compileTTy d sortTys subFn tt
            fs := fs ++ [(f, fty)]
            fieldUnion := addFieldUnion f fty fieldUnion
            fieldOwners := markOwner f true false false fieldOwners
          | .field f, _ =>
            fs := fs ++ [(f, ATy.top)]
            fieldUnion := addFieldUnion f ATy.top fieldUnion
            fieldOwners := markOwner f true false false fieldOwners
          | _, _ => pure ()
        | _ => pure ()
      if let some sid := sortOpt then
        directRecFields := directRecFields.insert sid ((directRecFields.getD sid []) ++ fs)
        hasDirectRecTable := hasDirectRecTable.insert sid true
    | .slots =>
      let sortOpt := tb.schema.bind fun (nm, _) => findSort? d aliases nm
      let mut sls : List (FieldId × ATy) := []
      for r in rows do
        match r.cells with
        | c0 :: c1 :: _ =>
          match unwrapCellBody c0.body, unwrapCellBody c1.body with
          | .field f, .ty tt =>
            let fty := compileTTy d sortTys subFn tt
            sls := sls ++ [(f, fty)]
            fieldUnion := addFieldUnion f fty fieldUnion
            fieldOwners := markOwner f false true false fieldOwners
          | .field f, _ =>
            sls := sls ++ [(f, ATy.top)]
            fieldUnion := addFieldUnion f ATy.top fieldUnion
            fieldOwners := markOwner f false true false fieldOwners
          | _, _ => pure ()
        | _ => pure ()
      if let some sid := sortOpt then
        objSlots := objSlots.insert sid ((objSlots.getD sid []) ++ sls)
    | .components =>
      for r in rows do
        match r.cells with
        | c0 :: _ =>
          match unwrapCellBody c0.body with
          | .component f | .field f =>
            ctxComps := ctxComps.insert f ATy.top
            fieldOwners := markOwner f false false true fieldOwners
            if let some sid := findSort? d aliases "execution context" then
              directRecFields := directRecFields.insert sid ((directRecFields.getD sid []) ++ [(f, ATy.top)])
          | _ => pure ()
        | _ => pure ()
    | .internalMethods =>
      for r in rows do
        if let c0 :: _ := r.cells then
          if let .sig sg := unwrapCellBody c0.body then
            if let .internal f := sg.name then
              let csig := compileTableSig d sortTys subFn tb.vars true sg
              imethodSigs := imethodSigs.insert f csig
              fieldOwners := markOwner f false true false fieldOwners
    | .abstractMethods =>
      for r in rows do
        if let c0 :: _ := r.cells then
          if let .sig sg := unwrapCellBody c0.body then
            if let .method m := sg.name then
              let csig := compileTableSig d sortTys subFn tb.vars false sg
              -- Merge if multiple hierarchies declare same method name (none in ECMA-262, safe either way)
              absmethodSigs := absmethodSigs.insert m csig
    | _ => pure ()

  -- Refine well-known execution-context component types (§9.4 Tables 25, 26, 27)
  let refineComp : List (FieldId × ATy) := [
    (Known.fRealm, match findSort? d aliases "Realm Record" with | some k => ATy.recSortTy k | none => ATy.anyRecTy),
    (Known.fFunction, ATy.join (match findSort? d aliases "function object" with | some k => ATy.objSortTy k | none => ATy.anyObjTy) ATy.nullTy),
    (Known.fScriptOrModule,
      let sc := match findSort? d aliases "Script Record" with | some k => ATy.recSortTy k | none => ATy.anyRecTy
      let md := match findSort? d aliases "Module Record" with | some k => ATy.recSortTy k | none => ATy.anyRecTy
      ATy.join (ATy.join sc md) ATy.nullTy),
    (Known.fLexicalEnvironment, match findSort? d aliases "Environment Record" with | some k => ATy.recSortTy k | none => ATy.anyRecTy),
    (Known.fVariableEnvironment, match findSort? d aliases "Environment Record" with | some k => ATy.recSortTy k | none => ATy.anyRecTy),
    (Known.fPrivateEnvironment,
      let pe := match findSort? d aliases "PrivateEnvironment Record" with | some k => ATy.recSortTy k | none => ATy.anyRecTy
      ATy.join pe ATy.nullTy),
    (Known.fGenerator,
      let g1 := match findSort? d aliases "Generator" with | some k => ATy.objSortTy k | none => ATy.anyObjTy
      let g2 := match findSort? d aliases "AsyncGenerator" with | some k => ATy.objSortTy k | none => ATy.anyObjTy
      ATy.join (ATy.join g1 g2) ATy.undefTy),
    (Known.fCodeState, ATy.cloTy CloFlags.all)
  ]
  for (f, cty) in refineComp do
    ctxComps := ctxComps.insert f cty
    fieldUnion := addFieldUnion f cty fieldUnion
    fieldOwners := markOwner f true false true fieldOwners
    for ctxNm in ["execution context", "ECMAScript code execution context"] do
      if let some sid := findSort? d aliases ctxNm then
        let cur := (directRecFields.getD sid []).filter (·.1 != f)
        directRecFields := directRecFields.insert sid (cur ++ [(f, cty)])

  -- Add Symbol.[[Description]] (`readField` special case in `State.lean`)
  fieldUnion := addFieldUnion Known.fDescription (ATy.join ATy.strTy ATy.undefTy) fieldUnion
  -- Add Object essential & prose-defined wrapper internal slots (§20.3.4, §20.4.4, §21.1.4, §21.2.4, §21.4.4, §22.1.4)
  fieldUnion := addFieldUnion Known.fPrototype (ATy.join ATy.anyObjTy ATy.nullTy) fieldUnion
  fieldOwners := markOwner Known.fPrototype false true false fieldOwners
  fieldUnion := addFieldUnion Known.fExtensible ATy.boolTy fieldUnion
  fieldOwners := markOwner Known.fExtensible false true false fieldOwners
  for (slotNm, slotTy) in [("DateValue", ATy.join ATy.integralNumTy ATy.nanTy),
                           ("BooleanData", ATy.boolTy),
                           ("NumberData", ATy.numTy),
                           ("BigIntData", ATy.bigTy),
                           ("StringData", ATy.strTy),
                           ("SymbolData", ATy.symTy)] do
    if let some fid := findField? d slotNm then
      if !fieldUnion.contains fid then
        fieldUnion := addFieldUnion fid slotTy fieldUnion
      fieldOwners := markOwner fid false true false fieldOwners

  -- Inherit Record fields along `SortDef.super`
  let mut recFields : Std.HashMap SortId (List (FieldId × ATy)) := {}
  let mut completeRecSchema : Std.HashMap SortId Bool := {}
  let partialVariantRecords := ["Property Descriptor", "PropertyDescriptor", "PrivateElement"]
  for sid in [0:d.sorts.size] do
    if recSet[sid]! || sid == Known.sComp then
      -- Gather all supersorts `sup` where `subFn sid sup`
      let mut merged : List (FieldId × ATy) := []
      let mut allSupersHaveTable := hasDirectRecTable.getD sid false
      if let some (some sd) := d.sortDefs[sid]? then
        for sup in sd.super do
          if !(hasDirectRecTable.getD sup false) && sup != Known.sRecord then
            -- Environment Record base has [[OuterEnv]] in prose (§9.1) rather than a `kind fields` table
            allSupersHaveTable := false
      for sup in [0:d.sorts.size] do
        if subFn sid sup then
          for (f, fty) in directRecFields.getD sup [] do
            -- Subsort field type overrides or refines supersort entry if repeated
            if sup == sid then
              merged := (merged.filter (·.1 != f)) ++ [(f, fty)]
            else if !merged.any (·.1 == f) then
              merged := merged ++ [(f, fty)]
      if !merged.isEmpty then
        recFields := recFields.insert sid merged
      let snm := d.sorts[sid]?.getD ""
      if allSupersHaveTable && !merged.isEmpty && !partialVariantRecords.contains snm then
        completeRecSchema := completeRecSchema.insert sid true

  -- Add `Environment Record.[[OuterEnv]] : Environment Record | null` (§9.1)
  if let (some envSid, some fOuter) := (findSort? d aliases "Environment Record", findField? d "OuterEnv") then
    let outerTy := ATy.join (ATy.recSortTy envSid) ATy.nullTy
    fieldUnion := addFieldUnion fOuter outerTy fieldUnion
    fieldOwners := markOwner fOuter true false false fieldOwners
    for sid in [0:d.sorts.size] do
      if subFn sid envSid then
        let cur := recFields.getD sid []
        if !cur.any (·.1 == fOuter) then
          recFields := recFields.insert sid ((fOuter, outerTy) :: cur)

  -- Compile algorithm signatures & SDO signatures
  let mut algSigs : Std.HashMap Nat CallableSig := {}
  for a in s.algs do
    algSigs := algSigs.insert (Src.algKey a.id) (compileHeader d sortTys subFn a.vars a.header)

  let mut sdoSigs : Array (Option CallableSig) := Array.replicate d.sdos.size none
  for i in [0:d.sdos.size] do
    if let some (some h) := d.sdoHeaders[i]? then
      let dummyVars := Array.ofFn (n := h.params.length + 4) fun idx => s!"arg{idx.1}"
      sdoSigs := sdoSigs.set! i (some (compileHeader d sortTys subFn dummyVars h))

  -- Grammar production tables
  let prodsById := s.gl.byId
  let mut mainProdsOfNt : Array (List ProdId) := Array.replicate d.nts.size []
  for pid in [0:prodsById.size] do
    if let some (some p) := prodsById[pid]? then
      if p.grammar != .annexB then
        let nt := p.rule.lhs.ctorIdx
        if nt < mainProdsOfNt.size then
          mainProdsOfNt := mainProdsOfNt.modify nt (· ++ [pid])

  return {
    src := s
    prog
    decls := d
    sortAliases := aliases
    subMat
    objSortSet := objSet
    recSortSet := recSet
    sortTys
    recFields
    completeRecSchema
    objSlots
    ctxComponents := ctxComps
    fieldUnionTy := fieldUnion
    fieldOwners
    imethodSigs
    abstractMethodSigs := absmethodSigs
    concreteMethods := s.methodMap
    algSigs
    sdoSigs
    prodsById
    mainProdsOfNt
  }

/-! Grammar child & SDO production lookups. -/

/-- Nonterminal children present in an expanded production `p`. -/
def presentNtChildren (p : Grammar.Prod) : List NtId :=
  match p.altOf with
  | none => []
  | some alt =>
    let rec go : List Grammar.Item → List Bool → List NtId
      | [], _ => []
      | .sym (.nt n _) true :: is, b :: bs => (if b then [n.ctorIdx] else []) ++ go is bs
      | .sym (.t _) true :: is, _ :: bs => go is bs
      | .sym (.nt n _) false :: is, bs => n.ctorIdx :: go is bs
      | .butNot (.nt n _) _ :: is, bs => n.ctorIdx :: go is bs
      | _ :: is, bs => go is bs
    go alt.rhs p.mask

/-- Abstract type of `Expr.child k nt` inside an SDO row keyed on `prods`. -/
def childTyInProds (S : Schema) (prods : List ProdId) (k : Nat) (nt : NtId) : ATy :=
  if prods.isEmpty then ATy.ntNodeTy nt
  else if k == 6 then ATy.ntNodeTy nt
  else
    let occIdx := if k == 7 then 3 else if k ≥ 3 then 0 else k
    let counts : List Bool := prods.filterMap fun pid =>
      (S.prodsById[pid]?).join.map fun p =>
        let kids := (presentNtChildren p).filter (· == nt)
        decide (kids.length > occIdx)
    if counts.isEmpty then ATy.ntNodeTy nt
    else if counts.all (· == true) then ATy.ntNodeTy nt
    else if counts.any (· == true) then ATy.join (ATy.ntNodeTy nt) ATy.absentTy
    else if k == 4 || k == 5 then ATy.absentTy
    else ATy.bot

/-- Check whether production `pid` can reach a defined row for SDO `s` (directly, by `sdoDefault`, or via §5.2.5 `chain`). -/
partial def prodReachableForSdo (S : Schema) (s : SdoId) (fuel : Nat) (pid : ProdId) : Bool :=
  if s == Known.sdoEarlyErrors then true
  else if (S.prog.sdoDefault s).isSome then true
  else if (S.prog.row s pid).isSome then true
  else if fuel == 0 then false
  else match S.prog.chain pid with
    | none => false
    | some childNt =>
      let childProds := S.mainProdsOfNt[childNt]?.getD []
      !childProds.isEmpty && childProds.any (prodReachableForSdo S s (fuel - 1))

end Schema

end Tools.Typecheck
