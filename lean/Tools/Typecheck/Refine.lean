module

public import Tools.Typecheck.Schema

@[expose] public section

/-!
# Flow-sensitive environment and path-condition refinement

Tracks abstract types of local variable slots (`Slot`) and 1-hop field/component paths
(`x[[F]]` / `component F of x`), refining both along `if`, `else_if`, `else`, `assert`,
short-circuit `and`/`or`, predicate tests (`is ty`, `is val`, `$Present`, `$HasSlot`, `$IsFinite`),
boolean helper calls (`IsCallable`, `IsConstructor`, `IsArray`, `IsPromise`, …), and numeric
comparisons (`x < 0`, `x == +∞`, …).
-/

namespace Tools.Typecheck

open Ecma

/-- Target path in an environment capable of flow-sensitive refinement: `x`, `x[[F]]`, or `child k |nt|`. -/
inductive Path where
  | slot (x : Slot)
  | field (x : Slot) (f : FieldId)
  | child (k : Nat) (nt : NtId)
  deriving BEq, Inhabited

def childOccIdx (k : Nat) : Nat :=
  if k == 7 then 3 else if k ≥ 3 then 0 else k

def Path.ofExpr? : Expr → Option Path
  | .var x | .bnd x => some (.slot x)
  | .field (.var x) f | .field (.bnd x) f => some (.field x f)
  | .component f (.var x) | .component f (.bnd x) => some (.field x f)
  | .child k nt => some (.child (childOccIdx k) nt)
  | .paren e => Path.ofExpr? e
  | _ => none

/-- Flow-sensitive abstract state at a program point. -/
structure AEnv where
  reachable : Bool := true
  slots : Array ATy := #[]
  /-- Productions of the enclosing SDO row (for `Path.child` base types). -/
  prods : List ProdId := []
  /-- Refined types for `(slot, field)` paths on the current branch. -/
  fields : List (Slot × FieldId × ATy) := []
  /-- Refined types for `child k |nt|` paths on the current branch. -/
  children : List (Nat × NtId × ATy) := []
  /-- Relational correlations `(p, y)`: if `p` is present (not `absent`/`missing`), then `y` is initialized (not `unbound`). -/
  initWhenPresent : List (Slot × Slot) := []
  /-- Lexical terminal tokens already ruled out for `child k |nt|`. -/
  excludedChildTerms : List (Nat × NtId × String) := []
  deriving BEq, Inhabited

namespace AEnv

def unreachable (n : Nat) : AEnv :=
  { reachable := false, slots := Array.replicate n ATy.bot }

def getSlot (env : AEnv) (x : Slot) : ATy :=
  if !env.reachable then ATy.bot
  else env.slots[x]?.getD ATy.unboundTy

def isDefinitelyAbsentOrMissing (t : ATy) : Bool :=
  let rest := ATy.diffWith (· == ·) 2 t (ATy.join ATy.absentTy ATy.missingTy)
  rest.isBot

def isDefinitelyPresent (t : ATy) : Bool :=
  !t.sc.absent && !t.sc.missing && !t.sc.unbound

def setSlot (env : AEnv) (x : Slot) (t : ATy) : AEnv :=
  if !env.reachable then env
  else Id.run do
    let mut slots' := if x < env.slots.size then env.slots.set! x t else env.slots
    -- If `x` is now definitely present, discharge any `(x, y)` correlation so `y` sheds `<unbound>`!
    if isDefinitelyPresent t then
      for (p, y) in env.initWhenPresent do
        if p == x && y < slots'.size then
          let yt := slots'[y]!
          if yt.sc.unbound then
            slots' := slots'.set! y (ATy.diffWith (· == ·) 1 yt ATy.unboundTy)
    -- Assigning `x` invalidates cached `x[[F]]` refinements and correlations mentioning `x`
    let fields' := env.fields.filter (·.1 != x)
    let corr' := env.initWhenPresent.filter fun (p, y) => p != x && y != x
    return { env with slots := slots', fields := fields', initWhenPresent := corr' }

def getFieldRefinement? (env : AEnv) (x : Slot) (f : FieldId) : Option ATy :=
  (env.fields.find? fun (s, g, _) => s == x && g == f).map (·.2.2)

def setFieldRefinement (env : AEnv) (x : Slot) (f : FieldId) (t : ATy) : AEnv :=
  if !env.reachable then env
  else
    let rest := env.fields.filter fun (s, g, _) => !(s == x && g == f)
    { env with fields := (x, f, t) :: rest }

def killField (env : AEnv) (f : FieldId) : AEnv :=
  { env with fields := env.fields.filter (·.2.1 != f) }

def getChildRefinement? (env : AEnv) (k : Nat) (nt : NtId) : Option ATy :=
  (env.children.find? fun (k0, nt0, _) => k0 == k && nt0 == nt).map (·.2.2)

def setChildRefinement (env : AEnv) (k : Nat) (nt : NtId) (t : ATy) : AEnv :=
  if !env.reachable then env
  else
    let rest := env.children.filter fun (k0, nt0, _) => !(k0 == k && nt0 == nt)
    { env with children := (k, nt, t) :: rest }

def holdsInitImplication (env : AEnv) (p y : Slot) : Bool :=
  !env.reachable ||
  env.initWhenPresent.contains (p, y) ||
  !(env.getSlot y).sc.unbound ||
  isDefinitelyAbsentOrMissing (env.getSlot p)

def join (a b : AEnv) : AEnv :=
  if !a.reachable then b
  else if !b.reachable then a
  else Id.run do
    let n := max a.slots.size b.slots.size
    let slots := Array.ofFn (n := n) fun ⟨i, _⟩ =>
      ATy.join (a.slots[i]?.getD ATy.unboundTy) (b.slots[i]?.getD ATy.unboundTy)
    -- Keep field and child refinements present in both branches
    let fields := a.fields.filterMap fun (x, f, t1) =>
      (b.getFieldRefinement? x f).map fun t2 => (x, f, ATy.join t1 t2)
    let children := a.children.filterMap fun (k, nt, t1) =>
      (b.getChildRefinement? k nt).map fun t2 => (k, nt, ATy.join t1 t2)
    -- Compute sound `(p, y)` correlations where `p` may be absent/missing and `y` may be unbound at the join
    let mut corr : List (Slot × Slot) := []
    let mut maybeAbsentSlots : List Slot := []
    let mut maybeUnboundSlots : List Slot := []
    for i in [0:n] do
      let ti := slots[i]!
      if ti.sc.absent || ti.sc.missing then
        maybeAbsentSlots := i :: maybeAbsentSlots
      if ti.sc.unbound then
        maybeUnboundSlots := i :: maybeUnboundSlots
    for p in maybeAbsentSlots do
      for y in maybeUnboundSlots do
        if p != y && holdsInitImplication a p y && holdsInitImplication b p y then
          corr := (p, y) :: corr
    let excl := a.excludedChildTerms.filter (b.excludedChildTerms.contains ·)
    return { reachable := true, slots, prods := a.prods, fields, children, initWhenPresent := corr, excludedChildTerms := excl }

end AEnv

/-! Field & component lookup against `Schema`. -/

structure FieldLookup where
  ty : ATy
  /-- True when no concrete value in `baseTy` can even carry `[[F]]`. -/
  disjointBase : Bool := false
  /-- Residual part of `baseTy` (e.g. `~empty~`, `undefined`, `null`) that cannot carry `[[F]]`. -/
  badResidual : ATy := ATy.bot
  /-- Specific Record sort missing `[[F]]` according to its complete table schema. -/
  missingOnRecSort : Option SortId := none
  deriving Inhabited

def lookupField (S : Schema) (baseRaw : ATy) (f : FieldId) : FieldLookup := Id.run do
  let base := baseRaw.asUsed
  if base.isTop || base.isBot then
    return { ty := S.fieldUnionTy.getD f ATy.top }

  let mut outTy : ATy := ATy.bot
  let mut validCarrier : Bool := false
  let mut missingSort : Option SortId := none

  -- 1. Completion Record fields: [[Type]], [[Value]], [[Target]]
  if base.compNormal.isSome || base.sc.abrupt != 0 then
    if f == Known.fType then
      validCarrier := true
      let mut es : List EnumId := []
      if base.compNormal.isSome then es := Known.eNormal :: es
      if (base.sc.abrupt &&& AbruptFlags.throw_) != 0 then es := Known.eThrow :: es
      if (base.sc.abrupt &&& AbruptFlags.return_) != 0 then es := Known.eReturn :: es
      if (base.sc.abrupt &&& AbruptFlags.break_) != 0 then es := (S.decls.enums.idxOf? "break" |>.getD 0) :: es
      if (base.sc.abrupt &&& AbruptFlags.continue_) != 0 then es := (S.decls.enums.idxOf? "continue" |>.getD 0) :: es
      outTy := ATy.join outTy (ATy.enumsTy es)
    else if f == Known.fValue then
      validCarrier := true
      if let some cn := base.compNormal then outTy := ATy.join outTy cn
      if base.sc.abrupt != 0 then
        outTy := ATy.join outTy ATy.langValTy
        if (base.sc.abrupt &&& (AbruptFlags.break_ ||| AbruptFlags.continue_)) != 0 then
          outTy := ATy.join outTy ATy.emptyEnumTy
    else if f == Known.fTarget then
      validCarrier := true
      outTy := ATy.join outTy (ATy.join ATy.strTy ATy.emptyEnumTy)

  -- 2. Symbol.[[Description]]
  if base.sc.sym && f == Known.fDescription then
    validCarrier := true
    outTy := ATy.join outTy (ATy.join ATy.strTy ATy.undefTy)

  -- 3. Objects (`obj[[Slot]]`)
  match base.objs with
  | .none => pure ()
  | .any =>
    validCarrier := true
    outTy := ATy.join outTy (S.fieldUnionTy.getD f ATy.top)
  | .sorts ss =>
    validCarrier := true
    let mut foundAny := false
    for sid in ss do
      if let some sls := S.objSlots[sid]? then
        if let some (_, fty) := sls.find? (·.1 == f) then
          outTy := ATy.join outTy fty
          foundAny := true
    if !foundAny then
      outTy := ATy.join outTy (S.fieldUnionTy.getD f ATy.top)

  -- 4. Anonymous Records (`record { [[F]]: T }`)
  if base.hasAnonRec then
    match base.anonFields.find? (·.1 == f) with
    | some (_, fty) =>
      validCarrier := true
      outTy := ATy.join outTy fty
    | none =>
      if base.anonFields.isEmpty then
        validCarrier := true
        outTy := ATy.join outTy (S.fieldUnionTy.getD f ATy.top)

  -- 5. Generic Record (`anyRec`)
  if base.sc.anyRec then
    validCarrier := true
    outTy := ATy.join outTy (S.fieldUnionTy.getD f ATy.top)
    -- `$IntrinsicObjects()` and `$ClauseProperties()` return schema-less Records whose `[[Object]]`, `[[Prototype]]`, `[[Get]]`, `[[Set]]` hold 0-based list indices (`00-decls.spectec:3806`)
    let fnm := S.decls.fields[f]?.getD ""
    if fnm == "Object" || fnm == "Prototype" || fnm == "Get" || fnm == "Set" then
      outTy := ATy.join outTy ATy.nonNegIntTy

  -- 6. Specific Record sorts (`recSorts`)
  let realmIntrinsics := f == Known.fIntrinsics
  if !base.recSorts.isEmpty then
    for sid in base.recSorts do
      let snm := S.decls.sorts[sid]?.getD ""
      if snm == "Realm Record" && S.decls.fields[f]?.any (·.startsWith "%") then
        -- `realm.[[Intrinsics]].[[%Array.prototype%]]` or intrinsic field lookup
        validCarrier := true
        outTy := ATy.join outTy ATy.anyObjTy
      else match S.recFields[sid]? with
        | some fs =>
          match fs.find? (·.1 == f) with
          | some (_, fty) =>
            validCarrier := true
            outTy := ATy.join outTy fty
          | none =>
            -- Check whether any subsort of `sid` defines `f` (downcasting field access, e.g. `Module Record` -> `[[Status]]` after implicit check, or `Environment Record` -> subsort field)
            let mut subFound := false
            for subId in [0:S.decls.sorts.size] do
              if subId != sid && S.subSort subId sid then
                if let some subFs := S.recFields[subId]? then
                  if let some (_, fty) := subFs.find? (·.1 == f) then
                    validCarrier := true
                    subFound := true
                    outTy := ATy.join outTy fty
            if !subFound then
              if S.completeRecSchema.getD sid false && !realmIntrinsics then
                missingSort := some sid
              else
                validCarrier := true
                outTy := ATy.join outTy (S.fieldUnionTy.getD f ATy.top)
        | none =>
          -- Record sort without a `kind fields` table (e.g. `Intrinsics` record or `MatchState`)
          validCarrier := true
          if S.decls.fields[f]?.any (·.startsWith "%") then
            outTy := ATy.join outTy ATy.anyObjTy
          else
            outTy := ATy.join outTy (S.fieldUnionTy.getD f ATy.top)

  -- Compute residual non-carrier variants on `base` (e.g. `~empty~`, `undefined`, `null`, `Number`, `String`, `Boolean`, `Data Block`, `List`)
  let badScalars : ScalarFlags := {
    unbound := base.sc.unbound
    absent := base.sc.absent
    undef := base.sc.undef
    null_ := base.sc.null_
    bools := base.sc.bools
    str := base.sc.str
    sym := if f == Known.fDescription then false else base.sc.sym
    nums := base.sc.nums
    big := base.sc.big
    maths := base.sc.maths
    blocks := base.sc.blocks
    charSet := base.sc.charSet
    leafNode := base.sc.leafNode
    closures := base.sc.closures
    abrupt := if f == Known.fType || f == Known.fValue || f == Known.fTarget then 0 else base.sc.abrupt
    metas := base.sc.metas
  }
  let badComp := if f == Known.fType || f == Known.fValue || f == Known.fTarget then none else base.compNormal
  let badResidual : ATy := .mk badScalars base.enums .none [] [] [] false base.listElem base.nodes badComp

  if !validCarrier then
    return { ty := S.fieldUnionTy.getD f ATy.top, disjointBase := true, badResidual, missingOnRecSort := missingSort }
  return { ty := if outTy.isBot then S.fieldUnionTy.getD f ATy.top else outTy
           disjointBase := false
           badResidual
           missingOnRecSort := missingSort }

/-! Singleton mask for sound negative value narrowing (`x is not val {v}`). -/

def singletonMask (d : Decls) : Expr → ATy
  | .val .undefined => ATy.undefTy
  | .val .null => ATy.nullTy
  | .val .true => ATy.trueTy
  | .val .false => ATy.falseTy
  | .val (.nan _) => ATy.nanTy
  | .val (.num sg .inf .f) => ATy.numTy (if sg == .minus then NumFlags.negInf else NumFlags.posInf)
  | .val (.num sg (.num (.dec 0)) .f) => ATy.numTy (if sg == .minus then NumFlags.negZero else NumFlags.posZero)
  | .math sg .inf => if sg == .minus then ATy.negInfMathTy else ATy.posInfMathTy
  | .math _ (.num (.dec 0)) | .math _ (.num (.hex 0 _)) => ATy.zeroMathTy
  | .enum e => ATy.enumTy e
  | .data .absent => ATy.absentTy
  | .paren e => singletonMask d e
  | _ =>
    let _ := d
    ATy.bot

/-- Sound negative type mask: types whose complement can be safely subtracted on `is not ty {T}`. -/
def subtractableTyMask (S : Schema) : TyExpr → ATy
  | .sort [] s =>
    let nm := S.decls.sorts[s]?.getD ""
    if s == Known.sUndefined || nm == "Undefined" ||
       s == Known.sNull || nm == "Null" ||
       s == Known.sBoolean || s == Known.sString || s == Known.sSymbol ||
       s == Known.sNumber || nm == "NaN" || nm == "integral Number" ||
       s == Known.sBigInt || s == Known.sMath || s == Known.sXMath || s == Known.sInteger ||
       s == Known.sObject || nm == "object" ||
       s == Known.sList || nm == "CharSet" || nm == "Data Block" || nm == "Shared Data Block" ||
       s == Known.sNode || s == Known.sClosure ||
       s == Known.sComp || s == Known.sNormalComp || s == Known.sAbruptComp ||
       s == Known.sThrowComp || s == Known.sReturnComp ||
       nm == "break completion" || nm == "continue completion" ||
       s == Known.sLangValue || s == Known.sPropKey || nm == "empty" ||
       S.recSortSet[s]! then
      S.sortTys[s]?.getD ATy.bot
    else if S.objSortSet[s]! then
      -- Only subtract an Object subsort if it is a concrete exotic/instance sort, leaving general Object intact
      ATy.objSortTy s
    else ATy.bot
  | .sort [m] s =>
    let mnm := S.decls.sorts[m]?.getD ""
    let snm := S.decls.sorts[s]?.getD ""
    if mnm == "finite" && (s == Known.sNumber || snm == "time value" || s == Known.sMath || s == Known.sXMath) then
      Schema.compileSortWithMods S.decls S.sortTys [m] s
    else ATy.bot
  | .value v => singletonMask S.decls v
  | .union ts => ATy.joinList (ts.map (subtractableTyMask S))
  | .completion none => ATy.normalCompTy ATy.top
  | .completion (some _) => ATy.bot
  | _ => ATy.bot

/-! Path reading & writing helpers on `AEnv`. -/

def readPath (S : Schema) (env : AEnv) : Path → ATy
  | .slot x => env.getSlot x
  | .field x f =>
    match env.getFieldRefinement? x f with
    | some t => t
    | none => (lookupField S (env.getSlot x) f).ty
  | .child occ nt =>
    match env.getChildRefinement? occ nt with
    | some t => t
    | none => S.childTyInProds env.prods (if occ == 3 then 7 else occ) nt

def writePath (env : AEnv) (p : Path) (t : ATy) : AEnv :=
  if !env.reachable then env
  else if t.isBot then AEnv.unreachable env.slots.size
  else match p with
    | .slot x => env.setSlot x t
    | .field x f => env.setFieldRefinement x f t
    | .child k nt => env.setChildRefinement k nt t

/-- Refine a boolean helper call `f(x)` (`IsCallable`, `IsConstructor`, `IsArray`, `IsPromise`, `@sort-*`). -/
def narrowHelperCall (S : Schema) (env : AEnv) (a : AlgId) (args : List Expr) : Option (AEnv × AEnv) :=
  match args with
  | [arg] =>
    match Path.ofExpr? arg with
    | none => none
    | some path =>
      let cur := (readPath S env path).asUsed
      let cname := S.decls.clauses[a.clause]?.getD ""
      if cname == "sec-issuperreference" then
        match path, Schema.findField? S.decls "ThisValue" with
        | .slot x, some fThis =>
          let fPath := Path.field x fThis
          let fCur := (readPath S env fPath).asUsed
          some (writePath env fPath (S.diff fCur (ATy.enumTy Known.eEmpty)),
                writePath env fPath (S.meet fCur (ATy.enumTy Known.eEmpty)))
        | _, _ => none
      else
        let posMask? : Option ATy :=
          if cname == "sec-iscallable" || cname == "sort-function-object" then
            (Schema.findSort? S.decls S.sortAliases "function object").map ATy.objSortTy <|> some ATy.anyObjTy
          else if cname == "sec-isconstructor" || cname == "sort-constructor" then
            (Schema.findSort? S.decls S.sortAliases "constructor").map ATy.objSortTy <|> some ATy.anyObjTy
          else if cname == "sec-isarray" || cname == "sort-Array" then
            (Schema.findSort? S.decls S.sortAliases "Array").map ATy.objSortTy <|> some ATy.anyObjTy
          else if cname == "sec-ispromise" then
            (Schema.findSort? S.decls S.sortAliases "Promise").map ATy.objSortTy <|> some ATy.anyObjTy
          else if cname == "sec-ispropertykey" then
            some ATy.propKeyTy
          else if cname == "sec-isintegralnumber" || cname == "sort-integral-Number" then
            some ATy.integralNumTy
          else if cname.startsWith "sort-" then
            let tail := (cname.drop 5).toString
            let sortNm := tail.replace "-" " "
            (Schema.findSort? S.decls S.sortAliases sortNm <|> Schema.findSort? S.decls S.sortAliases tail).bind
              fun sid => S.sortTys[sid]?
          else none
        posMask?.map fun mask =>
          let tTy := S.meet cur mask
          let tTy := if tTy.isBot && !cur.isBot then mask else tTy
          (writePath env path tTy, env)
  | _ => none

/-! Narrow `AEnv` along a single predicate `Pred` on `subj`. -/

def narrowOnePred (S : Schema) (evalExpr : AEnv → Expr → ATy) (env : AEnv) (subj : Expr) (pr : Pred) :
    AEnv × AEnv :=
  if !env.reachable then (env, env)
  else
    let flip (pair : AEnv × AEnv) (neg : Bool) : AEnv × AEnv :=
      if neg then (pair.2, pair.1) else pair
    match pr with
    | .isVal neg nei vs =>
      let effNeg := neg != nei
      match Path.ofExpr? subj with
      | some path =>
        let raw := readPath S env path
        -- Unless comparing against `absent`, reading `x` uses `Val.used`
        let cur := raw.asUsed
        let valTy := ATy.joinList (vs.map (evalExpr env))
        let posTy :=
          let m := S.meet cur valTy
          if m.isBot && cur.isTop then valTy else m
        let singleMask := ATy.joinList (vs.map (singletonMask S.decls))
        let negTy := S.diff cur singleMask
        -- Special case: `comp[[Type]] is val {~normal~}` narrows `comp` itself!
        let (tEnv, fEnv) := (writePath env path posTy, writePath env path negTy)
        let (tEnv, fEnv) := match path, vs with
          | .field x f, [.enum e] =>
            if f == Known.fType then
              let cx := (env.getSlot x).asUsed
              if cx.mayBeComp && !cx.isTop then
                if e == Known.eNormal then
                  let onlyNorm := match cx.compNormal with | some cn => ATy.normalCompTy cn | none => ATy.bot
                  let onlyAbr := ATy.abruptCompTy cx.sc.abrupt
                  (tEnv.setSlot x onlyNorm, fEnv.setSlot x onlyAbr)
                else if e == Known.eThrow then
                  let withoutThrow := .mk { cx.sc with abrupt := cx.sc.abrupt &&& (AbruptFlags.throw_ ^^^ 0xFF) }
                    cx.enums cx.objs cx.objSlots cx.recSorts cx.anonFields cx.hasAnonRec cx.listElem cx.nodes cx.compNormal
                  (tEnv.setSlot x ATy.throwCompTy, fEnv.setSlot x withoutThrow)
                else (tEnv, fEnv)
              else (tEnv, fEnv)
            else (tEnv, fEnv)
          | .child occ nt, [.call (.alg a) [.term tok]] =>
            if S.decls.clauses[a.clause]? == some "ph-token" then
              let excl' := if env.excludedChildTerms.contains (occ, nt, tok) then env.excludedChildTerms
                           else (occ, nt, tok) :: env.excludedChildTerms
              let exhausted : Bool := match S.prog.alts nt with
                | some allAlts => !allAlts.isEmpty && allAlts.all fun
                  | .text alt => excl'.contains (occ, nt, alt)
                  | .cp _ => false
                | none => false
              let fEnv' := if exhausted then AEnv.unreachable env.slots.size
                           else { env with excludedChildTerms := excl' }
              (env, fEnv')
            else (tEnv, fEnv)
          | _, _ => (tEnv, fEnv)
        flip (tEnv, fEnv) effNeg
      | none =>
        -- Check `helper(x) is val {true}` / `is val {false}`
        match subj, vs with
        | .call (.alg a) args, [.val .true] =>
          match narrowHelperCall S env a args with
          | some pair => flip pair effNeg
          | none => (env, env)
        | .call (.alg a) args, [.val .false] =>
          match narrowHelperCall S env a args with
          | some (tE, fE) => flip (fE, tE) effNeg
          | none => (env, env)
        | _, _ => (env, env)

    | .isTy neg nei ts =>
      let effNeg := neg != nei
      match Path.ofExpr? subj with
      | none => (env, env)
      | some path =>
        let cur := (readPath S env path).asUsed
        let target := ATy.joinList (ts.map (Schema.compileTy S.decls S.sortTys S.subSort))
        let posTy :=
          let m := S.meet cur target
          if m.isBot && (cur.isTop || (!cur.objs.isEmpty && !target.objs.isEmpty) ||
                         ((cur.sc.anyRec || !cur.recSorts.isEmpty) && (target.sc.anyRec || !target.recSorts.isEmpty))) then
            target
          else m
        let subMask := ATy.joinList (ts.map (subtractableTyMask S))
        let negTy := S.diff cur subMask
        flip (writePath env path posTy, writePath env path negTy) effNeg

    | .call (.prim q) args neg =>
      match Path.ofExpr? subj with
      | none => (env, env)
      | some path =>
        let raw := readPath S env path
        if q == Known.pPresent then
          let posTy := S.diff raw (ATy.join ATy.absentTy ATy.missingTy)
          let negTy := S.meet raw (ATy.join ATy.absentTy ATy.missingTy)
          flip (writePath env path posTy, writePath env path negTy) neg
        else
          let cur := raw.asUsed
          if (q == Known.pHasSlot || q == Known.pHasMethod) then
            let slotIds := match args with | [.fieldName f] => [f] | _ => []
            let objPart := S.meet cur ATy.anyObjTy
            let posTy := match objPart with
              | .mk sc en ob sl rs af ha le nd cn =>
                let ob' := if ob.isEmpty && cur.isTop then .any else ob
                .mk sc en ob' (setUnion sl slotIds) rs af ha le nd cn
            flip (writePath env path posTy, env) neg
          else if q == Known.pHasField then
            let recMask := ATy.join ATy.anyRecTy ATy.anyCompTy
            let posTy := if cur.isTop then recMask else S.meet cur recMask
            flip (writePath env path posTy, env) neg
          else if q == Known.pIsFinite then
            let posSc := { cur.sc with
              nums := cur.sc.nums &&& NumFlags.finite
              maths := cur.sc.maths &&& MathFlags.real }
            let negSc := { cur.sc with
              nums := cur.sc.nums &&& (NumFlags.inf ||| NumFlags.nan)
              maths := cur.sc.maths &&& MathFlags.inf }
            let posTy := .mk posSc cur.enums cur.objs cur.objSlots cur.recSorts cur.anonFields cur.hasAnonRec cur.listElem cur.nodes cur.compNormal
            let negTy := .mk negSc cur.enums cur.objs cur.objSlots cur.recSorts cur.anonFields cur.hasAnonRec cur.listElem cur.nodes cur.compNormal
            flip (writePath env path posTy, writePath env path negTy) neg
          else if q == Known.pIsEmpty then
            -- `$IsEmpty` holds on empty List, empty String, or empty CharSet (NOT `~empty~`, unless `@sort-empty`)
            (env, env)
          else if q == Known.pIsDataBlock then
            flip (writePath env path (S.meet cur (ATy.blockTy BlockFlags.plain)),
                  writePath env path (S.diff cur (ATy.blockTy BlockFlags.plain))) neg
          else if q == Known.pIsSharedDataBlock then
            flip (writePath env path (S.meet cur ATy.sharedBlockTy),
                  writePath env path (S.diff cur ATy.sharedBlockTy)) neg
          else if q == Known.pIsCharSet then
            flip (writePath env path (S.meet cur ATy.charSetTy),
                  writePath env path (S.diff cur ATy.charSetTy)) neg
          else (env, env)

    | .call (.alg a) args neg =>
      match narrowHelperCall S env a (args ++ [subj]) with
      | some (tE, fE) => if neg then (fE, tE) else (tE, fE)
      | none => (env, env)

/-! Narrow `AEnv` along relational conditions (`==`, `!=`, `<`, `<=`, `>`, `>=`). -/

def narrowRel (S : Schema) (evalExpr : AEnv → Expr → ATy) (env : AEnv) (op : RelOp) (a b : Expr) : AEnv × AEnv :=
  if !env.reachable then (env, env)
  else match Path.ofExpr? a with
    | none => (env, env)
    | some path =>
      let cur := (readPath S env path).asUsed
      let sm := singletonMask S.decls b
      let bTy := (evalExpr env b).asUsed
      let rhsFiniteMath := bTy.sc.maths != 0 && (bTy.sc.maths &&& MathFlags.inf) == 0 && bTy.sc.nums == 0
      match op with
      | .eq =>
        if !sm.isBot then
          (writePath env path (S.meet cur sm), writePath env path (S.diff cur sm))
        else (env, env)
      | .ne =>
        if !sm.isBot then
          (writePath env path (S.diff cur sm), writePath env path (S.meet cur sm))
        else (env, env)
      | .lt =>
        if sm == ATy.zeroMathTy && cur.sc.maths != 0 then
          let posM := cur.sc.maths &&& (MathFlags.negInt ||| MathFlags.nonInt ||| MathFlags.negInf)
          let negM := cur.sc.maths &&& (MathFlags.zero ||| MathFlags.posInt ||| MathFlags.nonInt ||| MathFlags.posInf)
          (writePath env path (.mk { cur.sc with maths := posM } cur.enums cur.objs cur.objSlots cur.recSorts cur.anonFields cur.hasAnonRec cur.listElem cur.nodes cur.compNormal),
           writePath env path (.mk { cur.sc with maths := negM } cur.enums cur.objs cur.objSlots cur.recSorts cur.anonFields cur.hasAnonRec cur.listElem cur.nodes cur.compNormal))
        else if rhsFiniteMath && cur.sc.maths != 0 then
          let posM := cur.sc.maths &&& (MathFlags.posInf ^^^ 0xFF)
          (writePath env path (.mk { cur.sc with maths := posM } cur.enums cur.objs cur.objSlots cur.recSorts cur.anonFields cur.hasAnonRec cur.listElem cur.nodes cur.compNormal), env)
        else (env, env)
      | .ge =>
        if sm == ATy.zeroMathTy && cur.sc.maths != 0 then
          let posM := cur.sc.maths &&& (MathFlags.zero ||| MathFlags.posInt ||| MathFlags.nonInt ||| MathFlags.posInf)
          let negM := cur.sc.maths &&& (MathFlags.negInt ||| MathFlags.nonInt ||| MathFlags.negInf)
          (writePath env path (.mk { cur.sc with maths := posM } cur.enums cur.objs cur.objSlots cur.recSorts cur.anonFields cur.hasAnonRec cur.listElem cur.nodes cur.compNormal),
           writePath env path (.mk { cur.sc with maths := negM } cur.enums cur.objs cur.objSlots cur.recSorts cur.anonFields cur.hasAnonRec cur.listElem cur.nodes cur.compNormal))
        else if rhsFiniteMath && cur.sc.maths != 0 then
          let posM := cur.sc.maths &&& (MathFlags.negInf ^^^ 0xFF)
          let negM := cur.sc.maths &&& (MathFlags.posInf ^^^ 0xFF)
          (writePath env path (.mk { cur.sc with maths := posM } cur.enums cur.objs cur.objSlots cur.recSorts cur.anonFields cur.hasAnonRec cur.listElem cur.nodes cur.compNormal),
           writePath env path (.mk { cur.sc with maths := negM } cur.enums cur.objs cur.objSlots cur.recSorts cur.anonFields cur.hasAnonRec cur.listElem cur.nodes cur.compNormal))
        else (env, env)
      | .gt =>
        if sm == ATy.zeroMathTy && cur.sc.maths != 0 then
          let posM := cur.sc.maths &&& (MathFlags.posInt ||| MathFlags.nonInt ||| MathFlags.posInf)
          let negM := cur.sc.maths &&& (MathFlags.zero ||| MathFlags.negInt ||| MathFlags.nonInt ||| MathFlags.negInf)
          (writePath env path (.mk { cur.sc with maths := posM } cur.enums cur.objs cur.objSlots cur.recSorts cur.anonFields cur.hasAnonRec cur.listElem cur.nodes cur.compNormal),
           writePath env path (.mk { cur.sc with maths := negM } cur.enums cur.objs cur.objSlots cur.recSorts cur.anonFields cur.hasAnonRec cur.listElem cur.nodes cur.compNormal))
        else if rhsFiniteMath && cur.sc.maths != 0 then
          let posM := cur.sc.maths &&& (MathFlags.negInf ^^^ 0xFF)
          let negM := cur.sc.maths &&& (MathFlags.posInf ^^^ 0xFF)
          (writePath env path (.mk { cur.sc with maths := posM } cur.enums cur.objs cur.objSlots cur.recSorts cur.anonFields cur.hasAnonRec cur.listElem cur.nodes cur.compNormal),
           writePath env path (.mk { cur.sc with maths := negM } cur.enums cur.objs cur.objSlots cur.recSorts cur.anonFields cur.hasAnonRec cur.listElem cur.nodes cur.compNormal))
        else (env, env)
      | .le =>
        if sm == ATy.zeroMathTy && cur.sc.maths != 0 then
          let posM := cur.sc.maths &&& (MathFlags.zero ||| MathFlags.negInt ||| MathFlags.nonInt ||| MathFlags.negInf)
          let negM := cur.sc.maths &&& (MathFlags.posInt ||| MathFlags.nonInt ||| MathFlags.posInf)
          (writePath env path (.mk { cur.sc with maths := posM } cur.enums cur.objs cur.objSlots cur.recSorts cur.anonFields cur.hasAnonRec cur.listElem cur.nodes cur.compNormal),
           writePath env path (.mk { cur.sc with maths := negM } cur.enums cur.objs cur.objSlots cur.recSorts cur.anonFields cur.hasAnonRec cur.listElem cur.nodes cur.compNormal))
        else if rhsFiniteMath && cur.sc.maths != 0 then
          let posM := cur.sc.maths &&& (MathFlags.posInf ^^^ 0xFF)
          let negM := cur.sc.maths &&& (MathFlags.negInf ^^^ 0xFF)
          (writePath env path (.mk { cur.sc with maths := posM } cur.enums cur.objs cur.objSlots cur.recSorts cur.anonFields cur.hasAnonRec cur.listElem cur.nodes cur.compNormal),
           writePath env path (.mk { cur.sc with maths := negM } cur.enums cur.objs cur.objSlots cur.recSorts cur.anonFields cur.hasAnonRec cur.listElem cur.nodes cur.compNormal))
        else (env, env)

/-! Full short-circuit `Cond` refinement. -/

partial def narrowCond (S : Schema) (evalExpr : AEnv → Expr → ATy) (env : AEnv) : Cond → AEnv × AEnv
  | .paren c => narrowCond S evalExpr env c
  | .pass _ => (env, env)
  | .alg _ => (env, env)
  | .expr e =>
    let ty := (evalExpr env e).asUsed
    if ty == ATy.trueTy then (env, AEnv.unreachable env.slots.size)
    else if ty == ATy.falseTy then (AEnv.unreachable env.slots.size, env)
    else match e with
      | .call (.alg a) args => (narrowHelperCall S env a args).getD (env, env)
      | .un .not inner =>
        let (tE, fE) := narrowCond S evalExpr env (.expr inner)
        (fE, tE)
      | _ => (env, env)
  | .rel op a b => narrowRel S evalExpr env op a b
  | .preds subj p [] => narrowOnePred S evalExpr env subj p
  | .preds subj p ((j, q) :: rest) =>
    -- Group left-associatively respecting `and` / `or`
    match j with
    | .and => narrowCond S evalExpr env (.and [.preds subj p [], .preds subj q rest])
    | .or  => narrowCond S evalExpr env (.or  [.preds subj p [], .preds subj q rest])
  | .and [] => (env, AEnv.unreachable env.slots.size)
  | .and (c :: cs) =>
    let (t1, f1) := narrowCond S evalExpr env c
    let (tRest, fRest) := narrowCond S evalExpr t1 (.and cs)
    (tRest, AEnv.join f1 fRest)
  | .or [] => (AEnv.unreachable env.slots.size, env)
  | .or (c :: cs) =>
    let (t1, f1) := narrowCond S evalExpr env c
    let (tRest, fRest) := narrowCond S evalExpr f1 (.or cs)
    (AEnv.join t1 tRest, fRest)

end Tools.Typecheck
