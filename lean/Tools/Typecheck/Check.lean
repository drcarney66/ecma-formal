module

public import Tools.Typecheck.Refine
public import Ecma.Notation.Print.SpecTec

@[expose] public section

/-!
# Flow-sensitive specification type and invariant checker

Analyzes all algorithms (`Alg`), syntax-directed rows (`SdoRow`), Abstract Closure literals (`CloLit`),
early-error rules (`EarlyRow`), method signature tables, and SDO production coverage in `Ecma.Spec.src`.
-/

namespace Tools.Typecheck

open Ecma

inductive Severity where
  | error
  | warning
  deriving BEq, Inhabited

namespace Severity
  def str : Severity → String
    | .error => "error"
    | .warning => "warning"
end Severity

structure Diagnostic where
  sev : Severity
  category : String
  clause : String
  unitName : String
  step : String
  message : String
  snippet : String := ""
  deriving Inhabited

/-- Format a 1-based step path (`1.a.ii.`) following ECMA-262 §5.2 conventions. -/
def formatStepPath (p : List Nat) : String :=
  let toAlpha (n : Nat) : String :=
    if n == 0 then "?"
    else String.singleton (Char.ofNat ('a'.toNat + ((n - 1) % 26)))
  let toRoman (n : Nat) : String :=
    let vals := [(10, "x"), (9, "ix"), (5, "v"), (4, "iv"), (1, "i")]
    let rec go : Nat → Nat → String
      | 0, _ => ""
      | fuel + 1, rem =>
        if rem == 0 then ""
        else match vals.find? (fun (v, _) => rem ≥ v) with
          | some (v, sym) => sym ++ go fuel (rem - v)
          | none => ""
    if n == 0 then "?" else go 32 n
  let parts := p.zipIdx.map fun (idx1, depth) =>
    match depth % 3 with
    | 0 => toString idx1
    | 1 => toAlpha idx1
    | _ => toRoman idx1
  if parts.isEmpty then "-" else ".".intercalate parts

/-! Primitive return types and argument domain checks. -/

def primReturnTy (S : Schema) (p : PrimId) (argExprs : List Expr) (argTys : List ATy) : ATy :=
  let d := S.decls
  let pname := d.prims[p]?.getD ""
  if p == Known.pF || p == Known.pNegative && argTys.head?.any (·.sc.nums != 0) then ATy.numTy
  else if p == Known.pNumberFor then
    match argExprs with
    | .data (.choice 1) :: _ => ATy.bigTy
    | _ => ATy.numTy
  else if p == Known.pBigIntFor || p == Known.pZ then ATy.bigTy
  else if p == Known.pR then
    match argTys with
    | [x] =>
      let u := x.asUsed
      if !u.isTop && (u.sc.nums != 0 || u.sc.big) &&
         (u.sc.nums &&& (NumFlags.finiteNonInt ||| NumFlags.inf ||| NumFlags.nan)) == 0 &&
         u.sc.maths == 0 then
        ATy.intTy
      else ATy.mathTy
    | _ => ATy.mathTy
  else if p == Known.pXMath then ATy.xmathTy
  else if p == Known.pAbs then
    match argTys with
    | [x] =>
      let u := x.asUsed
      if !u.isTop && u.sc.maths != 0 && (u.sc.maths &&& (MathFlags.nonInt ||| MathFlags.inf)) == 0 && u.sc.nums == 0 then
        ATy.nonNegIntTy
      else if !u.isTop && u.sc.maths != 0 && (u.sc.maths &&& MathFlags.inf) == 0 && u.sc.nums == 0 then
        ATy.mathTy (MathFlags.zero ||| MathFlags.posInt ||| MathFlags.nonInt)
      else ATy.mathTy
    | _ => ATy.mathTy
  else if p == Known.pPi || p == Known.pLn || p == Known.pLog10 ||
          p == Known.pLog2 || p == Known.pMathFn || pname == "ReplaceDigitsAfter" then
    ATy.mathTy
  else if pname == "implementation-approximated" then
    ATy.numTy
  else if p == Known.pFloor || p == Known.pTruncate || p == Known.pRemainder ||
          p == Known.pBitwise || p == Known.pTimeConst || p == Known.pDecimalExponent ||
          p == Known.pNumberDigitsExponent || p == Known.pYearFromTimeOf || p == Known.pFirstDayOf ||
          pname == "Int32FromBitString" then
    ATy.intTy
  else if p == Known.pNumberDigitsCount || p == Known.pNumberDigitsSignificand then
    ATy.posIntTy
  else if p == Known.pLength || p == Known.pListLen || p == Known.pStrLen ||
          p == Known.pCount || p == Known.pCodePointCount || p == Known.pClosureArity ||
          p == Known.pCodeUnit || p == Known.pUnitAt || p == Known.pNumericValue ||
          p == Known.pFirstUnit || p == Known.pUnitOrPointOf || p == Known.pCodePointMatched ||
          pname == "Char" || pname == "CharValue" || pname == "CountLeadingZeros32" ||
          pname == "HexValue" || pname == "IndexOfFirstNonDigit" || pname == "InputIndexOf" ||
          pname == "IntegerPower" || pname == "LeadingOneBits" || pname == "NaNEncoding" ||
          pname == "SignificantDigitCount" || pname == "UTF8Decode" ||
          pname == "nondeterministic byte" then
    ATy.nonNegIntTy
  else if pname == "NumberCeil" || pname == "NumberFloor" || pname == "NumberRound" || pname == "NumberTrunc" then
    ATy.integralNumTy
  else if p == Known.pMin || p == Known.pMax then
    ATy.joinList (argTys.map (·.asUsed))
  else if p == Known.pClamp then
    match argTys with
    | [x, lo, hi] =>
      let ux := x.asUsed
      let ulo := lo.asUsed
      let uhi := hi.asUsed
      if !ux.isTop && !ulo.isTop && !uhi.isTop &&
         (ux.sc.maths &&& MathFlags.nonInt) == 0 &&
         (ulo.sc.maths &&& (MathFlags.negInt ||| MathFlags.nonInt ||| MathFlags.inf)) == 0 &&
         (uhi.sc.maths &&& (MathFlags.negInt ||| MathFlags.nonInt ||| MathFlags.inf)) == 0 &&
         ux.sc.nums == 0 && ulo.sc.nums == 0 && uhi.sc.nums == 0 then
        ATy.nonNegIntTy
      else if !ux.isTop && !ulo.isTop && !uhi.isTop &&
              (ux.sc.maths &&& MathFlags.nonInt) == 0 &&
              (ulo.sc.maths &&& (MathFlags.nonInt ||| MathFlags.inf)) == 0 &&
              (uhi.sc.maths &&& (MathFlags.nonInt ||| MathFlags.inf)) == 0 &&
              ux.sc.nums == 0 && ulo.sc.nums == 0 && uhi.sc.nums == 0 then
        ATy.intTy
      else ATy.joinList [ux, ulo, uhi]
    | _ => ATy.mathTy
  else if pname == "implementation-defined choice" then
    ATy.joinList (argTys.map (·.asUsed))
  else if p == Known.pNegative then
    match argTys with
    | [x] =>
      let u := x.asUsed
      if u.sc.nums != 0 && u.sc.maths == 0 && !u.sc.big then ATy.numTy
      else if u.sc.big && u.sc.maths == 0 && u.sc.nums == 0 then ATy.bigTy
      else if u.sc.maths != 0 && u.sc.nums == 0 && !u.sc.big then
        if (u.sc.maths &&& MathFlags.nonInt) == 0 && (u.sc.maths &&& MathFlags.inf) == 0 then ATy.intTy else ATy.xmathTy
      else ATy.top
    | _ => ATy.top
  else if p == Known.pEmptyString || p == Known.pConcat || p == Known.pStrOfUnits ||
          p == Known.pStringRepeat || p == Known.pSubstring || p == Known.pIntToRadix ||
          p == Known.pUnicodeNormalize || p == Known.pNativeFunctionSource || p == Known.pEscapePattern ||
          p == Known.pSystemTimeZoneString || p == Known.pTimeZoneNameSuffix || p == Known.pPrimaryTimeZoneId ||
          pname == "DateTimeString" || pname == "ListSeparator" || pname == "RepeatString" ||
          pname == "RepeatToLength" || pname == "ReplaceCodeUnit" ||
          pname == "SpecifiedPropertyName" || pname == "ToStringDigits" then
    ATy.strTy
  else if p == Known.pNewSymbol || p == Known.pWellKnownSymbol then
    ATy.symTy
  else if p == Known.pAppend || p == Known.pPrepend || p == Known.pInsert ||
          p == Known.pRemoveElem || p == Known.pRemoveFirst || p == Known.pRemoveLast ||
          p == Known.pReverse || p == Known.pReplaceElem || p == Known.pSetAdd ||
          p == Known.pStoreBytes || p == Known.pSetAllBytes ||
          p == Known.pOwnCreate || p == Known.pOwnReplace || p == Known.pOwnSetAttribute ||
          p == Known.pOwnRemove || p == Known.pAddBinding || p == Known.pRemoveBinding ||
          p == Known.pDebuggerAction || p == Known.pDiscardContextResources ||
          p == Known.pAcquireCriticalSection || p == Known.pReleaseCriticalSection ||
          p == Known.pSetEvaluationSteps || p == Known.pSetFieldNamed ||
          p == Known.pHostInitializeBuiltinContext || p == Known.pHostGlobalProperties ||
          p == Known.pHostReportCleanupError || p == Known.pHostReportErrors ||
          p == Known.pHostPrepareCallJobCallback || p == Known.pHostCleanupCallJobCallback ||
          p == Known.pHostExtendIntrinsics || p == Known.pHostExtendObject ||
          p == Known.pSwitchToAgent || p == Known.pWakeAgent || p == Known.pSuspendAgentUntil ||
          p == Known.pSpinWaitHint || p == Known.pAgentPrepareJob || p == Known.pAgentCleanupJob ||
          pname == "ConvertProperty" || pname == "CreateOwnProperty" ||
          pname == "Remove" || pname == "RemoveOwnProperty" || pname == "SetPropertyAttribute" ||
          pname == "ZeroFill" then
    ATy.unusedTy
  else if p == Known.pPresent || p == Known.pHasField || p == Known.pHasSlot ||
          p == Known.pHasMethod || p == Known.pHasSlots || p == Known.pHasNoFields ||
          p == Known.pOwnHas || p == Known.pPropertyIsKind || p == Known.pBindingsHas ||
          p == Known.pIsOrdinaryMethod || p == Known.pIsJSONText || p == Known.pIsEmpty ||
          p == Known.pContains || p == Known.pSameLength || p == Known.pStartsWith ||
          p == Known.pIsFinite || p == Known.pInInterval || p == Known.pParity || p == Known.pChain ||
          p == Known.pInstanceOf || p == Known.pIsNonterminal || p == Known.pIsGrammarSymbol ||
          p == Known.pInParseJSONScript || p == Known.pStrictFromOutside || p == Known.pHasParam ||
          p == Known.pInDirectEval || p == Known.pStrictModeCode || p == Known.pHasUseStrictDirective ||
          p == Known.pMustCoverChild || p == Known.pClosureKind || p == Known.pStackEmpty ||
          p == Known.pIsSuspended || p == Known.pOnContextStack || p == Known.pIsCharSet ||
          p == Known.pCharSetAllSingle || p == Known.pCharSetHasCanonical ||
          p == Known.pIsPropertyValueAlias || p == Known.pIsDataBlock || p == Known.pIsSharedDataBlock ||
          p == Known.pCanAllocate || p == Known.pDebuggerEnabled || p == Known.pHasTimeZoneRules ||
          p == Known.pIsNonPrimaryTimeZoneId || p == Known.pSupportsOnlyUTC || p == Known.pAgentWoken ||
          p == Known.pBigIntTooLarge || p == Known.pStringTooLarge || p == Known.pOmitSharedArrayBuffer ||
          p == Known.pHostSupportsOptional || p == Known.pIsIntrinsicName || p == Known.pExpandedYearForm ||
          pname == "the host is a web browser" || pname == "HasBinding" || pname == "InBase64Alphabet" ||
          pname == "InCodeUnitRanges" || pname == "InRace" || pname == "IsAgentSignifier" ||
          pname == "IsDateTimeRepresentable" || pname == "IsInternalSlotName" ||
          pname == "IsOrdinaryInternalMethod" || pname == "IsSingleCharacter" ||
          pname == "IsUTF8" || pname == "NodeContains" || pname == "RangesOverlap" ||
          pname == "SameCodeUnits" || pname == "SomeIndex" || pname == "StartsWithDollarDigits" ||
          pname == "TableColumnHas" || pname == "UCDMember" then
    ATy.boolTy
  else if p == Known.pListNew then ATy.emptyListTy
  else if p == Known.pEmptyCodePoints then ATy.listTy ATy.nonNegIntTy
  else if p == Known.pListOf1 then
    ATy.listTy (argTys.head?.map (·.asUsed) |>.getD ATy.top)
  else if p == Known.pOneIndexedList then
    ATy.listTy ((argTys[1]?).map (·.asUsed) |>.getD ATy.top)
  else if p == Known.pListConcat then
    match argTys with
    | [l] =>
      match l.asUsed.listElem with
      | some inner => match inner.listElem with
        | some elem => ATy.listTy elem
        | none => ATy.listTy ATy.top
      | none => ATy.listTy ATy.top
    | _ => ATy.listTy ATy.top
  else if p == Known.pCopy then
    argTys.head?.map (·.asUsed) |>.getD ATy.top
  else if p == Known.pListElem || pname == "IthElement" || pname == "SoleElement" then
    let listArg := if p == Known.pListElem then argTys[1]? else argTys[0]?
    match listArg.map (·.asUsed) with
    | some lt =>
      if lt.sc.charSet then ATy.join ATy.nonNegIntTy (ATy.listTy ATy.nonNegIntTy)
      else lt.listElem.getD ATy.top
    | none => ATy.top
  else if p == Known.pListFind then
    match argTys with
    | [_, l, _] => l.asUsed.listElem.getD ATy.anyRecTy
    | _ => ATy.anyRecTy
  else if p == Known.pListFindOf then
    match argExprs with
    | .data (.sort k) :: _ => S.sortTys[k]?.getD ATy.anyRecTy
    | _ => ATy.anyRecTy
  else if p == Known.pCodePoints || p == Known.pSourceText || p == Known.pReplacedSourceText ||
          p == Known.pToLowercase || p == Known.pToUppercase ||
          p == Known.pLocaleLowercase || p == Known.pLocaleUppercase ||
          p == Known.pCanonicalPropertyValue || pname == "BlockBytes" ||
          pname == "UTF8Encode" || pname == "nondeterministic bytes" then
    ATy.listTy ATy.nonNegIntTy
  else if p == Known.pChildNodes || p == Known.pParseNodesWithin || pname == "ContainedInstances" || pname == "InstancesOf" then
    ATy.listTy ATy.anyNodeTy
  else if p == Known.pBuiltinFunctionSlots || p == Known.pSlotsListed || p == Known.pRecordFieldNames then
    ATy.listTy (ATy.metaTy MetaFlags.field)
  else if p == Known.pBindingNames || p == Known.pTerminalAlternatives || p == Known.pAvailableNamedTimeZoneIds then
    ATy.listTy ATy.strTy
  else if p == Known.pKeysOrdered then
    ATy.listTy ATy.propKeyTy
  else if pname == "SetDifference" then
    ATy.listTy ATy.top
  else if p == Known.pPassedArguments then
    ATy.listTy ATy.langValTy
  else if p == Known.pEnteredCriticalSections then
    match Schema.findSort? d S.sortAliases "WaiterList Record" with
    | some k => ATy.listTy (ATy.recSortTy k)
    | none => ATy.listTy ATy.anyRecTy
  else if p == Known.pClauseProperties || p == Known.pIntrinsicObjects || p == Known.pPropertyOrder then
    ATy.listTy ATy.anyRecTy
  else if p == Known.pChooseReadsBytesFrom then
    ATy.listTy ATy.anyRecTy
  else if p == Known.pNewDataBlock then ATy.blockTy BlockFlags.plain
  else if p == Known.pDesignateShared then ATy.sharedBlockTy
  else if p == Known.pEmptyCharSet || p == Known.pCharSetUnion || p == Known.pCharSetOne ||
          p == Known.pCharSetUnionAll || p == Known.pCharSetInterval || p == Known.pCharSetMinus ||
          p == Known.pCharSetSingles || p == Known.pCharSetNoScf || p == Known.pCharSetCanonExtra ||
          p == Known.pPropertyCharSet || p == Known.pRightHandSideCharacters ||
          pname == "CaseFoldingFixedPoints" || pname == "CharSetOf" ||
          pname == "CharacterInterval" || pname == "DecimalDigitCharSet" then
    ATy.charSetTy
  else if p == Known.pMakeObject || p == Known.pRealmIntrinsic || pname == "newError" then
    ATy.anyObjTy
  else if p == Known.pActiveFunction then
    ATy.join (match Schema.findSort? d S.sortAliases "function object" with | some k => ATy.objSortTy k | none => ATy.anyObjTy) ATy.nullTy
  else if p == Known.pHostGlobalObject || p == Known.pHostThisValue then
    ATy.join ATy.anyObjTy ATy.emptyEnumTy
  else if p == Known.pNewRecord then
    match argExprs with
    | .data (.sort s) :: _ => S.sortTys[s]?.getD ATy.anyRecTy
    | _ => ATy.anyRecTy
  else if p == Known.pNewBindingsRecord then
    match argExprs with
    | .data (.sort s) :: _ => S.sortTys[s]?.getD ATy.anyRecTy
    | _ =>
      match Schema.findSort? d S.sortAliases "Environment Record" with
      | some k => ATy.recSortTy k
      | none => ATy.anyRecTy
  else if p == Known.pRunning then
    match Schema.findSort? d S.sortAliases "execution context" with
    | some k => ATy.recSortTy k
    | none => ATy.anyRecTy
  else if p == Known.pContextBelowTop || p == Known.pTopmostScriptOrModuleContext then
    let ctx := match Schema.findSort? d S.sortAliases "execution context" with | some k => ATy.recSortTy k | none => ATy.anyRecTy
    ATy.join ctx ATy.emptyEnumTy
  else if p == Known.pCurrentRealm then
    match Schema.findSort? d S.sortAliases "Realm Record" with
    | some k => ATy.recSortTy k
    | none => ATy.anyRecTy
  else if p == Known.pAgentRecord then
    match Schema.findSort? d S.sortAliases "Agent Record" with
    | some k => ATy.recSortTy k
    | none => ATy.anyRecTy
  else if p == Known.pWaiterListFor then
    match Schema.findSort? d S.sortAliases "WaiterList Record" with
    | some k => ATy.recSortTy k
    | none => ATy.anyRecTy
  else if p == Known.pOwnLookup || p == Known.pBindingFor || p == Known.pForInStep then
    ATy.anyRecTy
  else if pname == "OwnProperty" || p == Known.pMayCleanup then
    ATy.join ATy.anyRecTy ATy.emptyEnumTy
  else if p == Known.pCoveredBy then
    match argExprs with
    | .nt n _ :: _ => ATy.ntNodeTy n
    | _ => ATy.nontermNodeTy
  else if p == Known.pChildOf then
    match argExprs with
    | [.nt n _, _] => ATy.join (ATy.ntNodeTy n) ATy.absentTy
    | _ => ATy.anyNodeTy
  else if p == Known.pParent || p == Known.pCurrentProduction || p == Known.pThisNode then
    ATy.nontermNodeTy
  else if p == Known.pNearestEnclosing || p == Known.pParseGoal || pname == "CaptureGroupName" || pname == "ParseTree" then
    ATy.join ATy.nontermNodeTy ATy.emptyEnumTy
  else if p == Known.pGoalSymbolOf || p == Known.pGrammarSymbol then
    ATy.metaTy MetaFlags.nt
  else if p == Known.pEvaluationStepsOf then
    ATy.join (ATy.cloTy CloFlags.all) ATy.emptyEnumTy
  else if p == Known.pEvaluateBuiltin then
    ATy.anyCompTy
  else if p == Known.pTimeNow then
    ATy.integralNumTy
  else if p == Known.pLocaleCompare then
    ATy.numTy (NumFlags.finite ||| NumFlags.inf)
  else if p == Known.pParseDateString then
    ATy.numTy
  else if p == Known.pAdditionalTimeout then
    ATy.mathTy (MathFlags.zero ||| MathFlags.posInt ||| MathFlags.nonInt)
  else if pname == "SimpleCaseFold" || pname == "scf" then
    ATy.join ATy.nonNegIntTy ATy.emptyEnumTy
  else if pname == "HostSelectAgent" then
    let ag := match Schema.findSort? d S.sortAliases "Agent Record" with | some k => ATy.recSortTy k | none => ATy.anyRecTy
    ATy.join ag ATy.emptyEnumTy
  else if p == Known.pLastTransitionBefore then
    ATy.join ATy.integralNumTy ATy.emptyEnumTy
  else if p == Known.pLocaleNumberString then
    ATy.join ATy.strTy ATy.emptyEnumTy
  else if p == Known.pLocaleDateString then
    let eThrow := d.enums.idxOf? "throw" |>.getD Known.eThrow
    ATy.join (ATy.join ATy.strTy ATy.emptyEnumTy) (ATy.enumTy eThrow)
  else if p == Known.pComponent then
    match argExprs, argTys with
    | [_, .fieldName f], [subjTy, _] => (lookupField S subjTy f).ty
    | _, _ => ATy.top
  else ATy.top

/-! Analyzer context and state per unit (algorithm / SDO row / early error / closure). -/

structure UnitCtx where
  S : Schema
  printEnv : Ecma.Print.SpecTec.Env
  clauseName : String
  unitName : String
  vars : Array String
  closures : Array CloLit
  prods : List ProdId
  hasNode : Bool
  sig : CallableSig
  inferredRets : Std.HashMap Nat ATy
  emitDiags : Bool

structure CheckState where
  diags : Array Diagnostic := #[]
  accRet : ATy := ATy.bot
  deriving Inhabited

abbrev CheckM := StateM CheckState

def emitDiag (U : UnitCtx) (sev : Severity) (cat : String) (path : List Nat) (msg : String) (snip : String := "") : CheckM Unit := do
  if U.emitDiags then
    modify fun st => { st with diags := st.diags.push {
      sev, category := cat, clause := U.clauseName, unitName := U.unitName,
      step := formatStepPath path, message := msg, snippet := snip } }

def addRet (t : ATy) : CheckM Unit :=
  modify fun st => { st with accRet := ATy.join st.accRet t }

def snippetExpr (U : UnitCtx) (e : Expr) : String :=
  let s := Ecma.Print.SpecTec.printExpr U.printEnv U.vars e
  if s.length > 90 then (s.take 87).toString ++ "..." else s

def snippetCond (U : UnitCtx) (c : Cond) : String :=
  let s := Ecma.Print.SpecTec.printCond U.printEnv U.vars c
  if s.length > 90 then (s.take 87).toString ++ "..." else s

/-! Argument checking against a `CallableSig`. -/

def checkCallArgs (U : UnitCtx) (path : List Nat) (calleeLabel : String) (sig : CallableSig)
    (argTys : List ATy) (callExpr : Expr) : CheckM Unit := do
  let S := U.S
  let snip := snippetExpr U callExpr
  if argTys.length < sig.minArity then
    emitDiag U .error "call-arity" path
      s!"`{calleeLabel}` expects at least {sig.minArity} argument(s), got {argTys.length}" snip
  if let some mx := sig.maxArity then
    if argTys.length > mx then
      emitDiag U .error "call-arity" path
        s!"`{calleeLabel}` accepts at most {mx} argument(s), got {argTys.length}" snip

  if sig.kind == .builtin then
    -- Built-in functions accept arbitrary ECMAScript language values from JS callers
    for (aty, idx) in argTys.zipIdx do
      let u := aty.asUsed
      if !u.isBot && !u.isTop && !(S.overlaps u ATy.langValTy) then
        emitDiag U .error "call-arg-type" path
          s!"Argument {idx + 1} to built-in `{calleeLabel}` has non-language type `{ATy.pretty S.decls u}`" snip
  else
    for (psig, idx) in sig.params.zipIdx do
      if !psig.rest then
        if let some rawArg := argTys[idx]? then
          let u := rawArg.asUsed
          -- If parameter is optional, passing `<absent>` (forwarding an optional parameter!) is valid!
          let uChecked := if psig.optional then S.diff u ATy.absentTy else u
          if !uChecked.isBot && !psig.ty.isTop && !uChecked.isTop then
            if !(S.overlaps uChecked psig.ty) then
              let cat := if !uChecked.mayBeNonComp && psig.ty.mayBeNonComp then "missing-unwrap" else "call-arg-type"
              emitDiag U .error cat path
                s!"Argument {idx + 1} (`{psig.name}`) to `{calleeLabel}` has type `{ATy.pretty S.decls uChecked}`, disjoint from expected `{ATy.pretty S.decls psig.ty}`"
                snip
            else
              -- Check specific high-signal partial hazards: unguarded `<absent>`, unguarded `~empty~`, unguarded Completion, or negative/NaN numeric domain
              if !psig.optional && u.sc.absent && !psig.ty.sc.absent then
                emitDiag U .warning "unguarded-absent" path
                  s!"Optional/absent value passed to required parameter `{psig.name}` of `{calleeLabel}` (`{ATy.pretty S.decls u}` vs `{ATy.pretty S.decls psig.ty}`)"
                  snip
              else if uChecked.enums.contains Known.eEmpty && !psig.ty.enums.contains Known.eEmpty then
                emitDiag U .warning "unguarded-empty" path
                  s!"Argument `{psig.name}` to `{calleeLabel}` may be `~empty~` (`{ATy.pretty S.decls uChecked}`), expected `{ATy.pretty S.decls psig.ty}`"
                  snip
              else if (uChecked.compNormal.isSome || uChecked.sc.abrupt != 0) && !psig.ty.mayBeComp then
                emitDiag U .warning "missing-unwrap" path
                  s!"Argument `{psig.name}` to `{calleeLabel}` may be an unwrapped Completion Record (`{ATy.pretty S.decls uChecked}`), expected `{ATy.pretty S.decls psig.ty}`"
                  snip
              else if psig.ty.sc.maths != 0 && uChecked.sc.maths != 0 &&
                      (uChecked.sc.maths &&& (psig.ty.sc.maths ^^^ 0xFF)) != 0 &&
                      uChecked.sc.nums == 0 && psig.ty.sc.nums == 0 then
                let badMath := uChecked.sc.maths &&& (psig.ty.sc.maths ^^^ 0xFF)
                if (badMath &&& (MathFlags.inf ||| MathFlags.nonInt)) != 0 then
                  emitDiag U .warning "numeric-domain" path
                    s!"Argument `{psig.name}` to `{calleeLabel}` has math domain `{ATy.pretty S.decls uChecked}`, wider than `{ATy.pretty S.decls psig.ty}`"
                    snip

/-! Expression, predicate, condition, and statement abstract evaluation. -/

mutual

partial def evalExpr (U : UnitCtx) (path : List Nat) (env : AEnv) (ex : Expr) : CheckM (ATy × AEnv) := do
  if !env.reachable then return (ATy.bot, env)
  let S := U.S
  let d := S.decls
  match ex with
  | .var x =>
    let t := env.getSlot x
    if t.sc.unbound then
      let vname := U.vars[x]?.getD s!"slot#{x}"
      let onlyUnbound := (S.diff t ATy.unboundTy).isBot
      emitDiag U (if onlyUnbound then .error else .warning) "uninitialized-var" path
        s!"Variable `{vname}` is {if onlyUnbound then "definitely" else "possibly"} read before initialization"
        (snippetExpr U ex)
    return (S.diff t ATy.unboundTy, env)

  | .bnd x =>
    let t := env.getSlot x
    let clean := if t.sc.unbound then ATy.join (S.diff t ATy.unboundTy) ATy.absentTy else t
    return (clean, env)

  | .val .this => return (ATy.langValTy, env)
  | .val _ | .math .. | .enum _ | .param _ | .intrinsic _ | .fieldName _ | .codeUnit .. |
    .codePoint .. | .code _ | .term _ =>
    return (Schema.evalConstLitTy d ex, env)

  | .nt n _ => return (ATy.join (ATy.metaTy MetaFlags.nt) (ATy.ntNodeTy n), env)
  | .prod _ => return (ATy.join (ATy.metaTy MetaFlags.prod) ATy.nontermNodeTy, env)
  | .xref _ => return (ATy.metaTy MetaFlags.clause, env)
  | .definition _ => return (ATy.metaTy MetaFlags.alg, env)
  | .table _ => return (ATy.metaTy MetaFlags.table, env)
  | .data (.sort _) => return (ATy.metaTy MetaFlags.sort, env)
  | .data (.choice _) => return (ATy.metaTy MetaFlags.choice, env)
  | .data .absent => return (ATy.absentTy, env)

  | .thisValue => return (ATy.langValTy, env)
  | .newTarget =>
    let ctor := match Schema.findSort? d S.sortAliases "constructor" with | some k => ATy.objSortTy k | none => ATy.anyObjTy
    return (ATy.join ctor ATy.undefTy, env)

  | .thisNode =>
    if !U.hasNode then
      emitDiag U .error "node-outside-sdo" path "`this_node` evaluated outside a syntax-directed context" (snippetExpr U ex)
    return (ATy.nontermNodeTy, env)

  | .child k nt =>
    if !U.hasNode then
      emitDiag U .error "node-outside-sdo" path
        s!"Grammar child `|{d.nts[nt]?.getD "?"}|` read outside a syntax-directed context" (snippetExpr U ex)
      return (ATy.ntNodeTy nt, env)
    let baseCty := S.childTyInProds U.prods k nt
    if baseCty.isBot then
      emitDiag U .error "missing-grammar-child" path
        s!"Productions of `{U.unitName}` have no occurrence #{k} of `|{d.nts[nt]?.getD "?"}|`" (snippetExpr U ex)
      return (ATy.ntNodeTy nt, env)
    let refinedCty := (env.getChildRefinement? (childOccIdx k) nt).getD baseCty
    return (refinedCty, env)

  | .childOf sub nt =>
    let (sty, env1) ← evalExpr U path env sub
    let u := sty.asUsed
    if !u.isBot && !u.isTop && u.nodes.isEmpty then
      emitDiag U .error "child-of-non-node" path
        s!"`child_of` expects a Parse Node, got `{ATy.pretty d u}`" (snippetExpr U ex)
    return (ATy.join (ATy.ntNodeTy nt) ATy.absentTy, env1)

  | .resumedWith ctxE =>
    let (_, env1) ← evalExpr U path env ctxE
    return (ATy.anyCompTy, env1)

  | .closure site =>
    match U.closures[site]? with
    | some cl => return (ATy.cloTy (CloFlags.ofKind cl.kind), env)
    | none =>
      emitDiag U .error "invalid-closure-site" path s!"Closure index {site} out of bounds" (snippetExpr U ex)
      return (ATy.cloTy CloFlags.all, env)

  | .tableStep _ keyE =>
    let (_, env1) ← evalExpr U path env keyE
    return (ATy.top, env1)

  | .paren inner => evalExpr U path env inner

  | .list es =>
    let mut curEnv := env
    let mut elemTy := ATy.bot
    for e in es do
      let (et, nextEnv) ← evalExpr U path curEnv e
      curEnv := nextEnv
      elemTy := ATy.join elemTy et.asUsed
    return (ATy.listTy elemTy, curEnv)

  | .record kindOpt fs =>
    let mut curEnv := env
    let mut fTys : List (FieldId × ATy) := []
    for (f, fe) in fs do
      let (ft, nextEnv) ← evalExpr U path curEnv fe
      curEnv := nextEnv
      fTys := fTys ++ [(f, ft.asUsed)]
    if !curEnv.reachable then return (ATy.bot, curEnv)
    match kindOpt with
    | none => return (ATy.anonRecTy fTys, curEnv)
    | some sid =>
      if sid == Known.sComp then
        let tField := (fTys.find? (·.1 == Known.fType)).map (·.2) |>.getD (ATy.enumTy Known.eNormal)
        let vField := (fTys.find? (·.1 == Known.fValue)).map (·.2) |>.getD ATy.emptyEnumTy
        let mut compOut := ATy.bot
        if tField.enums.contains Known.eNormal then compOut := ATy.join compOut (ATy.normalCompTy vField)
        if tField.enums.contains Known.eThrow then compOut := ATy.join compOut ATy.throwCompTy
        if tField.enums.contains Known.eReturn then compOut := ATy.join compOut ATy.returnCompTy
        if let some eb := d.enums.idxOf? "break" then
          if tField.enums.contains eb then compOut := ATy.join compOut (ATy.abruptCompTy AbruptFlags.break_)
        if let some ec := d.enums.idxOf? "continue" then
          if tField.enums.contains ec then compOut := ATy.join compOut (ATy.abruptCompTy AbruptFlags.continue_)
        return (if compOut.isBot then ATy.anyCompTy else compOut, curEnv)
      else
        let sortName := d.sorts[sid]?.getD "Record"
        if let some schemaFs := S.recFields[sid]? then
          -- Check completeness if this Record sort has a complete `kind fields` table schema
          if S.completeRecSchema.getD sid false then
            for (reqF, _) in schemaFs do
              if !fTys.any (·.1 == reqF) then
                let fname := d.fields[reqF]?.getD "?"
                emitDiag U .error "record-missing-field" path
                  s!"Record literal `{sortName}` omits table-declared field `[[{fname}]]`" (snippetExpr U ex)
            for (supF, _) in fTys do
              if !schemaFs.any (·.1 == supF) then
                let fname := d.fields[supF]?.getD "?"
                emitDiag U .warning "record-unknown-field" path
                  s!"Record literal `{sortName}` supplies field `[[{fname}]]` not listed in its table schema" (snippetExpr U ex)
          -- Check field value types against schema
          for (supF, supTy) in fTys do
            if let some (_, expectedTy) := schemaFs.find? (·.1 == supF) then
              if !supTy.isBot && !supTy.isTop && !expectedTy.isTop then
                let fname := d.fields[supF]?.getD "?"
                if !(S.overlaps supTy expectedTy) then
                  emitDiag U .error "record-field-type" path
                    s!"Field `[[{fname}]]` of `{sortName}` initialized with `{ATy.pretty d supTy}`, disjoint from table type `{ATy.pretty d expectedTy}`"
                    (snippetExpr U ex)
                else if supTy.enums.contains Known.eEmpty && !expectedTy.enums.contains Known.eEmpty then
                  emitDiag U .warning "record-field-type" path
                    s!"Field `[[{fname}]]` of `{sortName}` may be `~empty~` (`{ATy.pretty d supTy}`), but table declares `{ATy.pretty d expectedTy}`"
                    (snippetExpr U ex)
        return (ATy.recSortTy sid, curEnv)

  | .field baseE f | .component f baseE =>
    let (bTy, env1) ← evalExpr U path env baseE
    if !env1.reachable then return (ATy.bot, env1)
    let fname := d.fields[f]?.getD "?"
    let fl := lookupField S bTy f
    -- Prefer flow-sensitive path refinement when available
    let refinedTy := match Path.ofExpr? ex with
      | some (.field x g) => (env1.getFieldRefinement? x g).getD fl.ty
      | _ => fl.ty
    if !bTy.isBot && !bTy.isTop then
      if let some missSid := fl.missingOnRecSort then
        if bTy.recSorts.length == 1 && !bTy.sc.anyRec && bTy.objs.isEmpty then
          emitDiag U .error "field-unknown" path
            s!"Record sort `{d.sorts[missSid]?.getD "?"}` has no field `[[{fname}]]` in its table schema"
            (snippetExpr U ex)
      else if fl.disjointBase then
        emitDiag U .error "field-disjoint-base" path
          s!"Cannot read `[[{fname}]]` on value of type `{ATy.pretty d bTy.asUsed}`"
          (snippetExpr U ex)
      else if !fl.badResidual.isBot then
        -- High-signal hazard: reading `x[[F]]` when `x` may still be `~empty~`, `undefined`, `null`, or `<absent>`!
        if fl.badResidual.enums.contains Known.eEmpty || fl.badResidual.sc.absent then
          emitDiag U .warning "field-on-empty" path
            s!"Reading `[[{fname}]]` on `{ATy.pretty d bTy.asUsed}` without ruling out `{ATy.pretty d fl.badResidual}`"
            (snippetExpr U ex)
    return (refinedTy, env1)

  | .index baseE idxE =>
    let (bTy, env1) ← evalExpr U path env baseE
    let (iTy, env2) ← evalExpr U path env1 idxE
    if !env2.reachable then return (ATy.bot, env2)
    let bu := bTy.asUsed
    let iu := iTy.asUsed
    if !iu.isBot && !iu.isTop && iu.sc.maths == 0 then
      emitDiag U .error "index-not-math" path
        s!"List/Block index must be a mathematical integer, got `{ATy.pretty d iu}`" (snippetExpr U ex)
    if !bu.isBot && !bu.isTop && bu.listElem.isNone && bu.sc.blocks == 0 then
      emitDiag U .error "index-non-list" path
        s!"Indexing `e[i]` requires a List or Data Block, got `{ATy.pretty d bu}`" (snippetExpr U ex)
    let elem := match bu.listElem with
      | some el => if bu.sc.blocks != 0 then ATy.join el ATy.nonNegIntTy else el
      | none => if bu.sc.blocks != 0 then ATy.nonNegIntTy else ATy.top
    return (elem, env2)

  | .q inner =>
    let (iTy, env1Raw) ← evalExpr U path env inner
    if !env1Raw.reachable then return (ATy.bot, env1Raw)
    -- `? RequireInternalSlot(O, [[Slot]])` refines `O` to `Object{[[Slot]]}` on the surviving normal path!
    let env1 := match inner with
      | .call (.alg a) [subj, .fieldName f] =>
        if d.clauses[a.clause]? == some "sec-requireinternalslot" then
          match Path.ofExpr? subj with
          | some spath =>
            let cur := (readPath S env1Raw spath).asUsed
            let objPart := S.meet cur ATy.anyObjTy
            let refined := match objPart with
              | .mk sc en ob sl rs af ha le nd cn =>
                let ob' := if ob.isEmpty && cur.isTop then .any else ob
                .mk sc en ob' (setUnion sl [f]) rs af ha le nd cn
            writePath env1Raw spath refined
          | none => env1Raw
        else env1Raw
      | _ => env1Raw
    let u := iTy.asUsed
    if !u.isBot && !u.isTop then
      if !u.mayBeComp then
        emitDiag U .error "unwrap-non-completion" path
          s!"`?` applied to non-Completion type `{ATy.pretty d u}`" (snippetExpr U ex)
        return (u, env1)
      if u.sc.abrupt != 0 then
        let abr := ATy.abruptCompTy u.sc.abrupt
        addRet abr
        if U.sig.hasExplicitRet && !U.sig.rc && !U.sig.ret.mayBeComp && !U.sig.ret.isTop then
          emitDiag U .error "abrupt-in-pure-fn" path
            s!"`?` may propagate `{ATy.pretty d abr}` out of `{U.unitName}`, whose header returns non-Completion `{ATy.pretty d U.sig.ret}`"
            (snippetExpr U ex)
        else if U.sig.hasExplicitRet && !U.sig.ret.isTop && (u.sc.abrupt &&& (U.sig.ret.sc.abrupt ^^^ 0xFF)) != 0 then
          emitDiag U .warning "undeclared-abrupt" path
            s!"`?` may propagate `{ATy.pretty d abr}`, but `{U.unitName}` header declares `{ATy.pretty d U.sig.ret}`"
            (snippetExpr U ex)
      match u.compNormal with
      | some norm =>
        return (norm, env1)
      | none =>
        -- Guaranteed abrupt escape: subsequent code on this path is unreachable!
        return (ATy.bot, AEnv.unreachable env1.slots.size)
    return (ATy.top, env1)

  | .bang inner =>
    let (iTy, env1Raw) ← evalExpr U path env inner
    if !env1Raw.reachable then return (ATy.bot, env1Raw)
    let env1 := match inner with
      | .call (.alg a) [subj, .fieldName f] =>
        if d.clauses[a.clause]? == some "sec-requireinternalslot" then
          match Path.ofExpr? subj with
          | some spath =>
            let cur := (readPath S env1Raw spath).asUsed
            let objPart := S.meet cur ATy.anyObjTy
            let refined := match objPart with
              | .mk sc en ob sl rs af ha le nd cn =>
                let ob' := if ob.isEmpty && cur.isTop then .any else ob
                .mk sc en ob' (setUnion sl [f]) rs af ha le nd cn
            writePath env1Raw spath refined
          | none => env1Raw
        else env1Raw
      | _ => env1Raw
    let u := iTy.asUsed
    if !u.isBot && !u.isTop then
      if !u.mayBeComp then
        emitDiag U .error "unwrap-non-completion" path
          s!"`!` applied to non-Completion type `{ATy.pretty d u}`" (snippetExpr U ex)
        return (u, env1)
      match u.compNormal with
      | some norm => return (norm, env1)
      | none =>
        emitDiag U .error "bang-always-abrupt" path
          s!"`!` applied to guaranteed abrupt completion `{ATy.pretty d u}` (will always fail Assert)"
          (snippetExpr U ex)
        return (ATy.bot, AEnv.unreachable env1.slots.size)
    return (ATy.top, env1)

  | .un op inner =>
    let (iTy, env1) ← evalExpr U path env inner
    if !env1.reachable then return (ATy.bot, env1)
    let u := iTy.asUsed
    match op with
    | .not =>
      if !u.isBot && !u.isTop && u.sc.bools == 0 then
        emitDiag U .error "operator-domain" path
          s!"Boolean negation `not` expects `Boolean`, got `{ATy.pretty d u}`" (snippetExpr U ex)
      let resB :=
        if u == ATy.trueTy then ATy.falseTy
        else if u == ATy.falseTy then ATy.trueTy
        else ATy.boolTy
      return (resB, env1)
    | .neg =>
      let allowed := ATy.joinList [ATy.xmathTy, ATy.numTy, ATy.bigTy]
      if !u.isBot && !u.isTop && !(S.overlaps u allowed) then
        emitDiag U .error "operator-domain" path
          s!"Unary `-` expects math, Number, or BigInt, got `{ATy.pretty d u}`" (snippetExpr U ex)
      let mut out := ATy.bot
      if u.sc.nums != 0 then out := ATy.join out ATy.numTy
      if u.sc.big then out := ATy.join out ATy.bigTy
      if u.sc.maths != 0 then
        let m := u.sc.maths
        let mut nm : UInt8 := 0
        if (m &&& MathFlags.zero) != 0 then nm := nm ||| MathFlags.zero
        if (m &&& MathFlags.posInt) != 0 then nm := nm ||| MathFlags.negInt
        if (m &&& MathFlags.negInt) != 0 then nm := nm ||| MathFlags.posInt
        if (m &&& MathFlags.nonInt) != 0 then nm := nm ||| MathFlags.nonInt
        if (m &&& MathFlags.posInf) != 0 then nm := nm ||| MathFlags.negInf
        if (m &&& MathFlags.negInf) != 0 then nm := nm ||| MathFlags.posInf
        out := ATy.join out (ATy.mathTy nm)
      return (if out.isBot then ATy.top else out, env1)

  | .bin op a b =>
    let (aTy, env1) ← evalExpr U path env a
    let (bTy, env2) ← evalExpr U path env1 b
    if !env2.reachable then return (ATy.bot, env2)
    let ua := aTy.asUsed
    let ub := bTy.asUsed
    if !ua.isBot && !ub.isBot && !ua.isTop && !ub.isTop then
      let bothMath := ua.sc.maths != 0 && ub.sc.maths != 0
      let bothNum  := ua.sc.nums != 0 && ub.sc.nums != 0 && op != .modulo && op != .pow
      let bothBig  := ua.sc.big && ub.sc.big
      if !bothMath && !bothNum && !bothBig then
        emitDiag U .error "operator-domain" path
          s!"Binary `{Ecma.Print.SpecTec.binSym op}` has incompatible operands `{ATy.pretty d ua}` and `{ATy.pretty d ub}` (cannot mix Number, BigInt, and mathematical values)"
          (snippetExpr U ex)
      if (op == .div || op == .modulo) && ub == ATy.zeroMathTy then
        emitDiag U .error "division-by-zero" path
          s!"Mathematical `{Ecma.Print.SpecTec.binSym op}` by constant `0`" (snippetExpr U ex)
    if ua.isTop && ub.isTop then
      return (ATy.top, env2)
    let mut out := ATy.bot
    if (ua.sc.nums != 0 && ub.sc.nums != 0) ||
       (ua.isTop && ub.sc.nums != 0 && ub.sc.maths == 0 && !ub.sc.big) ||
       (ub.isTop && ua.sc.nums != 0 && ua.sc.maths == 0 && !ua.sc.big) then
      out := ATy.join out ATy.numTy
    if (ua.sc.big && ub.sc.big) ||
       (ua.isTop && ub.sc.big && ub.sc.maths == 0 && ub.sc.nums == 0) ||
       (ub.isTop && ua.sc.big && ua.sc.maths == 0 && ua.sc.nums == 0) then
      out := ATy.join out ATy.bigTy
    if ua.sc.maths != 0 || ub.sc.maths != 0 then
      let m1 := if ua.isTop then ub.sc.maths else ua.sc.maths
      let m2 := if ub.isTop then ua.sc.maths else ub.sc.maths
      let bothInt := m1 != 0 && m2 != 0 &&
        (m1 &&& (MathFlags.nonInt ||| MathFlags.inf)) == 0 &&
        (m2 &&& (MathFlags.nonInt ||| MathFlags.inf)) == 0
      if bothInt && op != .div && op != .pow then
        if (op == .add || op == .plus || op == .mul || op == .times || op == .modulo) &&
           (m1 &&& MathFlags.negInt) == 0 && (m2 &&& MathFlags.negInt) == 0 then
          out := ATy.join out ATy.nonNegIntTy
        else
          out := ATy.join out ATy.intTy
      else if bothInt && op == .pow && (m2 &&& MathFlags.negInt) == 0 then
        out := ATy.join out ATy.nonNegIntTy
      else if (m1 &&& MathFlags.inf) != 0 || (m2 &&& MathFlags.inf) != 0 then
        out := ATy.join out ATy.xmathTy
      else
        out := ATy.join out ATy.mathTy
    return (if out.isBot then ATy.top else out, env2)

  | .call (.alg a) args | .callAt a args =>
    let mut curEnv := env
    let mut aTys : List ATy := []
    for arg in args do
      let (at1, nextEnv) ← evalExpr U path curEnv arg
      curEnv := nextEnv
      aTys := aTys ++ [at1]
    if !curEnv.reachable then return (ATy.bot, curEnv)
    let cname := d.clauses[a.clause]?.getD "?"
    let opName := let o := d.ops[a.clause]?.getD ""; if o.isEmpty then cname else o
    match S.algSigs[Src.algKey a]? with
    | some sig =>
      -- Concrete methods carry `recv` in `sig.recv`, whereas `.call (.alg a)` passes `recv :: params` only when invoked directly
      let fullSig := match sig.recv with
        | some rty =>
          { sig with
            params := { name := "this", ty := rty, optional := false, rest := false } :: sig.params
            minArity := sig.minArity + 1
            maxArity := sig.maxArity.map (· + 1) }
        | none => sig
      checkCallArgs U path opName fullSig aTys ex
      -- Flow-sensitive polymorphic completion combinators (§6.2.4 / §7.4)
      let ret :=
        if cname == "sec-normalcompletion" then
          ATy.normalCompTy (aTys.head?.map (·.asUsed) |>.getD ATy.top)
        else if cname == "sec-throwcompletion" then
          ATy.throwCompTy
        else if cname == "sec-returncompletion" then
          ATy.returnCompTy
        else if cname == "sec-iteratorclose" || cname == "sec-asynciteratorclose" then
          match aTys with
          | [_, compArg] =>
            let cu := compArg.asUsed
            if cu.isTop then ATy.anyCompTy
            else
              .mk { abrupt := cu.sc.abrupt ||| AbruptFlags.throw_ } .empty .none [] [] [] false none .none cu.compNormal
          | _ => sig.ret
        else if cname == "sec-updateempty" then
          match aTys with
          | [compArg, valArg] =>
            let cu := compArg.asUsed
            let vu := valArg.asUsed
            if cu.isTop then ATy.anyCompTy
            else
              let norm' := cu.compNormal.map fun cn =>
                if cn.enums.contains Known.eEmpty then ATy.join (S.diff cn ATy.emptyEnumTy) vu else cn
              .mk { abrupt := cu.sc.abrupt } .empty .none [] [] [] false none .none norm'
          | _ => sig.ret
        else if sig.hasExplicitRet then sig.ret
        else U.inferredRets.getD (Src.algKey a) ATy.top
      return (ret, curEnv)
    | none =>
      -- Host-defined hook without an algorithm body in `Spec.src` (e.g. `HostEnqueuePromiseJob`, `HostLoadImportedModule`)
      return (ATy.top, curEnv)

  | .call (.prim p) args =>
    let mut curEnv := env
    let mut aTys : List ATy := []
    for arg in args do
      let (at1, nextEnv) ← evalExpr U path curEnv arg
      curEnv := nextEnv
      aTys := aTys ++ [at1]
    if !curEnv.reachable then return (ATy.bot, curEnv)
    if p == Known.resPrim then
      return (ATy.bot, AEnv.unreachable curEnv.slots.size)
    -- Specific high-value primitive domain checks
    if p == Known.pR then
      if let [x] := aTys then
        let u := x.asUsed
        if !u.isBot && !u.isTop then
          if !(S.overlaps u (ATy.join ATy.finiteNumTy ATy.bigTy)) then
            emitDiag U .error "prim-domain" path
              s!"`$ℝ` requires a finite Number or BigInt, got `{ATy.pretty d u}`" (snippetExpr U ex)
          else if (u.sc.nums &&& (NumFlags.nan ||| NumFlags.inf)) != 0 then
            emitDiag U .warning "prim-domain" path
              s!"`$ℝ` applied to `{ATy.pretty d u}` without ruling out NaN / ±∞𝔽" (snippetExpr U ex)
    else if p == Known.pXMath then
      if let [x] := aTys then
        let u := x.asUsed
        if !u.isBot && !u.isTop then
          if u.sc.nums == 0 then
            emitDiag U .error "prim-domain" path
              s!"`$XMath` requires a non-NaN Number, got `{ATy.pretty d u}`" (snippetExpr U ex)
          else if (u.sc.nums &&& NumFlags.nan) != 0 then
            emitDiag U .warning "prim-domain" path
              s!"`$XMath` applied to `{ATy.pretty d u}` without ruling out NaN" (snippetExpr U ex)
    else if p == Known.pZ then
      if let [x] := aTys then
        let u := x.asUsed
        if !u.isBot && !u.isTop then
          if !(S.overlaps u ATy.intTy) then
            emitDiag U .error "prim-domain" path
              s!"`$ℤ` requires an integer mathematical value, got `{ATy.pretty d u}`" (snippetExpr U ex)
          else if (u.sc.maths &&& (MathFlags.nonInt ||| MathFlags.inf)) != 0 then
            emitDiag U .warning "prim-domain" path
              s!"`$ℤ` applied to `{ATy.pretty d u}` which may be non-integral or ±∞" (snippetExpr U ex)
    else if p == Known.pF then
      if let [x] := aTys then
        let u := x.asUsed
        if !u.isBot && !u.isTop && !(S.overlaps u ATy.xmathTy) then
          emitDiag U .error "prim-domain" path
            s!"`$𝔽` requires a mathematical or extended mathematical value (did you pass a Number directly?), got `{ATy.pretty d u}`"
            (snippetExpr U ex)
    else if p == Known.pAppend || p == Known.pPrepend || p == Known.pInsert then
      if let [elemT, listT] := aTys then
        let lu := listT.asUsed
        if !lu.isBot && !lu.isTop && lu.listElem.isNone then
          emitDiag U .error "prim-domain" path
            s!"List mutation `{d.prims[p]?.getD "?"}` expects a List as second argument, got `{ATy.pretty d lu}`"
            (snippetExpr U ex)
        -- Widen target slot's list element type if mutating a local list variable `let l = $ListNew(); perform $Append(x, l)`!
        if let some listExpr := args[1]? then
          if let some (.slot lx) := Path.ofExpr? listExpr then
            let curList := curEnv.getSlot lx
            if let some oldElem := curList.listElem then
              curEnv := curEnv.setSlot lx (ATy.listTy (ATy.join oldElem elemT.asUsed))
    return (primReturnTy S p args aTys, curEnv)

  | .sdo s subj args =>
    let (sTy, env1) ← evalExpr U path env subj
    let mut curEnv := env1
    let mut aTys : List ATy := []
    for arg in args do
      let (at1, nextEnv) ← evalExpr U path curEnv arg
      curEnv := nextEnv
      aTys := aTys ++ [at1]
    if !curEnv.reachable then return (ATy.bot, curEnv)
    let sname := d.sdos[s]?.getD "?"
    let su := sTy.asUsed
    if !su.isBot && !su.isTop then
      if su.nodes.isEmpty && !su.sc.leafNode && (su.sc.metas &&& (MetaFlags.nt ||| MetaFlags.term)) == 0 then
        emitDiag U .error "sdo-non-node" path
          s!"SDO `{sname}` invoked on non-Parse-Node `{ATy.pretty d su}`" (snippetExpr U ex)
      else if su.sc.absent then
        emitDiag U .warning "unguarded-absent" path
          s!"SDO `{sname}` invoked on optional child `{ATy.pretty d su}` without checking `$Present()`" (snippetExpr U ex)
      -- Check production reachability when `su.nodes` names concrete nonterminals!
      if let .nts nts := su.nodes then
        for nt in nts do
          let prods := S.mainProdsOfNt[nt]?.getD []
          if !prods.isEmpty && !(prods.any (S.prodReachableForSdo s 16)) then
            let firstProd := (prods.head?.bind fun pid => d.prods[pid]?).getD "?"
            emitDiag U .warning "sdo-missing-row" path
              s!"SDO `{sname}` on `|{d.nts[nt]?.getD "?"}|` cannot reach any defined row across all {prods.length} production(s) (e.g. `{firstProd}`)"
              (snippetExpr U ex)
    match (S.sdoSigs[s]?).join with
    | some sig =>
      checkCallArgs U path s!"sdo {sname}" sig aTys ex
      return (sig.ret, curEnv)
    | none =>
      return (ATy.top, curEnv)

  | .imethod objE m args =>
    let (oTy, env1) ← evalExpr U path env objE
    let mut curEnv := env1
    let mut aTys : List ATy := []
    for arg in args do
      let (at1, nextEnv) ← evalExpr U path curEnv arg
      curEnv := nextEnv
      aTys := aTys ++ [at1]
    if !curEnv.reachable then return (ATy.bot, curEnv)
    let mname := d.fields[m]?.getD "?"
    let ou := oTy.asUsed
    -- In `ComposeWriteEventBytes` (`S29.spectec`), `writeEvent[[ModifyOp]](bytes, ...)` invokes an Abstract Closure stored in a Record field!
    if !ou.isBot && !ou.isTop && ou.objs.isEmpty && (!ou.recSorts.isEmpty || ou.sc.anyRec || ou.hasAnonRec) then
      let fl := lookupField S ou m
      if fl.ty.sc.closures != 0 || fl.ty.isTop then
        let cloRet := if fl.ty.sc.closures == CloFlags.rmw then ATy.listTy ATy.nonNegIntTy else ATy.top
        return (cloRet, curEnv)
    if !ou.isBot && !ou.isTop && ou.objs.isEmpty then
      emitDiag U .error "imethod-non-object" path
        s!"Internal method `[[{mname}]]` called on non-Object `{ATy.pretty d ou}`" (snippetExpr U ex)
    match S.imethodSigs[m]? with
    | some sig =>
      checkCallArgs U path s!"[[{mname}]]" sig aTys ex
      return (sig.ret, curEnv)
    | none =>
      return (ATy.anyCompTy, curEnv)

  | .cmethod objE m args =>
    let (oTy, env1) ← evalExpr U path env objE
    let mut curEnv := env1
    let mut aTys : List ATy := []
    for arg in args do
      let (at1, nextEnv) ← evalExpr U path curEnv arg
      curEnv := nextEnv
      aTys := aTys ++ [at1]
    if !curEnv.reachable then return (ATy.bot, curEnv)
    let mname := d.methods[m]?.getD "?"
    let ou := oTy.asUsed
    if !ou.isBot && !ou.isTop then
      if ou.recSorts.isEmpty && !ou.sc.anyRec then
        emitDiag U .error "cmethod-non-record" path
          s!"Concrete method `.{mname}()` called on non-Record `{ATy.pretty d ou}`" (snippetExpr U ex)
      else if ou.enums.contains Known.eEmpty || ou.sc.undef || ou.sc.null_ then
        emitDiag U .warning "cmethod-on-nullable" path
          s!"Concrete method `.{mname}()` called on `{ATy.pretty d ou}` without ruling out empty/null/undefined"
          (snippetExpr U ex)
    -- Prefer exact concrete method signature when receiver Record sort is uniquely known!
    let specificSig? : Option CallableSig :=
      if ou.recSorts.length == 1 && !ou.sc.anyRec then
        let rsid := ou.recSorts.head!
        (S.prog.method rsid m).bind fun aid => S.algSigs[Src.algKey aid]?
      else none
    match specificSig? <|> S.abstractMethodSigs[m]? with
    | some sig =>
      checkCallArgs U path s!".{mname}" sig aTys ex
      return (sig.ret, curEnv)
    | none =>
      -- Union over all concrete implementations of `m`
      let mut retUnion := ATy.bot
      for ((_, mid), aid) in S.concreteMethods.toList do
        if mid == m then
          if let some csig := S.algSigs[Src.algKey aid]? then
            retUnion := ATy.join retUnion csig.ret
      return (if retUnion.isBot then ATy.top else retUnion, curEnv)

  | .apply fnE args =>
    let (fTy, env1) ← evalExpr U path env fnE
    let mut curEnv := env1
    for arg in args do
      let (_, nextEnv) ← evalExpr U path curEnv arg
      curEnv := nextEnv
    if !curEnv.reachable then return (ATy.bot, curEnv)
    let fu := fTy.asUsed
    if !fu.isBot && !fu.isTop && fu.sc.closures == 0 && (fu.sc.metas &&& (MetaFlags.alg ||| MetaFlags.cond)) == 0 then
      emitDiag U .error "apply-non-closure" path
        s!"Closure call expects an Abstract Closure or algorithm reference, got `{ATy.pretty d fu}`"
        (snippetExpr U ex)
    return (ATy.top, curEnv)

  | .ofCond c =>
    let env1 ← checkCond U path env c
    return (ATy.boolTy, env1)

partial def checkPred (U : UnitCtx) (path : List Nat) (env : AEnv) (subjTy : ATy) (pr : Pred) : CheckM AEnv := do
  if !env.reachable then return env
  match pr with
  | .isVal _ _ vs =>
    let mut cur := env
    for v in vs do
      let (_, nxt) ← evalExpr U path cur v
      cur := nxt
    return cur
  | .isTy _ _ _ => return env
  | .call f args _ =>
    let mut cur := env
    let mut aTys : List ATy := []
    for arg in args do
      let (at1, nxt) ← evalExpr U path cur arg
      cur := nxt
      aTys := aTys ++ [at1]
    let _ := (f, subjTy, aTys)
    return cur

partial def checkCond (U : UnitCtx) (path : List Nat) (env : AEnv) (c : Cond) : CheckM AEnv := do
  if !env.reachable then return env
  let S := U.S
  let d := S.decls
  match c with
  | .paren inner => checkCond U path env inner
  | .pass _ | .alg _ => return env
  | .expr e =>
    let (ety, env1) ← evalExpr U path env e
    let u := ety.asUsed
    if env1.reachable && !u.isBot && !u.isTop && u.sc.bools == 0 then
      emitDiag U .error "non-boolean-cond" path
        s!"Condition expression has type `{ATy.pretty d u}`, expected `Boolean`" (snippetCond U c)
    return env1
  | .rel op a b =>
    let (aTy, env1) ← evalExpr U path env a
    let (bTy, env2) ← evalExpr U path env1 b
    if !env2.reachable then return env2
    let ua := aTy.asUsed
    let ub := bTy.asUsed
    if !ua.isBot && !ub.isBot && !ua.isTop && !ub.isTop then
      let bothMath := ua.sc.maths != 0 && ub.sc.maths != 0
      let bothNum  := ua.sc.nums != 0 && ub.sc.nums != 0
      let bothBig  := ua.sc.big && ub.sc.big
      if !bothMath && !bothNum && !bothBig then
        emitDiag U .error "operator-domain" path
          s!"Relational `{Ecma.Print.SpecTec.relSym op}` compares incompatible types `{ATy.pretty d ua}` and `{ATy.pretty d ub}`"
          (snippetCond U c)
    return env2
  | .preds subj p rest =>
    let (sTy, env1) ← evalExpr U path env subj
    let mut cur := ← checkPred U path env1 sTy p
    for (_, q) in rest do
      cur ← checkPred U path cur sTy q
    return cur
  | .and cs =>
    let mut cur := env
    for ci in cs do
      if !cur.reachable then break
      let _ ← checkCond U path cur ci
      let (tEnv, _) := narrowCond S (fun e ex => ((evalExpr { U with emitDiags := false } path e ex).run {}).1.1) cur ci
      cur := tEnv
    return env
  | .or cs =>
    let mut cur := env
    for ci in cs do
      if !cur.reachable then break
      let _ ← checkCond U path cur ci
      let (_, fEnv) := narrowCond S (fun e ex => ((evalExpr { U with emitDiags := false } path e ex).run {}).1.1) cur ci
      cur := fEnv
    return env

partial def pureEvalExpr (U : UnitCtx) (path : List Nat) (env : AEnv) (ex : Expr) : ATy :=
  ((evalExpr { U with emitDiags := false } path env ex).run {}).1.1

partial def checkBody (U : UnitCtx) (path : List Nat) (env : AEnv) : Body → CheckM AEnv
  | .inline s => checkStmt U path env s
  | .block ns => checkStmts U path env ns

partial def checkStmts (U : UnitCtx) (prefixPath : List Nat) (env : AEnv) (stmts : List Stmt) : CheckM AEnv := do
  let mut cur := env
  let mut stepIdx := 1
  for s in stmts do
    if !cur.reachable then
      break
    cur ← checkStmt U (prefixPath ++ [stepIdx]) cur s
    stepIdx := stepIdx + 1
  return cur

partial def checkStmt (U : UnitCtx) (path : List Nat) (env : AEnv) (st : Stmt) : CheckM AEnv := do
  if !env.reachable then return env
  let S := U.S
  let d := S.decls
  match st with
  | .note _ => return env

  | .unreachable _ =>
    return AEnv.unreachable env.slots.size

  | .let_ x e =>
    let (ety, env1) ← evalExpr U path env e
    return env1.setSlot x ety.asUsed

  | .set (.var x) e =>
    let (ety, env1) ← evalExpr U path env e
    return env1.setSlot x ety.asUsed

  | .set (.field objE f) e =>
    let (oTy, env1) ← evalExpr U path env objE
    let (vTy, env2) ← evalExpr U path env1 e
    if !env2.reachable then return env2
    let fname := d.fields[f]?.getD "?"
    let ou := oTy.asUsed
    let vu := vTy.asUsed
    if !ou.isBot && !ou.isTop then
      let canWrite := !ou.objs.isEmpty || !ou.recSorts.isEmpty || ou.sc.anyRec || ou.hasAnonRec
      if !canWrite then
        emitDiag U .error "field-write-non-record" path
          s!"Cannot assign field `[[{fname}]]` on `{ATy.pretty d ou}`" ""
      -- Check value type against declared Record field schema when receiver is a known Record sort
      if ou.objs.isEmpty && !ou.sc.anyRec && !ou.recSorts.isEmpty then
        let mut expected := ATy.bot
        let mut allKnown := true
        for sid in ou.recSorts do
          match (S.recFields[sid]?).bind (·.find? (·.1 == f)) with
          | some (_, fty) => expected := ATy.join expected fty
          | none =>
            allKnown := false
            if S.completeRecSchema.getD sid false && ou.recSorts.length == 1 then
              emitDiag U .error "field-unknown" path
                s!"Setting undeclared field `[[{fname}]]` on `{d.sorts[sid]?.getD "?"}`" ""
        if allKnown && !expected.isBot && !expected.isTop && !vu.isBot && !vu.isTop then
          if !(S.overlaps vu expected) then
            emitDiag U .error "field-write-type" path
              s!"Setting `[[{fname}]]` to `{ATy.pretty d vu}`, disjoint from declared type `{ATy.pretty d expected}`" ""
    let env3 := env2.killField f
    let env4 := match Path.ofExpr? objE with
      | some (.slot x) => env3.setFieldRefinement x f vu
      | _ => env3
    return env4

  | .set (.expr lhs) e =>
    match lhs with
    | .index arrE idxE =>
      let (aTy, env1) ← evalExpr U path env arrE
      let (iTy, env2) ← evalExpr U path env1 idxE
      let (vTy, env3) ← evalExpr U path env2 e
      if env3.reachable then
        let au := aTy.asUsed
        let iu := iTy.asUsed
        if !iu.isBot && !iu.isTop && iu.sc.maths == 0 then
          emitDiag U .error "index-not-math" path s!"Assigned index must be math integer, got `{ATy.pretty d iu}`" ""
        if !au.isBot && !au.isTop && au.listElem.isNone && au.sc.blocks == 0 then
          emitDiag U .error "index-non-list" path s!"Indexed assignment requires List or Data Block, got `{ATy.pretty d au}`" ""
        if au.listElem.isNone && au.sc.blocks != 0 && !vTy.asUsed.isBot && !vTy.asUsed.isTop &&
           !(S.overlaps vTy.asUsed ATy.nonNegIntTy) then
          emitDiag U .error "block-write-type" path
            s!"Data Block element assignment requires byte integer, got `{ATy.pretty d vTy.asUsed}`" ""
      return env3
    | .component f subE =>
      checkStmt U path env (.set (.field subE f) e)
    | _ =>
      let (_, env1) ← evalExpr U path env lhs
      let (_, env2) ← evalExpr U path env1 e
      return env2

  | .perform e =>
    let (ety, env1) ← evalExpr U path env e
    -- Warn if `perform Foo(...)` drops an unwrapped fallible Completion Record without `?` or `!`
    -- (Note: some callers intentionally ignore infallible `NormalCompletion(~unused~)`, so only warn when `e` can throw/abrupt AND was a direct call without `?`/`!`)
    let _ := ety
    return env1

  | .ret none =>
    let v := if U.sig.rc then ATy.normalCompTy ATy.unusedTy else ATy.unusedTy
    addRet v
    return AEnv.unreachable env.slots.size

  | .ret (some e) =>
    let (ety, env1) ← evalExpr U path env e
    if !env1.reachable then return env1
    let u := ety.asUsed
    -- Apply `retConv U.sig.rc` (§5.2.3.4)
    let retVal :=
      if !U.sig.rc then u
      else if u.isTop then ATy.top
      else
        let nonComp := u.nonCompPart
        let wrappedNorm := match u.compNormal, nonComp.isBot with
          | some cn, false => some (ATy.join cn nonComp)
          | some cn, true  => some cn
          | none, false    => some nonComp
          | none, true     => none
        .mk { abrupt := u.sc.abrupt } .empty .none [] [] [] false none .none wrappedNorm
    addRet retVal
    if U.sig.hasExplicitRet && !U.sig.ret.isTop && !retVal.isBot && !retVal.isTop then
      if !(S.overlaps retVal U.sig.ret) then
        emitDiag U .error "return-type" path
          s!"Returned `{ATy.pretty d retVal}` is disjoint from declared return type `{ATy.pretty d U.sig.ret}`"
          (snippetExpr U e)
      else if !(S.isSub retVal U.sig.ret) then
        let residual := S.diff retVal U.sig.ret
        if !residual.isBot then
          -- Report high-signal return leaks (`~unused~`, `~empty~`, unwrapped `Completion`, undeclared `AbruptCompletion`, or wrong language/math sort)
          let highSignal :=
            residual.enums.contains Known.eEmpty ||
            residual.enums.contains Known.eUnused ||
            residual.sc.absent ||
            (residual.sc.abrupt != 0 && (residual.sc.abrupt &&& U.sig.ret.sc.abrupt) != residual.sc.abrupt) ||
            (residual.compNormal.isSome && U.sig.ret.compNormal.isNone)
          if highSignal then
            emitDiag U .warning "return-type-wider" path
              s!"Returned `{ATy.pretty d retVal}` may exceed declared `{ATy.pretty d U.sig.ret}` (residual: `{ATy.pretty d residual}`)"
              (snippetExpr U e)
    return AEnv.unreachable env1.slots.size

  | .throwVal e =>
    let (_, env1) ← evalExpr U path env e
    if !env1.reachable then return env1
    addRet ATy.throwCompTy
    if U.sig.hasExplicitRet && !U.sig.rc && !U.sig.ret.mayBeComp && !U.sig.ret.isTop then
      emitDiag U .error "abrupt-in-pure-fn" path
        s!"`throw` inside `{U.unitName}`, whose header returns non-Completion `{ATy.pretty d U.sig.ret}`"
        (snippetExpr U e)
    else if U.sig.hasExplicitRet && !U.sig.ret.isTop && (U.sig.ret.sc.abrupt &&& AbruptFlags.throw_) == 0 then
      emitDiag U .warning "undeclared-abrupt" path
        s!"`throw` inside `{U.unitName}`, whose header `{ATy.pretty d U.sig.ret}` omits `throw completion`"
        (snippetExpr U e)
    return AEnv.unreachable env1.slots.size

  | .if_ c bd arms els =>
    let envC ← checkCond U path env c
    let (tEnv0, fEnv0) := narrowCond S (pureEvalExpr U path) envC c
    let mut outEnv ← checkBody U path tEnv0 bd
    let mut remEnv := fEnv0
    for (arm, aIdx) in arms.zipIdx do
      if !remEnv.reachable then break
      let armPath := path ++ [aIdx + 2]
      match arm with
      | .mk (some ac) abd =>
        let envAC ← checkCond U armPath remEnv ac
        let (atEnv, afEnv) := narrowCond S (pureEvalExpr U armPath) envAC ac
        let armOut ← checkBody U armPath atEnv abd
        outEnv := AEnv.join outEnv armOut
        remEnv := afEnv
      | .mk none abd =>
        let armOut ← checkBody U armPath remEnv abd
        outEnv := AEnv.join outEnv armOut
        remEnv := AEnv.unreachable env.slots.size
    match els with
    | some (.mk _ ebd) =>
      if remEnv.reachable then
        let elsOut ← checkBody U (path ++ [arms.length + 2]) remEnv ebd
        outEnv := AEnv.join outEnv elsOut
      return outEnv
    | none =>
      return AEnv.join outEnv remEnv

  | .ifElse c s1 s2 =>
    let envC ← checkCond U path env c
    let (tEnv, fEnv) := narrowCond S (pureEvalExpr U path) envC c
    let o1 ← checkStmt U path tEnv s1
    let o2 ← checkStmt U path fEnv s2
    return AEnv.join o1 o2

  | .assert c | .assertAlways c =>
    let envC ← checkCond U path env c
    let (tEnv, _) := narrowCond S (pureEvalExpr U path) envC c
    if envC.reachable && !tEnv.reachable then
      emitDiag U .warning "always-false-assert" path
        s!"Assertion `{snippetCond U c}` simplifies to unreachable / false under inferred types"
        (snippetCond U c)
      return envC
    return tEnv

  | .assertIf c dCond =>
    let envC ← checkCond U path env c
    let (tEnv, fEnv) := narrowCond S (pureEvalExpr U path) envC c
    let envD ← checkCond U path tEnv dCond
    let (tdEnv, _) := narrowCond S (pureEvalExpr U path) envD dCond
    return AEnv.join tdEnv fEnv

  | .repeat_ b =>
    -- 2-iteration Kleene widening pass: emit diagnostics only on the stabilized second pass
    let env1 := ((checkStmts { U with emitDiags := false } path env b).run {}).2
    let _ := env1
    let (pass1Env, _) := (checkStmts { U with emitDiags := false } path env b).run {}
    let wideEnv := AEnv.join env pass1Env
    let outEnv ← checkStmts U path wideEnv b
    -- An unconditional `repeat { ... }` only exits via `return` / `throw`; if its body falls through, loop repeats
    let _ := outEnv
    return AEnv.unreachable env.slots.size

  | .repeatWhile c b =>
    let (t0, _) := narrowCond S (pureEvalExpr U path) env c
    let (pass1, _) := (checkStmts { U with emitDiags := false } path t0 b).run {}
    let wideEnv := AEnv.join env pass1
    let envC ← checkCond U path wideEnv c
    let (tEnv, fEnv) := narrowCond S (pureEvalExpr U path) envC c
    let bodyOut ← checkStmts U path tEnv b
    let afterLoop := AEnv.join wideEnv bodyOut
    let (_, exitEnv) := narrowCond S (pureEvalExpr U path) afterLoop c
    return AEnv.join fEnv exitEnv

  | .repeatUntil c b =>
    let (pass1, _) := (checkStmts { U with emitDiags := false } path env b).run {}
    let wideEnv := AEnv.join env pass1
    let bodyOut ← checkStmts U path wideEnv b
    let envC ← checkCond U path bodyOut c
    let (tEnv, _) := narrowCond S (pureEvalExpr U path) envC c
    return tEnv

  | .repeatN nE b =>
    let (nTy, env1) ← evalExpr U path env nE
    let nu := nTy.asUsed
    if env1.reachable && !nu.isBot && !nu.isTop && nu.sc.maths == 0 then
      emitDiag U .error "loop-count-type" path
        s!"`repeat_n` count must be an integer, got `{ATy.pretty d nu}`" (snippetExpr U nE)
    let (pass1, _) := (checkStmts { U with emitDiags := false } path env1 b).run {}
    let wideEnv := AEnv.join env1 pass1
    let bodyOut ← checkStmts U path wideEnv b
    return AEnv.join env1 bodyOut

  | .forEach x tyOpt listE _ b =>
    let (lTy, env1) ← evalExpr U path env listE
    if !env1.reachable then return env1
    let lu := lTy.asUsed
    let canIter := lu.isTop || lu.listElem.isSome || lu.sc.blocks != 0 || lu.sc.charSet || lu.sc.maths != 0
    if !lu.isBot && !canIter then
      emitDiag U .error "foreach-non-list" path
        s!"`for_each` requires a List, CharSet, or Data Block, got `{ATy.pretty d lu}`" (snippetExpr U listE)
    let inferredElem :=
      if lu.isTop then ATy.top
      else
        let e1 := lu.listElem.getD ATy.bot
        let e2 := if lu.sc.blocks != 0 then ATy.nonNegIntTy else ATy.bot
        let e3 := if lu.sc.charSet then ATy.join ATy.nonNegIntTy (ATy.listTy ATy.nonNegIntTy) else ATy.bot
        let e4 := if lu.sc.maths != 0 then ATy.mathTy lu.sc.maths else ATy.bot
        ATy.joinList [e1, e2, e3, e4]
    let declElem := tyOpt.map (Schema.compileTy d S.sortTys S.subSort)
    if let some dt := declElem then
      if !inferredElem.isBot && !inferredElem.isTop && !dt.isTop && !(S.overlaps inferredElem dt) then
        emitDiag U .error "foreach-elem-type" path
          s!"`for_each` element declared `{ATy.pretty d dt}`, disjoint from collection element `{ATy.pretty d inferredElem}`"
          (snippetExpr U listE)
    let elemTy := match declElem with
      | some dt => if inferredElem.isTop || inferredElem.isBot then dt else S.meet inferredElem dt |>.join (if (S.meet inferredElem dt).isBot then dt else ATy.bot)
      | none => if inferredElem.isBot then ATy.top else inferredElem
    let loopStart := env1.setSlot x elemTy
    let (pass1, _) := (checkBody { U with emitDiags := false } path loopStart b).run {}
    let wideEnv := (AEnv.join env1 pass1).setSlot x elemTy
    let bodyOut ← checkBody U path wideEnv b
    return AEnv.join env1 bodyOut

  | .forEachRec fs x listE b =>
    let (lTy, env1) ← evalExpr U path env listE
    let elemRec := match lTy.asUsed.listElem with
      | some el => if el.isBot || el.isTop then ATy.anonRecTy (fs.map (·, ATy.top)) else el
      | none => ATy.anonRecTy (fs.map (·, ATy.top))
    let loopStart := env1.setSlot x elemRec
    let (pass1, _) := (checkBody { U with emitDiags := false } path loopStart b).run {}
    let wideEnv := (AEnv.join env1 pass1).setSlot x elemRec
    let bodyOut ← checkBody U path wideEnv b
    return AEnv.join env1 bodyOut

  | .forRange x loE _ hiE _ _ b =>
    let (loTy, env1) ← evalExpr U path env loE
    let (hiTy, env2) ← evalExpr U path env1 hiE
    if !env2.reachable then return env2
    for (bndTy, bndE) in [(loTy.asUsed, loE), (hiTy.asUsed, hiE)] do
      if !bndTy.isBot && !bndTy.isTop && bndTy.sc.maths == 0 then
        emitDiag U .error "range-bound-type" path
          s!"`for_range` bound must be an integer, got `{ATy.pretty d bndTy}`" (snippetExpr U bndE)
    let iterTy :=
      if (loTy.asUsed.sc.maths &&& MathFlags.negInt) == 0 && (hiTy.asUsed.sc.maths &&& MathFlags.negInt) == 0 then
        ATy.nonNegIntTy
      else ATy.intTy
    let loopStart := env2.setSlot x iterTy
    let (pass1, _) := (checkBody { U with emitDiags := false } path loopStart b).run {}
    let wideEnv := (AEnv.join env2 pass1).setSlot x iterTy
    let bodyOut ← checkBody U path wideEnv b
    return AEnv.join env2 bodyOut

  | .forKeys x objE c _ b =>
    let (oTy, env1) ← evalExpr U path env objE
    if env1.reachable && !oTy.asUsed.isBot && !oTy.asUsed.isTop && oTy.asUsed.objs.isEmpty then
      emitDiag U .error "forkeys-non-object" path
        s!"`for_keys` requires an Object, got `{ATy.pretty d oTy.asUsed}`" (snippetExpr U objE)
    let loopStart := env1.setSlot x ATy.propKeyTy
    let envC ← checkCond U path loopStart c
    let (tEnv, _) := narrowCond S (pureEvalExpr U path) envC c
    let bodyOut ← checkBody U path tEnv b
    return AEnv.join env1 bodyOut

  | .forIndex x listE b =>
    let (_, env1) ← evalExpr U path env listE
    let loopStart := env1.setSlot x ATy.nonNegIntTy
    let (pass1, _) := (checkBody { U with emitDiags := false } path loopStart b).run {}
    let wideEnv := (AEnv.join env1 pass1).setSlot x ATy.nonNegIntTy
    let bodyOut ← checkBody U path wideEnv b
    return AEnv.join env1 bodyOut

  | .forChildren x b =>
    let loopStart := env.setSlot x ATy.anyNodeTy
    let bodyOut ← checkBody U path loopStart b
    return AEnv.join env bodyOut

  | .forChildrenOf x nodeE b =>
    let (_, env1) ← evalExpr U path env nodeE
    let loopStart := env1.setSlot x ATy.anyNodeTy
    let bodyOut ← checkBody U path loopStart b
    return AEnv.join env1 bodyOut

  | .suspend ctxE _ | .push ctxE _ | .remove ctxE _ =>
    let (_, env1) ← evalExpr U path env ctxE
    return env1

  | .removeRestore ctxE rE =>
    let (_, env1) ← evalExpr U path env ctxE
    let (_, env2) ← evalExpr U path env1 rE
    return env2

  | .resumeTop => return env

  | .resume ctxE valE =>
    let (_, env1) ← evalExpr U path env ctxE
    let (_, env2) ← evalExpr U path env1 valE
    return env2

  | .resumeLet ctxE valE x =>
    let (_, env1) ← evalExpr U path env ctxE
    let (_, env2) ← evalExpr U path env1 valE
    return env2.setSlot x ATy.anyCompTy

  | .setCodeState ctxE cloE =>
    let (_, env1) ← evalExpr U path env ctxE
    let (cTy, env2) ← evalExpr U path env1 cloE
    if env2.reachable && !cTy.asUsed.isBot && !cTy.asUsed.isTop && cTy.asUsed.sc.closures == 0 then
      emitDiag U .error "codestate-non-closure" path
        s!"`set_code_state` expects an Abstract Closure, got `{ATy.pretty d cTy.asUsed}`" (snippetExpr U cloE)
    return env2

  | .block ns => checkStmts U path env ns

end

/-! Initial `AEnv` construction for Algorithms, SDO Rows, Closures, and Early Error rules. -/

def initAlgEnv (S : Schema) (a : Alg) (sig : CallableSig) : AEnv := Id.run do
  let mut slots := Array.replicate a.vars.size ATy.unboundTy
  -- Built-in hidden slots `#"this value"` and `NewTarget`
  if a.header.kind == .builtin then
    for i in [0:a.vars.size] do
      let vnm := a.vars[i]!
      if vnm == "this value" then slots := slots.set! i ATy.langValTy
      else if vnm == "NewTarget" then
        let ctor := match Schema.findSort? S.decls S.sortAliases "constructor" with | some k => ATy.objSortTy k | none => ATy.anyObjTy
        slots := slots.set! i (ATy.join ctor ATy.undefTy)
  if let some (rx, rty) := a.header.recv then
    if rx < slots.size then
      slots := slots.set! rx (Schema.compileTy S.decls S.sortTys S.subSort rty)
  for (p, psig) in a.header.params.zip sig.params do
    if p.x < slots.size then
      let pty :=
        if p.rest then psig.ty
        else if a.header.kind == .builtin then
          if p.optional then ATy.join ATy.langValTy ATy.missingTy else ATy.langValTy
        else if p.optional then
          ATy.join psig.ty ATy.absentTy
        else psig.ty
      slots := slots.set! p.x pty
  return { reachable := true, slots, fields := [] }

def initSdoRowEnv (r : SdoRow) (sig? : Option CallableSig) : AEnv := Id.run do
  let mut slots := Array.replicate r.vars.size ATy.unboundTy
  if let some sig := sig? then
    for (psig, idx) in sig.params.zipIdx do
      if idx < slots.size then
        let pty := if psig.optional then ATy.join psig.ty ATy.absentTy else psig.ty
        slots := slots.set! idx pty
  return { reachable := true, slots, prods := r.prods }

/-! Check closures defined inside an algorithm or SDO row. -/

def checkClosures (parentCtx : UnitCtx) (parentEnv : AEnv) : Array Diagnostic := Id.run do
  let mut all : Array Diagnostic := #[]
  for (cl, idx) in parentCtx.closures.toList.zipIdx do
    let mut slots := Array.replicate parentCtx.vars.size ATy.unboundTy
    for cap in cl.caps do
      if cap < slots.size then
        let ct := parentEnv.getSlot cap
        slots := slots.set! cap (if ct.sc.unbound then ATy.top else ct)
    if let some (th, nt, argsSlot) := cl.frame then
      if th < slots.size then slots := slots.set! th ATy.langValTy
      if nt < slots.size then slots := slots.set! nt (ATy.join ATy.anyObjTy ATy.undefTy)
      if argsSlot < slots.size then slots := slots.set! argsSlot (ATy.listTy ATy.langValTy)
    if let some ps := cl.params then
      for p in ps do
        if p < slots.size then
          let paramTy := match cl.kind with
            | .matcher =>
              -- Matcher(State, MatcherContinuation) -> MatchResult
              ATy.top
            | .matcherContinuation => ATy.top
            | .readModifyWrite => ATy.listTy ATy.nonNegIntTy
            | _ => ATy.top
          slots := slots.set! p paramTy
    let cloSig : CallableSig := {
      ret := ATy.top
      hasExplicitRet := false
      rc := cl.frame.isSome
      kind := .untyped
    }
    let cloCtx : UnitCtx := {
      parentCtx with
      unitName := s!"{parentCtx.unitName}#closure{idx}"
      sig := cloSig
      hasNode := false
    }
    let initEnv : AEnv := { reachable := true, slots, fields := [] }
    let (endEnv, st) := (checkStmts cloCtx [] initEnv cl.body).run {}
    all := all ++ st.diags
    if endEnv.reachable && !cl.body.isEmpty then
      all := all.push {
        sev := .error
        category := "no-return"
        clause := cloCtx.clauseName
        unitName := cloCtx.unitName
        step := "end"
        message := s!"Closure #{idx} in `{parentCtx.unitName}` can reach end of body without `return` or `throw`"
      }
  return all

/-! Pass 0: Infer return-type summaries for untyped helper algorithms (`@ph-*`, `@sort-*`, `@formal-*`). -/

def inferUntypedSummaries (S : Schema) (printEnv : Ecma.Print.SpecTec.Env) : Std.HashMap Nat ATy := Id.run do
  let mut summaries : Std.HashMap Nat ATy := {}
  -- Seed `@sort-*` with `Boolean`
  for a in S.src.algs do
    let cname := S.decls.clauses[a.id.clause]?.getD ""
    if cname.startsWith "sort-" then
      summaries := summaries.insert (Src.algKey a.id) ATy.boolTy

  -- 2 rounds of bottom-up summary propagation
  for _ in [0:2] do
    for a in S.src.algs do
      let key := Src.algKey a.id
      if let some sig := S.algSigs[key]? then
        if !sig.hasExplicitRet && !a.body.isEmpty then
          let uctx : UnitCtx := {
            S
            printEnv
            clauseName := S.decls.clauses[a.id.clause]?.getD "?"
            unitName := a.name
            vars := a.vars
            closures := a.closures
            prods := []
            hasNode := true
            sig
            inferredRets := summaries
            emitDiags := false
          }
          let env0 := initAlgEnv S a sig
          let (_, st) := (checkStmts uctx [] env0 a.body).run {}
          if !st.accRet.isBot then
            summaries := summaries.insert key st.accRet
  return summaries

/-! Pass 1: Check Concrete & Internal Method implementations against `09-tables.spectec` signatures. -/

def checkMethodTableConformance (S : Schema) : Array Diagnostic := Id.run do
  let mut diags : Array Diagnostic := #[]
  let d := S.decls
  for a in S.src.algs do
    let cname := d.clauses[a.id.clause]?.getD "?"
    let baseNm := Src.baseName a.name
    if let some implSig := S.algSigs[Src.algKey a.id]? then
      match a.header.kind with
      | .concreteMethod =>
        if let some mid := d.methods.idxOf? baseNm then
          if let some tblSig := S.abstractMethodSigs[mid]? then
            if implSig.params.length != tblSig.params.length then
              diags := diags.push {
                sev := .warning, category := "method-sig-mismatch", clause := cname, unitName := a.name, step := "header",
                message := s!"Concrete method `{a.name}` has {implSig.params.length} parameter(s), but abstract method table declares {tblSig.params.length}" }
            else
              for (ip, tp) in implSig.params.zip tblSig.params do
                if !ip.ty.isTop && !tp.ty.isTop && !(S.isSub tp.ty ip.ty) then
                  -- Contravariance failure: table allows passing `tp.ty`, but implementation restricts parameter to narrower `ip.ty`!
                  let diffTy := S.diff tp.ty ip.ty
                  if !diffTy.isBot then
                    diags := diags.push {
                      sev := .warning, category := "method-sig-mismatch", clause := cname, unitName := a.name, step := "header",
                      message := s!"Concrete method `{a.name}` parameter `{ip.name}` expects `{ATy.pretty d ip.ty}`, narrower than abstract method table's `{ATy.pretty d tp.ty}` (rejects `{ATy.pretty d diffTy}`)" }
            if implSig.hasExplicitRet && !implSig.ret.isTop && !tblSig.ret.isTop && !(S.isSub implSig.ret tblSig.ret) then
              let diffRet := S.diff implSig.ret tblSig.ret
              if !diffRet.isBot then
                diags := diags.push {
                  sev := .warning, category := "method-sig-mismatch", clause := cname, unitName := a.name, step := "header",
                  message := s!"Concrete method `{a.name}` header returns `{ATy.pretty d implSig.ret}`, wider than abstract method table's `{ATy.pretty d tblSig.ret}` (extra: `{ATy.pretty d diffRet}`)" }
      | .internalMethod =>
        let cleanNm :=
          if baseNm.startsWith "[[" && baseNm.endsWith "]]" then
            ((baseNm.drop 2).dropEnd 2).toString
          else baseNm
        if let some fid := d.fields.idxOf? cleanNm then
          if let some tblSig := S.imethodSigs[fid]? then
            if implSig.params.length != tblSig.params.length then
              diags := diags.push {
                sev := .warning, category := "method-sig-mismatch", clause := cname, unitName := a.name, step := "header",
                message := s!"Internal method `{a.name}` has {implSig.params.length} parameter(s), but Table 5/6 declares {tblSig.params.length}" }
            if implSig.hasExplicitRet && !implSig.ret.isTop && !tblSig.ret.isTop && !(S.isSub implSig.ret tblSig.ret) then
              let diffRet := S.diff implSig.ret tblSig.ret
              if !diffRet.isBot then
                diags := diags.push {
                  sev := .warning, category := "method-sig-mismatch", clause := cname, unitName := a.name, step := "header",
                  message := s!"Internal method `{a.name}` header returns `{ATy.pretty d implSig.ret}`, wider than Table 5/6's `{ATy.pretty d tblSig.ret}` (extra: `{ATy.pretty d diffRet}`)" }
      | _ => pure ()
  return diags

/-! Pass 2: Full specification analysis driver. -/

def checkAll (S : Schema) : Array Diagnostic := Id.run do
  let printEnv : Ecma.Print.SpecTec.Env := { d := S.decls, tblNames := Ecma.Gen.tableNames }
  let summaries := inferUntypedSummaries S printEnv
  let mut allDiags : Array Diagnostic := checkMethodTableConformance S

  -- 1. Check all executable `Alg` definitions (skipping `.untyped` prose/macro clauses and secondary `.N` prose/table continuation blocks)
  for a in S.src.algs do
    let isProseContinuation := a.id.idx > 0 && Src.baseName a.name != a.name
    if a.header.kind != .untyped && !isProseContinuation then
      let cname := S.decls.clauses[a.id.clause]?.getD "?"
      let sig := S.algSigs.getD (Src.algKey a.id) {}
      -- Phrase helpers (`@ph-*`) and `sdo` default clauses may run with a current Parse Node (`hasNode := true`)
      let mayHaveNode := a.header.kind == .sdo || cname.startsWith "ph-" || cname.startsWith "row-" || cname.startsWith "formal-" ||
        (S.decls.sdoDefaults.any fun o => o == some a.id)
      let uctx : UnitCtx := {
        S, printEnv, clauseName := cname, unitName := a.name, vars := a.vars,
        closures := a.closures, prods := [], hasNode := mayHaveNode, sig,
        inferredRets := summaries, emitDiags := true
      }
      let env0 := initAlgEnv S a sig
      let (endEnv, st) := (checkStmts uctx [] env0 a.body).run {}
      allDiags := allDiags ++ st.diags
      if endEnv.reachable && !a.body.isEmpty && a.header.kind != .hostDefined && a.header.kind != .implDefined then
        allDiags := allDiags.push {
          sev := .error, category := "no-return", clause := cname, unitName := a.name, step := "end",
          message := s!"Algorithm `{a.name}` can reach the end of its steps without `return` or `throw`" }
      if !a.closures.isEmpty then
        let capEnv := Id.run do
          let mut cslots := env0.slots
          for i in [0:a.vars.size] do
            if (cslots[i]?.getD ATy.unboundTy).sc.unbound then
              cslots := cslots.set! i ATy.top
          return { env0 with slots := cslots }
        allDiags := allDiags ++ checkClosures uctx capEnv

  -- 2. Check all `SdoRow` definitions
  for r in S.src.rows do
    let cname := S.decls.clauses[r.id.clause]?.getD "?"
    let sname := S.decls.sdos[r.sdo]?.getD "?"
    let keyDesc := r.keys.head?.getD sname
    let unitNm := s!"{sname} [{keyDesc}]"
    let sig? := (S.sdoSigs[r.sdo]?).join
    let sig := sig?.getD { ret := ATy.top, hasExplicitRet := false, rc := S.prog.sdoRc r.sdo, kind := .sdo }
    let uctx : UnitCtx := {
      S, printEnv, clauseName := cname, unitName := unitNm, vars := r.vars,
      closures := r.closures, prods := r.prods, hasNode := true, sig,
      inferredRets := summaries, emitDiags := true
    }
    let env0 := initSdoRowEnv r sig?
    let (endEnv, st) := (checkStmts uctx [] env0 r.body).run {}
    allDiags := allDiags ++ st.diags
    if endEnv.reachable && !r.body.isEmpty then
      allDiags := allDiags.push {
        sev := .error, category := "no-return", clause := cname, unitName := unitNm, step := "end",
        message := s!"SDO row `{unitNm}` can reach the end of its steps without `return` or `throw`" }
    if !r.closures.isEmpty then
      let mut cslots := env0.slots
      for i in [0:r.vars.size] do
        if (cslots[i]?.getD ATy.unboundTy).sc.unbound then
          cslots := cslots.set! i ATy.top
      allDiags := allDiags ++ checkClosures uctx { env0 with slots := cslots }

  -- 3. Check `EarlyRow` conditions
  for er in S.src.earlyRows do
    let cname := S.decls.clauses[er.id.clause]?.getD "?"
    let keyDesc := er.keys.head?.getD "Early Errors"
    let unitNm := s!"EarlyErrors [{keyDesc}]"
    let uctx : UnitCtx := {
      S, printEnv, clauseName := cname, unitName := unitNm, vars := er.vars,
      closures := #[], prods := er.prods, hasNode := true,
      sig := { ret := ATy.boolTy, hasExplicitRet := false, rc := false, kind := .sdo },
      inferredRets := summaries, emitDiags := true
    }
    let env0 : AEnv := { reachable := true, slots := Array.replicate er.vars.size ATy.top, fields := [] }
    for (sent, sIdx) in er.body.zipIdx do
      let spath := [sIdx + 1]
      match sent with
      | .syntaxError _ c unlessOpt =>
        let (_, st1) := (checkCond uctx spath env0 c).run {}
        allDiags := allDiags ++ st1.diags
        if let some (_, uc) := unlessOpt then
          let (_, st2) := (checkCond uctx spath env0 uc).run {}
          allDiags := allDiags ++ st2.diags
      | .syntaxErrorIns c dCond =>
        let (_, st1) := (checkCond uctx spath env0 c).run {}
        let (_, st2) := (checkCond uctx spath env0 dCond).run {}
        allDiags := allDiags ++ st1.diags ++ st2.diags
      | .forEachIn x t l c _ =>
        let (lty, st1) := (evalExpr uctx spath env0 l).run {}
        let elem := Schema.compileTy S.decls S.sortTys S.subSort t
        let env1 := lty.2.setSlot x elem
        let (_, st2) := (checkCond uctx spath env1 c).run {}
        allDiags := allDiags ++ st1.diags ++ st2.diags
      | _ => pure ()

  return allDiags

end Tools.Typecheck
