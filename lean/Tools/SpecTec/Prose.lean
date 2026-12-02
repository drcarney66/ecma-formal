module

public import Tools.SpecTec.Ast
public import Tools.SpecTec.Print

@[expose] public section

/-!
# Human-readable ECMA-262 algorithm prose extractor (`spectec prose`)
-/

namespace Tools.SpecTec.Prose

open Tools.SpecTec
open Tools.SpecTec.Print

def padLeftZeros (s : String) (width : Nat) : String :=
  let len := s.length
  if len < width then
    String.ofList (List.replicate (width - len) '0') ++ s
  else
    s

def formatFrac (w f : UInt64) (p : UInt32) : String :=
  s!"{w}.{padLeftZeros (toString f) p.toNat}"

def renderVal : ValLit → String
  | .undefined => "*undefined*"
  | .null => "*null*"
  | .bool true => "*true*"
  | .bool false => "*false*"
  | .this => "*this*"
  | .str s => "*" ++ escStr s ++ "*"
  | .nan .none => "*NaN*"
  | .nan .f => "*NaN*<sub>𝔽</sub>"
  | .nan .z => "*NaN*<sub>ℤ</sub>"
  | .num sg m sb =>
    let sgs := match sg with | .none => "" | .plus => "+" | .minus => "-"
    let ms :=
      match m with
      | .inf => "∞"
      | .num (.dec n) => toString n
      | .num (.hex _ d) => "0x" ++ d
      | .num (.frac w f p) => formatFrac w f p
    let suf := match sb with | .none => "" | .f => "<sub>𝔽</sub>" | .z => "<sub>ℤ</sub>"
    "*" ++ sgs ++ ms ++ "*" ++ suf
  | .err f => "a *" ++ f ++ "* exception"
  | .bigN (.dec n) => s!"*{n}*<sub>ℤ</sub>"
  | .bigN (.hex _ d) => "*0x" ++ d ++ "*<sub>ℤ</sub>"
  | .bigN (.frac w f p) => "*" ++ formatFrac w f p ++ "*<sub>ℤ</sub>"

mutual

partial def renderExpr : Expr → String
  | .var x => "_" ++ x ++ "_"
  | .bnd x => "?_" ++ x ++ "_"
  | .val v => renderVal v
  | .math .none (.num (.dec n)) => toString n
  | .math sg m =>
    let sgs := match sg with | .none => "" | .plus => "+" | .minus => "-"
    let ms :=
      match m with
      | .inf => "∞"
      | .num (.dec n) => toString n
      | .num (.hex _ d) => "0x" ++ d
      | .num (.frac w f p) => formatFrac w f p
    sgs ++ ms
  | .enum_ en => "~" ++ en ++ "~"
  | .param p => "[" ++ p ++ "]"
  | .intrinsic f => "%" ++ f ++ "%"
  | .fieldName f => "[[" ++ f ++ "]]"
  | .nt n _ => "|" ++ n ++ "|"
  | .prod ps => " / ".intercalate ps
  | .codeUnit _ d (some nm) => "the code unit 0x" ++ d ++ " (" ++ nm ++ ")"
  | .codeUnit _ d none => "the code unit 0x" ++ d
  | .codePoint _ d (some nm) => "the code point U+" ++ d ++ " (" ++ nm ++ ")"
  | .codePoint _ d none => "the code point U+" ++ d
  | .code s | .term s => "`" ++ s ++ "`"
  | .call (.alg a) args =>
    a.clause ++ "(" ++ ", ".intercalate (args.map renderExpr) ++ ")"
  | .call (.prim p) args =>
    p ++ "(" ++ ", ".intercalate (args.map renderExpr) ++ ")"
  | .callAt a args =>
    a.clause ++ "(" ++ ", ".intercalate (args.map renderExpr) ++ ")"
  | .sdo s sub args =>
    let txt := s ++ " of " ++ renderExpr sub
    if args.isEmpty then txt
    else txt ++ " with arguments (" ++ ", ".intercalate (args.map renderExpr) ++ ")"
  | .component c sub => "the " ++ c ++ " of " ++ renderExpr sub
  | .field o f => renderExpr o ++ ".[[" ++ f ++ "]]"
  | .iMethod o m args =>
    renderExpr o ++ ".[[" ++ m ++ "]](" ++ ", ".intercalate (args.map renderExpr) ++ ")"
  | .cMethod o m args =>
    renderExpr o ++ "." ++ m ++ "(" ++ ", ".intercalate (args.map renderExpr) ++ ")"
  | .apply f args =>
    renderExpr f ++ "(" ++ ", ".intercalate (args.map renderExpr) ++ ")"
  | .index o i =>
    renderExpr o ++ "[" ++ renderExpr i ++ "]"
  | .q x => "? " ++ renderExpr x
  | .bang x => "! " ++ renderExpr x
  | .un .neg x => "-" ++ renderExpr x
  | .un .not x => "not " ++ renderExpr x
  | .bin op a b =>
    let os :=
      match op with
      | .add | .plus => "+"
      | .sub => "-"
      | .mul | .times => "×"
      | .div => "/"
      | .modulo => "modulo"
      | .pow => "^"
    renderExpr a ++ " " ++ os ++ " " ++ renderExpr b
  | .paren x => "(" ++ renderExpr x ++ ")"
  | .list es => "« " ++ ", ".intercalate (es.map renderExpr) ++ " »"
  | .record sort fs =>
    let hd := sort.getD "Record"
    let xs := fs.map fun rf =>
      match rf with
      | .mk f v => "[[" ++ f ++ "]]: " ++ renderExpr v
    hd ++ " { " ++ ", ".intercalate xs ++ " }"
  | .resumedWith x => "the value passed to the resumption of " ++ renderExpr x
  | .thisNode => "this Parse Node"
  | .child _ nt => "the |" ++ nt ++ "| child"
  | .childOf x nt => "the |" ++ nt ++ "| of " ++ renderExpr x
  | .thisValue => "the *this* value"
  | .newTarget => "NewTarget"
  | .xref c => "<xref " ++ c ++ ">"
  | .closure k => s!"<closure {k}>"
  | .table t => "<table " ++ t ++ ">"
  | .definition c => "<def " ++ c ++ ">"
  | .tableStep t k => "row " ++ renderExpr k ++ " of table " ++ t
  | .data (.sort s) => "sort " ++ s
  | .data (.choice i) => s!"choice {i}"
  | .data .absent => "absent"
  | .ofCond c => renderCond c

partial def renderPred : Pred → String
  | .isVal neg neither vals =>
    let v := vals.map renderExpr
    let j := if vals.length > 1 then (if neither then "neither " else "either ") else ""
    let sep := if neither then " nor " else " or "
    "is " ++ (if neg && !neither then "not " else "") ++ j ++ sep.intercalate v
  | .isTy neg neither tys =>
    let t := tys.map renderTy
    let j := if tys.length > 1 then (if neither then "neither " else "either ") else ""
    let sep := if neither then " nor " else " or "
    "is " ++ (if neg && !neither then "not " else "") ++ j ++ sep.intercalate t
  | .call (.alg a) args neg =>
    (if neg then "does not satisfy " else "satisfies ") ++ a.clause ++ "(" ++ ", ".intercalate (args.map renderExpr) ++ ")"
  | .call (.prim pr) args neg =>
    (if neg then "not " else "") ++ pr ++ "(" ++ ", ".intercalate (args.map renderExpr) ++ ")"

partial def renderCond : Cond → String
  | .preds e p rest => Id.run do
    let mut s := renderExpr e ++ " " ++ renderPred p
    for cp in rest do
      match cp with
      | .mk j pr =>
        let js := match j with | .and => "and" | .or => "or"
        s := s ++ " " ++ js ++ " " ++ renderPred pr
    return s
  | .rel op a b =>
    let os :=
      match op with
      | .lt => "<"
      | .le => "≤"
      | .gt => ">"
      | .ge => "≥"
      | .eq => "="
      | .ne => "≠"
    renderExpr a ++ " " ++ os ++ " " ++ renderExpr b
  | .and cs => " and ".intercalate (cs.map renderCond)
  | .or cs => " or ".intercalate (cs.map renderCond)
  | .paren c => "(" ++ renderCond c ++ ")"
  | .alg a => a.clause
  | .expr e => renderExpr e
  | .pass k => "[unchecked: " ++ k ++ "]"

partial def renderTy : TyExpr → String
  | .sort mods sort =>
    if mods.isEmpty then sort else " ".intercalate mods ++ " " ++ sort
  | .listOf inner => "a List of " ++ renderTy inner
  | .seqOf inner => "a sequence of " ++ renderTy inner
  | .butNot a b => renderTy a ++ ", but not " ++ renderTy b
  | .doc s => s
  | .union ts => " or ".intercalate (ts.map renderTy)
  | .completion none => "a Completion Record"
  | .completion (some inner) =>
    "either a normal completion containing " ++ renderTy inner ++ " or an abrupt completion"
  | .interval t lo hi =>
    renderTy t ++ " in [" ++ renderExpr lo ++ ", " ++ renderExpr hi ++ "]"
  | .value e => renderExpr e
  | .var x => "_" ++ x ++ "_"
  | .nt n => "a |" ++ n ++ "| Parse Node"
  | .record fs =>
    let xs := fs.map fun rf =>
      match rf with
      | .mk f t => "[[" ++ f ++ "]]: " ++ renderTy t
    "Record { " ++ ", ".intercalate xs ++ " }"
  | .that t p _ => renderTy t ++ " that " ++ renderPred p
  | .pred p => renderPred p

end

partial def stripStartRepeats (s : String) (pat : String) : String :=
  if !pat.isEmpty && s.startsWith pat then
    stripStartRepeats (s.drop pat.length).toString pat
  else
    s

def trimInlineStep (sub : String) : String :=
  (stripStartRepeats sub "1. ").trimAsciiEnd.toString

mutual

partial def renderSteps (ind : Nat) (stmts : List Stmt) : String := Id.run do
  let pad := String.ofList (List.replicate (ind * 2) ' ')
  let mut out := ""
  for s in stmts do
    match s with
    | .let_ x e =>
      out := out ++ pad ++ "1. Let _" ++ x ++ "_ be " ++ renderExpr e ++ ".\n"
    | .set (.var x) e =>
      out := out ++ pad ++ "1. Set _" ++ x ++ "_ to " ++ renderExpr e ++ ".\n"
    | .set (.field o f) e =>
      out := out ++ pad ++ "1. Set " ++ renderExpr o ++ ".[[" ++ f ++ "]] to " ++ renderExpr e ++ ".\n"
    | .set (.expr lhs) e =>
      out := out ++ pad ++ "1. Set " ++ renderExpr lhs ++ " to " ++ renderExpr e ++ ".\n"
    | .ret none =>
      out := out ++ pad ++ "1. Return.\n"
    | .ret (some e) =>
      out := out ++ pad ++ "1. Return " ++ renderExpr e ++ ".\n"
    | .perform e =>
      out := out ++ pad ++ "1. Perform " ++ renderExpr e ++ ".\n"
    | .if_ c bd arms els =>
      match bd with
      | .inline st =>
        let line := printStmtInline st
        out := out ++ pad ++ "1. If " ++ renderCond c ++ ", " ++ line ++ "\n"
      | .block ns =>
        out := out ++ pad ++ "1. If " ++ renderCond c ++ ", then:\n"
        out := out ++ renderSteps (ind + 1) ns
      for a in arms do
        match a with
        | .mk acOpt abd =>
          let ac := renderCond (acOpt.getD (.pass ""))
          match abd with
          | .inline st =>
            let line := printStmtInline st
            out := out ++ pad ++ "1. Else if " ++ ac ++ ", " ++ line ++ "\n"
          | .block ns =>
            out := out ++ pad ++ "1. Else if " ++ ac ++ ", then:\n"
            out := out ++ renderSteps (ind + 1) ns
      if let some (.mk _ ebd) := els then
        match ebd with
        | .inline st =>
          let line := printStmtInline st
          out := out ++ pad ++ "1. Else, " ++ line ++ "\n"
        | .block ns =>
          out := out ++ pad ++ "1. Else,\n"
          out := out ++ renderSteps (ind + 1) ns
    | .ifElse c s1 s2 =>
      out := out ++ pad ++ "1. If " ++ renderCond c ++ ", " ++ printStmtInline s1 ++ " else " ++ printStmtInline s2 ++ "\n"
    | .assert c | .assertAlways c =>
      out := out ++ pad ++ "1. Assert: " ++ renderCond c ++ ".\n"
    | .assertIf c d =>
      out := out ++ pad ++ "1. Assert: If " ++ renderCond c ++ ", " ++ renderCond d ++ ".\n"
    | .unreachable _ =>
      out := out ++ pad ++ "1. (unreachable)\n"
    | .throwVal e =>
      out := out ++ pad ++ "1. Throw " ++ renderExpr e ++ ".\n"
    | .note t =>
      out := out ++ pad ++ "1. NOTE: " ++ t ++ "\n"
    | .repeat_ ns =>
      out := out ++ pad ++ "1. Repeat,\n" ++ renderSteps (ind + 1) ns
    | .repeatWhile c ns =>
      out := out ++ pad ++ "1. Repeat, while " ++ renderCond c ++ ",\n" ++ renderSteps (ind + 1) ns
    | .repeatUntil c ns =>
      out := out ++ pad ++ "1. Repeat, until " ++ renderCond c ++ ",\n" ++ renderSteps (ind + 1) ns
    | .forEach x ty list rev body =>
      let ts := match ty with | none => "" | some t => renderTy t ++ " "
      let rs := if rev then ", in reverse List order" else ""
      out := out ++ pad ++ "1. For each " ++ ts ++ "_" ++ x ++ "_ of " ++ renderExpr list ++ rs ++ ", do:\n"
      out := out ++ renderBody (ind + 1) body
    | .forRange x lo loIncl hi hiIncl desc body =>
      let dir := if desc then "down from" else "from"
      let li := if loIncl then "inclusive" else "exclusive"
      let hiS := if hiIncl then "inclusive" else "exclusive"
      out := out ++ pad ++ "1. For each integer _" ++ x ++ "_ " ++ dir ++ " " ++ renderExpr lo ++ " (" ++ li ++ ") to " ++ renderExpr hi ++ " (" ++ hiS ++ "), do:\n"
      out := out ++ renderBody (ind + 1) body
    | .block ns =>
      out := out ++ renderSteps ind ns
    | other =>
      let line := printStmt 0 other
      out := out ++ pad ++ "1. " ++ line ++ ".\n"
  return out

partial def printStmtInline (s : Stmt) : String :=
  trimInlineStep (renderSteps 0 [s])

partial def renderBody (ind : Nat) : Body → String
  | .inline s => renderSteps ind [s]
  | .block ns => renderSteps ind ns

end

/-! ## Rust `#[derive(Debug)]` formatters for `EarlySent` in `renderClause` -/

def dbgBool (b : Bool) : String :=
  if b then "true" else "false"

def dbgOpt (f : α → String) : Option α → String
  | none => "None"
  | some x => "Some(" ++ f x ++ ")"

def dbgList (f : α → String) (xs : List α) : String :=
  "[" ++ ", ".intercalate (xs.map f) ++ "]"

def dbgAlgRef (a : AlgRef) : String :=
  s!"AlgRef \{ clause: {escStr a.clause}, idx: {a.idx} }"

def dbgParamArg (a : ParamArg) : String :=
  s!"ParamArg \{ param: {escStr a.param}, plus: {dbgBool a.plus} }"

def dbgSign : Sign → String
  | .none => "None"
  | .plus => "Plus"
  | .minus => "Minus"

def dbgNumeral : Numeral → String
  | .dec n => s!"Dec({n})"
  | .hex n raw => s!"Hex({n}, {escStr raw})"
  | .frac w f p => s!"Frac({w}, {f}, {p})"

def dbgMag : Mag → String
  | .num n => "Num(" ++ dbgNumeral n ++ ")"
  | .inf => "Inf"

def dbgSub : Sub → String
  | .none => "None"
  | .f => "F"
  | .z => "Z"

def dbgValLit : ValLit → String
  | .undefined => "Undefined"
  | .null => "Null"
  | .bool b => "Bool(" ++ dbgBool b ++ ")"
  | .this => "This"
  | .str s => "Str(" ++ escStr s ++ ")"
  | .nan sb => "Nan(" ++ dbgSub sb ++ ")"
  | .num sg m sb => "Num(" ++ dbgSign sg ++ ", " ++ dbgMag m ++ ", " ++ dbgSub sb ++ ")"
  | .err nm => "Err(" ++ escStr nm ++ ")"
  | .bigN n => "BigN(" ++ dbgNumeral n ++ ")"

def dbgUnOp : UnOp → String
  | .neg => "Neg"
  | .not => "Not"

def dbgBinOp : BinOp → String
  | .add => "Add"
  | .sub => "Sub"
  | .plus => "Plus"
  | .mul => "Mul"
  | .div => "Div"
  | .modulo => "Modulo"
  | .times => "Times"
  | .pow => "Pow"

def dbgRelOp : RelOp → String
  | .lt => "Lt"
  | .le => "Le"
  | .gt => "Gt"
  | .ge => "Ge"
  | .eq => "Eq"
  | .ne => "Ne"

def dbgConj : Conj → String
  | .and => "And"
  | .or => "Or"

def dbgCallee : Callee → String
  | .alg r => "Alg(" ++ dbgAlgRef r ++ ")"
  | .prim nm => "Prim(" ++ escStr nm ++ ")"

def dbgDataLit : DataLit → String
  | .sort nm => "Sort(" ++ escStr nm ++ ")"
  | .choice idx => s!"Choice({idx})"
  | .absent => "Absent"

def dbgUnlessForm : UnlessForm → String
  | .plain => "Plain"
  | .comma => "Comma"
  | .optional => "Optional"

mutual

partial def dbgExpr : Expr → String
  | .var nm => "Var(" ++ escStr nm ++ ")"
  | .bnd nm => "Bnd(" ++ escStr nm ++ ")"
  | .val v => "Val(" ++ dbgValLit v ++ ")"
  | .math sg m => "Math(" ++ dbgSign sg ++ ", " ++ dbgMag m ++ ")"
  | .enum_ nm => "Enum(" ++ escStr nm ++ ")"
  | .param nm => "Param(" ++ escStr nm ++ ")"
  | .intrinsic nm => "Intrinsic(" ++ escStr nm ++ ")"
  | .fieldName nm => "FieldName(" ++ escStr nm ++ ")"
  | .nt nm args => "Nt(" ++ escStr nm ++ ", " ++ dbgList dbgParamArg args ++ ")"
  | .prod ps => "Prod(" ++ dbgList escStr ps ++ ")"
  | .codeUnit c h lbl => s!"CodeUnit({c}, {escStr h}, {dbgOpt escStr lbl})"
  | .codePoint c h lbl => s!"CodePoint({c}, {escStr h}, {dbgOpt escStr lbl})"
  | .code t => "Code(" ++ escStr t ++ ")"
  | .term t => "Term(" ++ escStr t ++ ")"
  | .call callee args => "Call(" ++ dbgCallee callee ++ ", " ++ dbgList dbgExpr args ++ ")"
  | .callAt alg args => "CallAt(" ++ dbgAlgRef alg ++ ", " ++ dbgList dbgExpr args ++ ")"
  | .sdo nm subj args => "Sdo(" ++ escStr nm ++ ", " ++ dbgExpr subj ++ ", " ++ dbgList dbgExpr args ++ ")"
  | .component nm subj => "Component(" ++ escStr nm ++ ", " ++ dbgExpr subj ++ ")"
  | .field obj nm => "Field(" ++ dbgExpr obj ++ ", " ++ escStr nm ++ ")"
  | .iMethod obj nm args => "IMethod(" ++ dbgExpr obj ++ ", " ++ escStr nm ++ ", " ++ dbgList dbgExpr args ++ ")"
  | .cMethod obj nm args => "CMethod(" ++ dbgExpr obj ++ ", " ++ escStr nm ++ ", " ++ dbgList dbgExpr args ++ ")"
  | .apply fn args => "Apply(" ++ dbgExpr fn ++ ", " ++ dbgList dbgExpr args ++ ")"
  | .index arr idx => "Index(" ++ dbgExpr arr ++ ", " ++ dbgExpr idx ++ ")"
  | .q e => "Q(" ++ dbgExpr e ++ ")"
  | .bang e => "Bang(" ++ dbgExpr e ++ ")"
  | .un op e => "Un(" ++ dbgUnOp op ++ ", " ++ dbgExpr e ++ ")"
  | .bin op l r => "Bin(" ++ dbgBinOp op ++ ", " ++ dbgExpr l ++ ", " ++ dbgExpr r ++ ")"
  | .paren e => "Paren(" ++ dbgExpr e ++ ")"
  | .list es => "List(" ++ dbgList dbgExpr es ++ ")"
  | .record sort fs =>
    let dbgRf (rf : RecordFieldExpr) : String :=
      match rf with | .mk nm v => "(" ++ escStr nm ++ ", " ++ dbgExpr v ++ ")"
    "Record(" ++ dbgOpt escStr sort ++ ", " ++ dbgList dbgRf fs ++ ")"
  | .resumedWith e => "ResumedWith(" ++ dbgExpr e ++ ")"
  | .thisNode => "ThisNode"
  | .child idx nt => s!"Child({idx}, {escStr nt})"
  | .childOf subj nt => "ChildOf(" ++ dbgExpr subj ++ ", " ++ escStr nt ++ ")"
  | .thisValue => "ThisValue"
  | .newTarget => "NewTarget"
  | .xref c => "Xref(" ++ escStr c ++ ")"
  | .closure idx => s!"Closure({idx})"
  | .table nm => "Table(" ++ escStr nm ++ ")"
  | .definition c => "Definition(" ++ escStr c ++ ")"
  | .tableStep t k => "TableStep(" ++ escStr t ++ ", " ++ dbgExpr k ++ ")"
  | .data d => "Data(" ++ dbgDataLit d ++ ")"
  | .ofCond c => "OfCond(" ++ dbgCond c ++ ")"

partial def dbgPred : Pred → String
  | .isVal neg neither vals =>
    s!"IsVal \{ neg: {dbgBool neg}, neither: {dbgBool neither}, vals: {dbgList dbgExpr vals} }"
  | .isTy neg neither tys =>
    s!"IsTy \{ neg: {dbgBool neg}, neither: {dbgBool neither}, tys: {dbgList dbgTyExpr tys} }"
  | .call callee args neg =>
    s!"Call \{ callee: {dbgCallee callee}, args: {dbgList dbgExpr args}, neg: {dbgBool neg} }"

partial def dbgConjPred : ConjPred → String
  | .mk c p => "(" ++ dbgConj c ++ ", " ++ dbgPred p ++ ")"

partial def dbgCond : Cond → String
  | .preds subj first rest =>
    "Preds(" ++ dbgExpr subj ++ ", " ++ dbgPred first ++ ", " ++ dbgList dbgConjPred rest ++ ")"
  | .rel op l r =>
    "Rel(" ++ dbgRelOp op ++ ", " ++ dbgExpr l ++ ", " ++ dbgExpr r ++ ")"
  | .and cs => "And(" ++ dbgList dbgCond cs ++ ")"
  | .or cs => "Or(" ++ dbgList dbgCond cs ++ ")"
  | .paren c => "Paren(" ++ dbgCond c ++ ")"
  | .alg r => "Alg(" ++ dbgAlgRef r ++ ")"
  | .expr e => "Expr(" ++ dbgExpr e ++ ")"
  | .pass t => "Pass(" ++ escStr t ++ ")"

partial def dbgTyExpr : TyExpr → String
  | .sort mods sort => s!"Sort \{ mods: {dbgList escStr mods}, sort: {escStr sort} }"
  | .listOf inner => "ListOf(" ++ dbgTyExpr inner ++ ")"
  | .seqOf inner => "SeqOf(" ++ dbgTyExpr inner ++ ")"
  | .union tys => "Union(" ++ dbgList dbgTyExpr tys ++ ")"
  | .completion inner => "Completion(" ++ dbgOpt dbgTyExpr inner ++ ")"
  | .interval base lo hi => "Interval(" ++ dbgTyExpr base ++ ", " ++ dbgExpr lo ++ ", " ++ dbgExpr hi ++ ")"
  | .value e => "Value(" ++ dbgExpr e ++ ")"
  | .var nm => "Var(" ++ escStr nm ++ ")"
  | .nt nm => "Nt(" ++ escStr nm ++ ")"
  | .record fs =>
    let dbgRf (rf : RecordFieldTy) : String :=
      match rf with | .mk nm t => "(" ++ escStr nm ++ ", " ++ dbgTyExpr t ++ ")"
    "Record(" ++ dbgList dbgRf fs ++ ")"
  | .that base first rest =>
    "That(" ++ dbgTyExpr base ++ ", " ++ dbgPred first ++ ", " ++ dbgList dbgConjPred rest ++ ")"
  | .pred p => "Pred(" ++ dbgPred p ++ ")"
  | .butNot base excl => "ButNot(" ++ dbgTyExpr base ++ ", " ++ dbgTyExpr excl ++ ")"
  | .doc t => "Doc(" ++ escStr t ++ ")"

end

def dbgPlace : Place → String
  | .var nm => "Var(" ++ escStr nm ++ ")"
  | .field obj nm => "Field(" ++ dbgExpr obj ++ ", " ++ escStr nm ++ ")"
  | .expr e => "Expr(" ++ dbgExpr e ++ ")"

mutual

partial def dbgBody : Body → String
  | .inline s => "Inline(" ++ dbgStmt s ++ ")"
  | .block stmts => "Block(" ++ dbgList dbgStmt stmts ++ ")"

partial def dbgArm : Arm → String
  | .mk cond body => s!"Arm \{ cond: {dbgOpt dbgCond cond}, body: {dbgBody body} }"

partial def dbgStmt : Stmt → String
  | .let_ x v => "Let(" ++ escStr x ++ ", " ++ dbgExpr v ++ ")"
  | .set pl v => "Set(" ++ dbgPlace pl ++ ", " ++ dbgExpr v ++ ")"
  | .ret v => "Ret(" ++ dbgOpt dbgExpr v ++ ")"
  | .perform e => "Perform(" ++ dbgExpr e ++ ")"
  | .if_ c bd arms els =>
    "If(" ++ dbgCond c ++ ", " ++ dbgBody bd ++ ", " ++ dbgList dbgArm arms ++ ", " ++ dbgOpt dbgArm els ++ ")"
  | .ifElse c s1 s2 =>
    "IfElse(" ++ dbgCond c ++ ", " ++ dbgStmt s1 ++ ", " ++ dbgStmt s2 ++ ")"
  | .assert c => "Assert(" ++ dbgCond c ++ ")"
  | .assertAlways c => "AssertAlways(" ++ dbgCond c ++ ")"
  | .assertIf g c => "AssertIf(" ++ dbgCond g ++ ", " ++ dbgCond c ++ ")"
  | .unreachable code => s!"Unreachable({code})"
  | .throwVal v => "ThrowVal(" ++ dbgExpr v ++ ")"
  | .note t => "Note(" ++ escStr t ++ ")"
  | .repeat_ ss => "Repeat(" ++ dbgList dbgStmt ss ++ ")"
  | .repeatWhile c ss => "RepeatWhile(" ++ dbgCond c ++ ", " ++ dbgList dbgStmt ss ++ ")"
  | .repeatUntil c ss => "RepeatUntil(" ++ dbgCond c ++ ", " ++ dbgList dbgStmt ss ++ ")"
  | .forEach x ty list rev body =>
    s!"ForEach \{ x: {escStr x}, ty: {dbgOpt dbgTyExpr ty}, list: {dbgExpr list}, rev: {dbgBool rev}, body: {dbgBody body} }"
  | .forEachRec fields x list body =>
    s!"ForEachRec \{ fields: {dbgList escStr fields}, x: {escStr x}, list: {dbgExpr list}, body: {dbgBody body} }"
  | .forRange x lo loIncl hi hiIncl desc body =>
    s!"ForRange \{ x: {escStr x}, lo: {dbgExpr lo}, lo_incl: {dbgBool loIncl}, hi: {dbgExpr hi}, hi_incl: {dbgBool hiIncl}, desc: {dbgBool desc}, body: {dbgBody body} }"
  | .forKeys x obj cond order body =>
    s!"ForKeys \{ x: {escStr x}, obj: {dbgExpr obj}, cond: {dbgCond cond}, order: {order}, body: {dbgBody body} }"
  | .forIndex x list body =>
    s!"ForIndex \{ x: {escStr x}, list: {dbgExpr list}, body: {dbgBody body} }"
  | .forChildren x body =>
    s!"ForChildren \{ x: {escStr x}, body: {dbgBody body} }"
  | .forChildrenOf x expr body =>
    s!"ForChildrenOf \{ x: {escStr x}, expr: {dbgExpr expr}, body: {dbgBody body} }"
  | .repeatN cnt ss => "RepeatN(" ++ dbgExpr cnt ++ ", " ++ dbgList dbgStmt ss ++ ")"
  | .suspend ctx m => s!"Suspend({dbgExpr ctx}, {m})"
  | .push ctx m => s!"Push({dbgExpr ctx}, {m})"
  | .remove ctx m => s!"Remove({dbgExpr ctx}, {m})"
  | .removeRestore ctx r => "RemoveRestore(" ++ dbgExpr ctx ++ ", " ++ dbgExpr r ++ ")"
  | .resumeTop => "ResumeTop"
  | .resumeLet ctx val x =>
    s!"ResumeLet \{ ctx: {dbgExpr ctx}, val: {dbgExpr val}, x: {escStr x} }"
  | .resume ctx val => "Resume(" ++ dbgExpr ctx ++ ", " ++ dbgExpr val ++ ")"
  | .setCodeState ctx fn => "SetCodeState(" ++ dbgExpr ctx ++ ", " ++ dbgExpr fn ++ ")"
  | .block ss => "Block(" ++ dbgList dbgStmt ss ++ ")"

end

partial def dbgEarlySent : EarlySent → String
  | .syntaxError early cond unless_ =>
    let dbgUnl (p : UnlessForm × Cond) : String := "(" ++ dbgUnlessForm p.1 ++ ", " ++ dbgCond p.2 ++ ")"
    s!"SyntaxError \{ early: {dbgBool early}, cond: {dbgCond cond}, unless: {dbgOpt dbgUnl unless_} }"
  | .syntaxErrorIns a b => "SyntaxErrorIns(" ++ dbgCond a ++ ", " ++ dbgCond b ++ ")"
  | .mustCover e t => "MustCover(" ++ dbgExpr e ++ ", " ++ dbgTyExpr t ++ ")"
  | .rulesApplied ps c => "RulesApplied(" ++ dbgList escStr ps ++ ", " ++ escStr c ++ ")"
  | .ifInline c inner => "IfInline(" ++ dbgCond c ++ ", " ++ dbgEarlySent inner ++ ")"
  | .info st => "Info(" ++ dbgStmt st ++ ")"
  | .notApplied c st => "NotApplied(" ++ dbgCond c ++ ", " ++ dbgStmt st ++ ")"
  | .forEachIn x ty list cond stmt =>
    s!"ForEachIn \{ x: {escStr x}, ty: {dbgTyExpr ty}, list: {dbgExpr list}, cond: {dbgCond cond}, stmt: {dbgStmt stmt} }"
  | .stmt st => "Stmt(" ++ dbgStmt st ++ ")"

def renderClause (spec : Spec) (clause : String) : Except String String := Id.run do
  let mut out := ""
  let mut found : Nat := 0
  for f in spec.files do
    for item in f.items do
      match item with
      | .def_ a =>
        if a.id.clause == clause then
          found := found + 1
          let ps := a.header.params.map fun p =>
            let o := if p.optional then "optional " else ""
            let ts := match p.ty with | none => "" | some t => " (" ++ renderTy t ++ ")"
            o ++ "_" ++ p.x ++ "_" ++ ts
          out := out ++ a.name ++ "(" ++ ", ".intercalate ps ++ ")\n"
          out := out ++ renderSteps 0 a.body
          let mut ci : Nat := 0
          for cl in a.closures do
            out := out ++ s!"  Closure #{ci} ({tokIdent a.name})\n"
            out := out ++ renderSteps 1 cl.body
            ci := ci + 1
          out := out ++ "\n"
      | .sdoRow r =>
        if r.id.clause == clause then
          found := found + 1
          out := out ++ r.sdo ++ " (" ++ " / ".intercalate r.keys ++ ")\n"
          out := out ++ renderSteps 0 r.steps
          out := out ++ "\n"
      | .early e =>
        if e.id.clause == clause then
          found := found + 1
          out := out ++ "Early Errors (" ++ " / ".intercalate e.keys ++ ")\n"
          for s in e.sentences do
            out := out ++ "  * " ++ dbgEarlySent s ++ "\n"
          out := out ++ "\n"
      | _ => pure ()
  if found == 0 then
    return .error s!"no definition or SDO row found for clause `{clause}`"
  return .ok out

end Tools.SpecTec.Prose
