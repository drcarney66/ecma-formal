module

public import Tools.SpecTec.Ast
public import Tools.SpecTec.Parse
public import Tools.SpecTec.Print
public import Tools.SpecTecHtml.HtmlScan
public import Tools.SpecTecHtml.Meta
public import Tools.SpecTecHtml.CallTemplates

@[expose] public section

namespace Tools.SpecTecHtml

open Tools.SpecTec
open Tools.SpecTec.Parse (parseStr)
open Tools.SpecTec.Print (printStmt printEarlyRow)

-- ============================================================================
-- Structural AST Equality (without modifying `Tools.SpecTec.Ast`)
-- ============================================================================

def listEqBy (eqFn : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | x :: xs, y :: ys => eqFn x y && listEqBy eqFn xs ys
  | _, _ => false

def optEqBy (eqFn : α → α → Bool) : Option α → Option α → Bool
  | none, none => true
  | some x, some y => eqFn x y
  | _, _ => false

mutual

partial def beqRecordFieldExpr : RecordFieldExpr → RecordFieldExpr → Bool
  | .mk n1 v1, .mk n2 v2 => n1 == n2 && beqExpr v1 v2

partial def beqRecordFieldTy : RecordFieldTy → RecordFieldTy → Bool
  | .mk n1 t1, .mk n2 t2 => n1 == n2 && beqTyExpr t1 t2

partial def beqConjPred : ConjPred → ConjPred → Bool
  | .mk c1 p1, .mk c2 p2 => c1 == c2 && beqPred p1 p2

partial def beqExpr : Expr → Expr → Bool
  | .var a, .var b => a == b
  | .bnd a, .bnd b => a == b
  | .val a, .val b => a == b
  | .math s1 m1, .math s2 m2 => s1 == s2 && m1 == m2
  | .enum_ a, .enum_ b => a == b
  | .param a, .param b => a == b
  | .intrinsic a, .intrinsic b => a == b
  | .fieldName a, .fieldName b => a == b
  | .nt n1 a1, .nt n2 a2 => n1 == n2 && a1 == a2
  | .prod a, .prod b => a == b
  | .codeUnit c1 h1 l1, .codeUnit c2 h2 l2 => c1 == c2 && h1 == h2 && l1 == l2
  | .codePoint c1 h1 l1, .codePoint c2 h2 l2 => c1 == c2 && h1 == h2 && l1 == l2
  | .code a, .code b => a == b
  | .term a, .term b => a == b
  | .call c1 a1, .call c2 a2 => c1 == c2 && listEqBy beqExpr a1 a2
  | .callAt r1 a1, .callAt r2 a2 => r1 == r2 && listEqBy beqExpr a1 a2
  | .sdo n1 s1 a1, .sdo n2 s2 a2 => n1 == n2 && beqExpr s1 s2 && listEqBy beqExpr a1 a2
  | .component n1 s1, .component n2 s2 => n1 == n2 && beqExpr s1 s2
  | .field o1 n1, .field o2 n2 => beqExpr o1 o2 && n1 == n2
  | .iMethod o1 n1 a1, .iMethod o2 n2 a2 => beqExpr o1 o2 && n1 == n2 && listEqBy beqExpr a1 a2
  | .cMethod o1 n1 a1, .cMethod o2 n2 a2 => beqExpr o1 o2 && n1 == n2 && listEqBy beqExpr a1 a2
  | .apply f1 a1, .apply f2 a2 => beqExpr f1 f2 && listEqBy beqExpr a1 a2
  | .index o1 i1, .index o2 i2 => beqExpr o1 o2 && beqExpr i1 i2
  | .q a, .q b => beqExpr a b
  | .bang a, .bang b => beqExpr a b
  | .un op1 a, .un op2 b => op1 == op2 && beqExpr a b
  | .bin op1 l1 r1, .bin op2 l2 r2 => op1 == op2 && beqExpr l1 l2 && beqExpr r1 r2
  | .paren a, .paren b => beqExpr a b
  | .list a, .list b => listEqBy beqExpr a b
  | .record s1 f1, .record s2 f2 => s1 == s2 && listEqBy beqRecordFieldExpr f1 f2
  | .resumedWith a, .resumedWith b => beqExpr a b
  | .thisNode, .thisNode => true
  | .child i1 n1, .child i2 n2 => i1 == i2 && n1 == n2
  | .childOf s1 n1, .childOf s2 n2 => beqExpr s1 s2 && n1 == n2
  | .thisValue, .thisValue => true
  | .newTarget, .newTarget => true
  | .xref a, .xref b => a == b
  | .closure a, .closure b => a == b
  | .table a, .table b => a == b
  | .definition a, .definition b => a == b
  | .tableStep t1 k1, .tableStep t2 k2 => t1 == t2 && beqExpr k1 k2
  | .data a, .data b => a == b
  | .ofCond a, .ofCond b => beqCond a b
  | _, _ => false

partial def beqPred : Pred → Pred → Bool
  | .isVal n1 ne1 v1, .isVal n2 ne2 v2 => n1 == n2 && ne1 == ne2 && listEqBy beqExpr v1 v2
  | .isTy n1 ne1 t1, .isTy n2 ne2 t2 => n1 == n2 && ne1 == ne2 && listEqBy beqTyExpr t1 t2
  | .call c1 a1 n1, .call c2 a2 n2 => c1 == c2 && listEqBy beqExpr a1 a2 && n1 == n2
  | _, _ => false

partial def beqCond : Cond → Cond → Bool
  | .preds s1 f1 r1, .preds s2 f2 r2 => beqExpr s1 s2 && beqPred f1 f2 && listEqBy beqConjPred r1 r2
  | .rel op1 l1 r1, .rel op2 l2 r2 => op1 == op2 && beqExpr l1 l2 && beqExpr r1 r2
  | .and a, .and b => listEqBy beqCond a b
  | .or a, .or b => listEqBy beqCond a b
  | .paren a, .paren b => beqCond a b
  | .alg a, .alg b => a == b
  | .expr a, .expr b => beqExpr a b
  | .pass a, .pass b => a == b
  | _, _ => false

partial def beqTyExpr : TyExpr → TyExpr → Bool
  | .sort m1 s1, .sort m2 s2 => m1 == m2 && s1 == s2
  | .listOf a, .listOf b => beqTyExpr a b
  | .seqOf a, .seqOf b => beqTyExpr a b
  | .union a, .union b => listEqBy beqTyExpr a b
  | .completion a, .completion b => optEqBy beqTyExpr a b
  | .interval b1 l1 h1, .interval b2 l2 h2 => beqTyExpr b1 b2 && beqExpr l1 l2 && beqExpr h1 h2
  | .value a, .value b => beqExpr a b
  | .var a, .var b => a == b
  | .nt a, .nt b => a == b
  | .record a, .record b => listEqBy beqRecordFieldTy a b
  | .that b1 f1 r1, .that b2 f2 r2 => beqTyExpr b1 b2 && beqPred f1 f2 && listEqBy beqConjPred r1 r2
  | .pred a, .pred b => beqPred a b
  | .butNot b1 e1, .butNot b2 e2 => beqTyExpr b1 b2 && beqTyExpr e1 e2
  | .doc a, .doc b => a == b
  | _, _ => false

end

def beqPlace : Place → Place → Bool
  | .var a, .var b => a == b
  | .field o1 n1, .field o2 n2 => beqExpr o1 o2 && n1 == n2
  | .expr a, .expr b => beqExpr a b
  | _, _ => false

mutual

partial def beqBody : Body → Body → Bool
  | .inline a, .inline b => beqStmt a b
  | .block a, .block b => listEqBy beqStmt a b
  | _, _ => false

partial def beqArm : Arm → Arm → Bool
  | .mk c1 b1, .mk c2 b2 => optEqBy beqCond c1 c2 && beqBody b1 b2

partial def beqStmt : Stmt → Stmt → Bool
  | .let_ x1 v1, .let_ x2 v2 => x1 == x2 && beqExpr v1 v2
  | .set p1 v1, .set p2 v2 => beqPlace p1 p2 && beqExpr v1 v2
  | .ret v1, .ret v2 => optEqBy beqExpr v1 v2
  | .perform e1, .perform e2 => beqExpr e1 e2
  | .if_ c1 b1 a1 e1, .if_ c2 b2 a2 e2 =>
    beqCond c1 c2 && beqBody b1 b2 && listEqBy beqArm a1 a2 && optEqBy beqArm e1 e2
  | .ifElse c1 t1 e1, .ifElse c2 t2 e2 => beqCond c1 c2 && beqStmt t1 t2 && beqStmt e1 e2
  | .assert c1, .assert c2 => beqCond c1 c2
  | .assertAlways c1, .assertAlways c2 => beqCond c1 c2
  | .assertIf g1 c1, .assertIf g2 c2 => beqCond g1 g2 && beqCond c1 c2
  | .unreachable a, .unreachable b => a == b
  | .throwVal a, .throwVal b => beqExpr a b
  | .note a, .note b => a == b
  | .repeat_ a, .repeat_ b => listEqBy beqStmt a b
  | .repeatWhile c1 s1, .repeatWhile c2 s2 => beqCond c1 c2 && listEqBy beqStmt s1 s2
  | .repeatUntil c1 s1, .repeatUntil c2 s2 => beqCond c1 c2 && listEqBy beqStmt s1 s2
  | .forEach x1 t1 l1 r1 b1, .forEach x2 t2 l2 r2 b2 =>
    x1 == x2 && optEqBy beqTyExpr t1 t2 && beqExpr l1 l2 && r1 == r2 && beqBody b1 b2
  | .forEachRec f1 x1 l1 b1, .forEachRec f2 x2 l2 b2 =>
    f1 == f2 && x1 == x2 && beqExpr l1 l2 && beqBody b1 b2
  | .forRange x1 l1 li1 h1 hi1 d1 b1, .forRange x2 l2 li2 h2 hi2 d2 b2 =>
    x1 == x2 && beqExpr l1 l2 && li1 == li2 && beqExpr h1 h2 && hi1 == hi2 && d1 == d2 && beqBody b1 b2
  | .forKeys x1 o1 c1 ord1 b1, .forKeys x2 o2 c2 ord2 b2 =>
    x1 == x2 && beqExpr o1 o2 && beqCond c1 c2 && ord1 == ord2 && beqBody b1 b2
  | .forIndex x1 l1 b1, .forIndex x2 l2 b2 => x1 == x2 && beqExpr l1 l2 && beqBody b1 b2
  | .forChildren x1 b1, .forChildren x2 b2 => x1 == x2 && beqBody b1 b2
  | .forChildrenOf x1 e1 b1, .forChildrenOf x2 e2 b2 => x1 == x2 && beqExpr e1 e2 && beqBody b1 b2
  | .repeatN n1 s1, .repeatN n2 s2 => beqExpr n1 n2 && listEqBy beqStmt s1 s2
  | .suspend c1 m1, .suspend c2 m2 => beqExpr c1 c2 && m1 == m2
  | .push c1 m1, .push c2 m2 => beqExpr c1 c2 && m1 == m2
  | .remove c1 m1, .remove c2 m2 => beqExpr c1 c2 && m1 == m2
  | .removeRestore c1 r1, .removeRestore c2 r2 => beqExpr c1 c2 && beqExpr r1 r2
  | .resumeTop, .resumeTop => true
  | .resumeLet c1 v1 x1, .resumeLet c2 v2 x2 => beqExpr c1 c2 && beqExpr v1 v2 && x1 == x2
  | .resume c1 v1, .resume c2 v2 => beqExpr c1 c2 && beqExpr v1 v2
  | .setCodeState c1 f1, .setCodeState c2 f2 => beqExpr c1 c2 && beqExpr f1 f2
  | .block a, .block b => listEqBy beqStmt a b
  | _, _ => false

end

partial def beqEarlySent : EarlySent → EarlySent → Bool
  | .syntaxError e1 c1 u1, .syntaxError e2 c2 u2 =>
    e1 == e2 && beqCond c1 c2 &&
      optEqBy (fun (f1, k1) (f2, k2) => f1 == f2 && beqCond k1 k2) u1 u2
  | .syntaxErrorIns a1 b1, .syntaxErrorIns a2 b2 => beqCond a1 a2 && beqCond b1 b2
  | .mustCover e1 t1, .mustCover e2 t2 => beqExpr e1 e2 && beqTyExpr t1 t2
  | .rulesApplied p1 c1, .rulesApplied p2 c2 => p1 == p2 && c1 == c2
  | .ifInline c1 i1, .ifInline c2 i2 => beqCond c1 c2 && beqEarlySent i1 i2
  | .info s1, .info s2 => beqStmt s1 s2
  | .notApplied c1 s1, .notApplied c2 s2 => beqCond c1 c2 && beqStmt s1 s2
  | .forEachIn x1 t1 l1 c1 s1, .forEachIn x2 t2 l2 c2 s2 =>
    x1 == x2 && beqTyExpr t1 t2 && beqExpr l1 l2 && beqCond c1 c2 && beqStmt s1 s2
  | .stmt s1, .stmt s2 => beqStmt s1 s2
  | _, _ => false

def beqEarlyRow (a b : EarlyRow) : Bool :=
  a.id == b.id &&
  a.sdo == b.sdo &&
  a.modifies == b.modifies &&
  a.prods == b.prods &&
  a.keys == b.keys &&
  a.vars == b.vars &&
  listEqBy beqEarlySent a.sentences b.sentences

-- ============================================================================
-- RenderUnit & Step Renderer (`alg_render.rs`)
-- ============================================================================

inductive UnitKind where
  | none
  | stmts (path : String)
  | closure (site : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

structure RenderUnit where
  stmtIdx : Nat
  armIdx : Nat
  spectecSrc : String
  text : String
  kind : UnitKind
  kids : Array RenderUnit
  deriving Repr, Inhabited

def renderNumeral (n : Numeral) : String :=
  match n with
  | .dec v => toString v
  | .hex _ d => s!"0x{d}"
  | .frac w f p =>
    let fStr := toString f
    let width := p.toNat
    let pad := if fStr.length < width then String.ofList (List.replicate (width - fStr.length) '0') else ""
    s!"{w}.{pad}{fStr}"

def renderMag (m : Mag) : String :=
  match m with
  | .num n => renderNumeral n
  | .inf => "∞"

def renderSign (s : Sign) : String :=
  match s with
  | .none => ""
  | .plus => "+"
  | .minus => "-"

def renderSub (s : Sub) : String :=
  match s with
  | .none => ""
  | .f => "<sub>𝔽</sub>"
  | .z => "<sub>ℤ</sub>"

def writtenText (s : String) : String :=
  (s.replace "&" "&amp;").replace "<" "&lt;"

def renderVal (v : ValLit) : String :=
  match v with
  | .undefined => "*undefined*"
  | .null => "*null*"
  | .bool true => "*true*"
  | .bool false => "*false*"
  | .this => "*this*"
  | .str s => s!"*\"{writtenText s}\"*"
  | .nan sb => s!"*NaN*{renderSub sb}"
  | .num sg m sb => s!"*{renderSign sg}{renderMag m}*{renderSub sb}"
  | .err f => s!"*{f}*"
  | .bigN n => s!"`{renderNumeral n}n`"

def varText (x : String) : String :=
  match stripPrefix? x "#" with
  | some rest => rest
  | none => s!"_{x}_"

def englishStrs (conj : String) (xs : List String) : String :=
  englishList xs.toArray conj

def cloWords (k : CloKind) : String :=
  match k with
  | .abstract => "Abstract Closure"
  | .job => "Job Abstract Closure"
  | .matcher => "Matcher"
  | .matcherContinuation => "MatcherContinuation"
  | .readModifyWrite => "read-modify-write modification function"

def startsWithAEIO (s : String) : Bool :=
  s.startsWith "A" || s.startsWith "E" || s.startsWith "I" || s.startsWith "O"

def startsWithSortAn (s : String) : Bool :=
  s.startsWith "A" || s.startsWith "E" || s.startsWith "I" || s.startsWith "O" || s.startsWith "U" ||
  s.startsWith "a" || s.startsWith "e" || s.startsWith "i" || s.startsWith "o"

mutual

partial def renderCallArg (cx : Ctx) (e : Expr) : String :=
  match e with
  | .thisValue => "*this* value"
  | _ => (renderExpr cx e).inline

partial def renderExpr (cx : Ctx) (e : Expr) : Out :=
  match e with
  | .var x | .bnd x => Out.raw (varText x)
  | .val v => Out.raw (renderVal v)
  | .math sg m => Out.raw s!"{renderSign sg}{renderMag m}"
  | .enum_ en => Out.raw s!"~{en}~"
  | .param p => Out.raw s!"<sub>[{p}]</sub>"
  | .intrinsic f => Out.raw s!"%{f}%"
  | .fieldName f => Out.raw s!"[[{f}]]"
  | .nt n args =>
    if args.isEmpty then
      Out.raw s!"|{n}|"
    else
      let xs := args.map fun a => (if a.plus then "+" else "~") ++ a.param
      Out.raw ("|" ++ n ++ "[" ++ ", ".intercalate xs ++ "]|")
  | .prod ps =>
    let xs := ps.map fun p =>
      match splitOnce? p " " with
      | some (_, rest) =>
        match splitOnce? rest " " with
        | some (_, rhs) => s!"<emu-grammar>{rhs}</emu-grammar>"
        | none => p
      | none => p
    Out.raw (englishStrs "or" xs)
  | .codeUnit _ d nm =>
    match nm with
    | some n => Out.raw s!"0x{d} ({n})"
    | none => Out.raw s!"0x{d}"
  | .codePoint _ d nm =>
    match nm with
    | some n => Out.raw s!"U+{d} ({n})"
    | none => Out.raw s!"U+{d}"
  | .code s => Out.raw ("`" ++ writtenText s ++ "`")
  | .term s => Out.raw ("`" ++ s ++ "`")
  | .call (.alg a) args => Id.run do
    if a.clause == "ph-new-error" then
      if let [.fieldName err] := args then
        let art := if startsWithAEIO err then "an" else "a"
        return Out.raw s!"{art} newly created *{err}* exception"
    if a.clause.startsWith "ph-" then
      if let some t := cx.d.templates.phs.get? a.clause then
        if let some out := renderPhCallWith renderExpr cx t args then
          return out
    let xs := args.map (renderCallArg cx ·)
    return Out.raw s!"{cx.d.opName a.clause}({", ".intercalate xs})"
  | .call (.prim p) args =>
    match renderPrimCallWith renderExpr cx cx.d.templates p args false with
    | some out => out
    | none =>
      let xs := args.map fun x => (renderExpr cx x).inline
      Out.raw s!"{p}({", ".intercalate xs})"
  | .callAt a args =>
    if a.clause.startsWith "ph-" then
      match cx.d.templates.phs.get? a.clause with
      | some t =>
        match renderPhCallWith renderExpr cx t args with
        | some out => out
        | none =>
          let xs := args.map fun x => (renderExpr cx x).inline
          Out.raw s!"{cx.d.opName a.clause}({", ".intercalate xs})"
      | none =>
        let xs := args.map fun x => (renderExpr cx x).inline
        Out.raw s!"{cx.d.opName a.clause}({", ".intercalate xs})"
    else
      let xs := args.map fun x => (renderExpr cx x).inline
      Out.raw s!"{cx.d.opName a.clause}({", ".intercalate xs})"
  | .sdo s sub args =>
    let base := s!"the {s} of {(renderExpr cx sub).inline}"
    match args with
    | [] => Out.raw base
    | [a0] => Out.raw (base ++ s!" with argument {(renderExpr cx a0).inline}")
    | _ =>
      let xs := args.map fun x => (renderExpr cx x).inline
      Out.raw (base ++ s!" with arguments {englishStrs "and" xs}")
  | .component c sub => Out.raw s!"the {c} of {(renderExpr cx sub).inline}"
  | .field o f => Out.raw s!"{(renderExpr cx o).inline}.[[{f}]]"
  | .iMethod o m args =>
    let xs := args.map fun x => (renderExpr cx x).inline
    Out.raw s!"{(renderExpr cx o).inline}.[[{m}]]({", ".intercalate xs})"
  | .cMethod o m args =>
    let xs := args.map fun x => (renderExpr cx x).inline
    Out.raw s!"{(renderExpr cx o).inline}.{m}({", ".intercalate xs})"
  | .apply f args =>
    let xs := args.map fun x => (renderExpr cx x).inline
    Out.raw s!"{(renderExpr cx f).inline}({", ".intercalate xs})"
  | .index o i => Out.raw s!"{(renderExpr cx o).inline}[{(renderExpr cx i).inline}]"
  | .q x => Out.raw s!"? {(renderExpr cx x).inline}"
  | .bang x => Out.raw s!"! {(renderExpr cx x).inline}"
  | .un .neg x => Out.raw s!"-{(renderExpr cx x).inline}"
  | .un .not x => Out.raw s!"not {(renderExpr cx x).inline}"
  | .bin .pow a b => Out.raw s!"{(renderExpr cx a).inline}<sup>{(renderExpr cx b).inline}</sup>"
  | .bin op a b =>
    let os := match op with
      | .add => "+"
      | .sub => "-"
      | .mul => "×"
      | .div => "/"
      | .modulo => "modulo"
      | .plus => "plus"
      | .times => "times"
      | .pow => "^"
    Out.raw s!"{(renderExpr cx a).inline} {os} {(renderExpr cx b).inline}"
  | .paren x => Out.raw s!"({(renderExpr cx x).inline})"
  | .list es =>
    if es.isEmpty then Out.raw "« »"
    else
      let xs := es.map fun x => (renderExpr cx x).inline
      Out.raw ("« " ++ ", ".intercalate xs ++ " »")
  | .record sort fs =>
    let hd := match sort with
      | some s => s!"the {s} "
      | none => ""
    if fs.isEmpty then
      Out.raw (hd ++ "{ }")
    else
      let xs := fs.map fun (.mk f v) => s!"[[{f}]]: {(renderExpr cx v).inline}"
      Out.raw (hd ++ "{ " ++ ", ".intercalate xs ++ " }")
  | .resumedWith x =>
    Out.raw s!"the Completion Record with which {(renderExpr cx x).inline} was just resumed"
  | .thisNode => Out.raw "this Parse Node"
  | .child k n =>
    let ord := match k with
      | 0 => "the first "
      | 1 => "the second "
      | 2 => "the third "
      | 3 => "the derived "
      | 7 => "the fourth "
      | 5 | 6 => ""
      | _ => "the "
    Out.raw s!"{ord}|{n}|"
  | .childOf _ n => Out.raw s!"|{n}|"
  | .thisValue => Out.raw "the *this* value"
  | .newTarget => Out.raw "NewTarget"
  | .xref c => Out.raw s!"<emu-xref href=\"#{c}\"></emu-xref>"
  | .closure site =>
    if site < cx.closures.size then
      let l := cx.closures[site]!
      let params := match l.params with
        | none => "no parameters"
        | some ps => "parameters (" ++ ", ".intercalate (ps.map varText) ++ ")"
      let caps :=
        if l.captures.isEmpty then "nothing"
        else englishStrs "and" (l.captures.map varText)
      let atom := if l.atomic then " atomically" else ""
      Out.raw s!"a new {cloWords l.kind} with {params} that captures {caps} and performs the following steps{atom} when called:"
    else
      Out.raw s!"<closure {site}>"
  | .table t => Out.raw s!"<emu-xref href=\"#{t}\"></emu-xref>"
  | .definition c => Out.raw s!"the definition specified in <emu-xref href=\"#{c}\"></emu-xref>"
  | .tableStep t k =>
    Out.raw s!"the value that {(renderExpr cx k).inline} corresponds to in <emu-xref href=\"#{t}\"></emu-xref>"
  | .data (.sort s) => Out.raw s
  | .data (.choice i) => Out.raw s!"choice {i}"
  | .data .absent => Out.raw "absent"
  | .ofCond c => renderCond cx c

partial def renderPred (cx : Ctx) (p : Pred) : String :=
  match p with
  | .isVal neg neither vals =>
    let vs := vals.map fun v => (renderExpr cx v).inline
    if neither then
      s!"is neither {englishStrs "nor" vs}"
    else
      let notStr := if neg then "not " else ""
      let hd := if vs.length > 2 then "one of " else ""
      s!"is {notStr}{hd}{englishStrs "or" vs}"
  | .isTy neg neither tys =>
    let ts := tys.map (renderTy cx ·)
    if neither then
      s!"is neither {englishStrs "nor" ts}"
    else
      let notStr := if neg then "not " else ""
      let hd := if ts.length > 2 then "one of " else ""
      s!"is {notStr}{hd}{englishStrs "or" ts}"
  | .call (.alg a) args neg =>
    if a.clause.startsWith "ph-" then
      match cx.d.templates.phs.get? a.clause with
      | some t =>
        match renderPhCallWith renderExpr cx t args with
        | some out => out.inline
        | none =>
          let xs := args.map fun x => (renderExpr cx x).inline
          let kw := if neg then "fails" else "satisfies"
          s!"{kw} {cx.d.opName a.clause}({", ".intercalate xs})"
      | none =>
        let xs := args.map fun x => (renderExpr cx x).inline
        let kw := if neg then "fails" else "satisfies"
        s!"{kw} {cx.d.opName a.clause}({", ".intercalate xs})"
    else
      let xs := args.map fun x => (renderExpr cx x).inline
      let kw := if neg then "fails" else "satisfies"
      s!"{kw} {cx.d.opName a.clause}({", ".intercalate xs})"
  | .call (.prim pr) args neg =>
    if !neg then
      match renderPrimCallWith renderExpr cx cx.d.templates pr args false with
      | some out => out.inline
      | none =>
        let xs := args.map fun x => (renderExpr cx x).inline
        s!"satisfies {pr}({", ".intercalate xs})"
    else
      match pr, args with
      | "HasSlot", [a0] => s!"does not have a {(renderExpr cx a0).inline} internal slot"
      | "HasField", [a0] => s!"does not have a {(renderExpr cx a0).inline} field"
      | "Contains", [a0] => s!"does not contain {(renderExpr cx a0).inline}"
      | "IsEmpty", [] => "is not empty"
      | "Present", [] => "is not present"
      | "IsFinite", [] => "is not finite"
      | _, _ =>
        let xs := args.map fun x => (renderExpr cx x).inline
        s!"fails {pr}({", ".intercalate xs})"

partial def renderCond (cx : Ctx) (c : Cond) : Out :=
  match c with
  | .preds e p rest => Id.run do
    let mut s := s!"{(renderExpr cx e).inline} {renderPred cx p}"
    for (.mk j pr) in rest do
      let js := match j with | .and => "and" | .or => "or"
      s := s ++ s!" {js} {renderPred cx pr}"
    return Out.raw s
  | .rel op a b =>
    let os := match op with
      | .lt => "&lt;"
      | .le => "≤"
      | .gt => ">"
      | .ge => "≥"
      | .eq => "="
      | .ne => "≠"
    Out.raw s!"{(renderExpr cx a).inline} {os} {(renderExpr cx b).inline}"
  | .and cs =>
    let xs := cs.map fun x => (renderCond cx x).inline
    Out.raw (" and ".intercalate xs)
  | .or cs =>
    let xs := cs.map fun x => (renderCond cx x).inline
    Out.raw (" or ".intercalate xs)
  | .paren x => Out.raw s!"({(renderCond cx x).inline})"
  | .alg _ => Out.raw "the following algorithm returns *true*:"
  | .expr e => renderExpr cx e
  | .pass k => Out.raw k

partial def renderTy (cx : Ctx) (t : TyExpr) : String :=
  match t with
  | .sort mods sort =>
    let base := if mods.isEmpty then sort else " ".intercalate mods ++ " " ++ sort
    let article := if startsWithSortAn base then "an" else "a"
    if sort == "anything" then base else s!"{article} {base}"
  | .listOf inner => s!"a List of {renderTy cx inner}"
  | .seqOf inner => s!"a sequence of {renderTy cx inner}"
  | .union ts => englishStrs "or" (ts.map (renderTy cx ·))
  | .completion none => "a Completion Record"
  | .completion (some inner) => s!"a normal completion containing {renderTy cx inner}"
  | .interval base lo hi =>
    s!"{renderTy cx base} in the inclusive interval from {(renderExpr cx lo).inline} to {(renderExpr cx hi).inline}"
  | .value e => (renderExpr cx e).inline
  | .var x => varText x
  | .nt n => s!"|{n}|"
  | .record fs =>
    let xs := fs.map fun (.mk f ty) => s!"[[{f}]] ({renderTy cx ty})"
    s!"a Record with fields {englishStrs "and" xs}"
  | .that base p rest => Id.run do
    let mut s := s!"{renderTy cx base} that {renderPred cx p}"
    for (.mk j pr) in rest do
      let js := match j with | .and => "and" | .or => "or"
      s := s ++ s!" {js} {renderPred cx pr}"
    return s
  | .pred p => renderPred cx p
  | .butNot a b => s!"{renderTy cx a}, but not {renderTy cx b}"
  | .doc s => s

end

def renderPhCall (cx : Ctx) (t : PhTemplate) (args : List Expr) : Option Out :=
  renderPhCallWith renderExpr cx t args

def renderPrimCall (cx : Ctx) (templates : CallTemplates) (name : String) (args : List Expr) (wantStmt : Bool) : Option Out :=
  renderPrimCallWith renderExpr cx templates name args wantStmt

partial def findClosureInExpr (e : Expr) : Option Nat :=
  let rec findInList (es : List Expr) : Option Nat :=
    match es with
    | [] => none
    | x :: xs =>
      match findClosureInExpr x with
      | some k => some k
      | none => findInList xs
  match e with
  | .closure k => some k
  | .call _ args | .callAt _ args | .list args => findInList args
  | .sdo _ sub args | .iMethod sub _ args | .cMethod sub _ args | .apply sub args =>
    match findClosureInExpr sub with
    | some k => some k
    | none => findInList args
  | .component _ x | .field x _ | .q x | .bang x | .un _ x | .paren x
  | .resumedWith x | .childOf x _ | .tableStep _ x =>
    findClosureInExpr x
  | .index a b | .bin _ a b =>
    match findClosureInExpr a with
    | some k => some k
    | none => findClosureInExpr b
  | .record _ fs =>
    let rec findInFields : List RecordFieldExpr → Option Nat
      | [] => none
      | .mk _ v :: rest =>
        match findClosureInExpr v with
        | some k => some k
        | none => findInFields rest
    findInFields fs
  | _ => none

def lowerFirst (s : String) : String :=
  match s.toList with
  | [] => ""
  | c :: cs => String.ofList (c.toLower :: cs)

def trimEndDots (s : String) : String := Id.run do
  let mut cur := s
  while cur.endsWith "." do
    cur := (stripSuffix? cur ".").getD cur
  return cur

def isClosureExpr : Expr → Bool
  | .closure _ => true
  | _ => false

partial def renderLeafStmtLine (cx : Ctx) (s : Stmt) : String :=
  match s with
  | .let_ x e =>
    let ex := (renderExpr cx e).inline
    let stop := if isClosureExpr e then "" else "."
    s!"Let {varText x} be {ex}{stop}"
  | .set p e =>
    let ps := match p with
      | .var x => varText x
      | .field o f => s!"{(renderExpr cx o).inline}.[[{f}]]"
      | .expr x => (renderExpr cx x).inline
    match e with
    | .definition c => s!"Set {ps} as specified in <emu-xref href=\"#{c}\"></emu-xref>."
    | _ =>
      let stop := if isClosureExpr e then "" else "."
      s!"Set {ps} to {(renderExpr cx e).inline}{stop}"
  | .ret none => "Return."
  | .ret (some e) =>
    let stop := if isClosureExpr e then "" else "."
    s!"Return {(renderExpr cx e).inline}{stop}"
  | .perform (.call (.alg a) args) =>
    if a.clause.startsWith "ph-" then
      match cx.d.templates.phs.get? a.clause with
      | some t =>
        if t.kind == "step" then
          match renderPhCall cx t args with
          | some o => o.inline
          | none =>
            let xs := args.map (renderCallArg cx ·)
            s!"Perform {cx.d.opName a.clause}({", ".intercalate xs})."
        else
          let xs := args.map (renderCallArg cx ·)
          s!"Perform {cx.d.opName a.clause}({", ".intercalate xs})."
      | none =>
        let xs := args.map (renderCallArg cx ·)
        s!"Perform {cx.d.opName a.clause}({", ".intercalate xs})."
    else
      s!"Perform {(renderExpr cx (.call (.alg a) args)).inline}."
  | .perform (.call (.prim p) args) =>
    match renderPrimCall cx cx.d.templates p args true with
    | some o => s!"{o.inline}."
    | none =>
      let xs := args.map fun a => (renderExpr cx a).inline
      s!"Perform {p}({", ".intercalate xs})."
  | .perform e => s!"Perform {(renderExpr cx e).inline}."
  | .ifElse c s1 s2 =>
    let l1 := lowerFirst (trimEndDots (renderLeafStmtLine cx s1))
    let l2 := lowerFirst (renderLeafStmtLine cx s2)
    s!"If {(renderCond cx c).inline}, {l1}; else {l2}"
  | .assert c | .assertAlways c => s!"Assert: {(renderCond cx c).inline}."
  | .assertIf c d => s!"Assert: If {(renderCond cx c).inline}, then {(renderCond cx d).inline}."
  | .unreachable _ => "Assert: This step is never reached."
  | .throwVal (.call (.alg a) args) =>
    if a.clause == "ph-new-error" then
      if let [.fieldName err] := args then
        let art := if startsWithAEIO err then "an" else "a"
        s!"Throw {art} *{err}* exception."
      else
        s!"Throw {(renderExpr cx (.call (.alg a) args)).inline}."
    else
      s!"Throw {(renderExpr cx (.call (.alg a) args)).inline}."
  | .throwVal (.val (.err err)) =>
    let art := if startsWithAEIO err then "an" else "a"
    s!"Throw {art} *{err}* exception."
  | .throwVal e => s!"Throw {(renderExpr cx e).inline}."
  | .note t => s!"NOTE: {t}"
  | .suspend e v =>
    let extra := if v == 1 then " and remove it from the execution context stack" else ""
    s!"Suspend {(renderExpr cx e).inline}{extra}."
  | .push e _ =>
    let ex := (renderExpr cx e).inline
    s!"Push {ex} onto the execution context stack; {ex} is now the running execution context."
  | .remove e v =>
    let extra :=
      if v == 0 then
        " and restore the execution context that is at the top of the execution context stack as the running execution context"
      else ""
    s!"Remove {(renderExpr cx e).inline} from the execution context stack{extra}."
  | .removeRestore e r =>
    s!"Remove {(renderExpr cx e).inline} from the execution context stack and restore {(renderExpr cx r).inline} as the running execution context."
  | .resumeTop =>
    "Resume the context that is now on the top of the execution context stack as the running execution context."
  | .resumeLet ctx val x =>
    s!"Resume the suspended evaluation of {(renderExpr cx ctx).inline} passing {(renderExpr cx val).inline} as the result of the operation that suspended it. Let {varText x} be the Completion Record passed by the resumed computation."
  | .resume ctx v =>
    s!"Resume {(renderExpr cx ctx).inline}, passing {(renderExpr cx v).inline}."
  | .setCodeState ctx v =>
    s!"Set the code evaluation state of {(renderExpr cx ctx).inline} such that when evaluation is resumed for that execution context, {(renderExpr cx v).inline} will be called with no arguments."
  | _ => printStmt 0 s

def stmtClosure (s : Stmt) : Option Nat :=
  match s with
  | .let_ _ e | .set _ e | .perform e | .throwVal e => findClosureInExpr e
  | .ret (some e) => findClosureInExpr e
  | _ => none

mutual

partial def renderBodyPair
    (cx : Ctx)
    (headText : String)
    (condText : Option String)
    (bd : Body)
    (ind : Nat)
    (pathPrefix : String)
    (stSrc : String)
    (sIdx aIdx : Nat) : RenderUnit :=
  match bd with
  | .inline st =>
    let inline := lowerFirst (renderLeafStmtLine cx st)
    let text := match condText with
      | some c => s!"{headText} {c}, {inline}"
      | none => s!"{headText}, {inline}"
    match stmtClosure st with
    | some cl =>
      let kunits := renderUnitsAt cx cx.closures[cl]!.body.toArray (ind + 2) s!"cl{cl}"
      { stmtIdx := sIdx, armIdx := aIdx, spectecSrc := stSrc, text, kind := .closure cl, kids := kunits }
    | none =>
      { stmtIdx := sIdx, armIdx := aIdx, spectecSrc := stSrc, text, kind := .none, kids := #[] }
  | .block ns =>
    let text := match condText with
      | some c => s!"{headText} {c}, then"
      | none => s!"{headText},"
    let kunits := renderUnitsAt cx ns.toArray (ind + 2) pathPrefix
    { stmtIdx := sIdx, armIdx := aIdx, spectecSrc := stSrc, text, kind := .stmts pathPrefix, kids := kunits }

partial def renderUnitsAt (cx : Ctx) (stmts : Array Stmt) (ind : Nat) (path : String) : Array RenderUnit := Id.run do
  let mut out : Array RenderUnit := #[]
  for sIdx in [0:stmts.size] do
    let s := stmts[sIdx]!
    let pHere := s!"{path}/{sIdx}"
    match s with
    | .if_ c bd arms els =>
      let condS := (renderCond cx c).inline
      let stSrc := printStmt ind s
      out := out.push (renderBodyPair cx "If" (some condS) bd ind s!"{pHere}:then" stSrc sIdx 0)
      let armsArr := arms.toArray
      for ai in [0:armsArr.size] do
        let (.mk condOpt armBody) := armsArr[ai]!
        let ac := (renderCond cx condOpt.get!).inline
        out := out.push (renderBodyPair cx "Else if" (some ac) armBody ind s!"{pHere}:elif:{ai}" s!"else_if #{ai} of {pHere}" sIdx (ai + 1))
      if let some (.mk _ elBody) := els then
        out := out.push (renderBodyPair cx "Else" none elBody ind s!"{pHere}:else" s!"else of {pHere}" sIdx (armsArr.size + 1))
    | .repeat_ ns =>
      let stSrc := printStmt ind s
      let doP := s!"{pHere}:do"
      let kunits := renderUnitsAt cx ns.toArray (ind + 2) doP
      out := out.push { stmtIdx := sIdx, armIdx := 0, spectecSrc := stSrc, text := "Repeat,", kind := .stmts doP, kids := kunits }
    | .repeatWhile c ns =>
      let stSrc := printStmt ind s
      let doP := s!"{pHere}:do"
      let kunits := renderUnitsAt cx ns.toArray (ind + 2) doP
      out := out.push { stmtIdx := sIdx, armIdx := 0, spectecSrc := stSrc, text := s!"Repeat, while {(renderCond cx c).inline},", kind := .stmts doP, kids := kunits }
    | .repeatUntil c ns =>
      let stSrc := printStmt ind s
      let doP := s!"{pHere}:do"
      let kunits := renderUnitsAt cx ns.toArray (ind + 2) doP
      out := out.push { stmtIdx := sIdx, armIdx := 0, spectecSrc := stSrc, text := s!"Repeat, until {(renderCond cx c).inline},", kind := .stmts doP, kids := kunits }
    | .repeatN e ns =>
      let stSrc := printStmt ind s
      let doP := s!"{pHere}:do"
      let kunits := renderUnitsAt cx ns.toArray (ind + 2) doP
      out := out.push { stmtIdx := sIdx, armIdx := 0, spectecSrc := stSrc, text := s!"Repeat {(renderExpr cx e).inline} times:", kind := .stmts doP, kids := kunits }
    | .forEach x ty list rev body =>
      let stSrc := printStmt ind s
      let ts := match ty with
        | none => "element "
        | some t => s!"{renderTy cx t} "
      let r := if rev then " in reverse List order," else ""
      let text := s!"For each {ts}{varText x} of {(renderExpr cx list).inline},{r} do"
      let doP := s!"{pHere}:do"
      let (kind, kids) := match body with
        | .block ns => (UnitKind.stmts doP, renderUnitsAt cx ns.toArray (ind + 2) doP)
        | .inline _ => (UnitKind.none, #[])
      out := out.push { stmtIdx := sIdx, armIdx := 0, spectecSrc := stSrc, text, kind, kids }
    | .forEachRec fields x list body =>
      let stSrc := printStmt ind s
      let fs := fields.map fun f => s!"[[{f}]]"
      let text := "For each Record { " ++ ", ".intercalate fs ++ " } " ++ s!"{varText x} of {(renderExpr cx list).inline}, do"
      let doP := s!"{pHere}:do"
      let (kind, kids) := match body with
        | .block ns => (UnitKind.stmts doP, renderUnitsAt cx ns.toArray (ind + 2) doP)
        | .inline _ => (UnitKind.none, #[])
      out := out.push { stmtIdx := sIdx, armIdx := 0, spectecSrc := stSrc, text, kind, kids }
    | .forRange x lo loIncl hi hiIncl desc body =>
      let stSrc := printStmt ind s
      let c1 := if loIncl then "≤" else "&lt;"
      let c2 := if hiIncl then "≤" else "&lt;"
      let ord := if desc then "descending" else "ascending"
      let xv := varText x
      let text := s!"For each integer {xv} such that {(renderExpr cx lo).inline} {c1} {xv} {c2} {(renderExpr cx hi).inline}, in {ord} order, do"
      let doP := s!"{pHere}:do"
      let (kind, kids) := match body with
        | .block ns => (UnitKind.stmts doP, renderUnitsAt cx ns.toArray (ind + 2) doP)
        | .inline _ => (UnitKind.none, #[])
      out := out.push { stmtIdx := sIdx, armIdx := 0, spectecSrc := stSrc, text, kind, kids }
    | .forKeys x obj cond order body =>
      let stSrc := printStmt ind s
      let ord := match order with
        | 0 => "in ascending numeric index order"
        | 1 => "in ascending chronological order of property creation"
        | _ => "in descending numeric index order"
      let text := s!"For each own property key {varText x} of {(renderExpr cx obj).inline} such that {(renderCond cx cond).inline}, {ord}, do"
      let doP := s!"{pHere}:do"
      let (kind, kids) := match body with
        | .block ns => (UnitKind.stmts doP, renderUnitsAt cx ns.toArray (ind + 2) doP)
        | .inline _ => (UnitKind.none, #[])
      out := out.push { stmtIdx := sIdx, armIdx := 0, spectecSrc := stSrc, text, kind, kids }
    | .forIndex x list body =>
      let stSrc := printStmt ind s
      let text := s!"For each index {varText x} of {(renderExpr cx list).inline}, do"
      let doP := s!"{pHere}:do"
      let (kind, kids) := match body with
        | .block ns => (UnitKind.stmts doP, renderUnitsAt cx ns.toArray (ind + 2) doP)
        | .inline _ => (UnitKind.none, #[])
      out := out.push { stmtIdx := sIdx, armIdx := 0, spectecSrc := stSrc, text, kind, kids }
    | .forChildren x body =>
      let stSrc := printStmt ind s
      let text := s!"For each child node {varText x} of this Parse Node, do"
      let doP := s!"{pHere}:do"
      let (kind, kids) := match body with
        | .block ns => (UnitKind.stmts doP, renderUnitsAt cx ns.toArray (ind + 2) doP)
        | .inline _ => (UnitKind.none, #[])
      out := out.push { stmtIdx := sIdx, armIdx := 0, spectecSrc := stSrc, text, kind, kids }
    | .forChildrenOf x expr body =>
      let stSrc := printStmt ind s
      let text := s!"For each child node {varText x} of {(renderExpr cx expr).inline}, do"
      let doP := s!"{pHere}:do"
      let (kind, kids) := match body with
        | .block ns => (UnitKind.stmts doP, renderUnitsAt cx ns.toArray (ind + 2) doP)
        | .inline _ => (UnitKind.none, #[])
      out := out.push { stmtIdx := sIdx, armIdx := 0, spectecSrc := stSrc, text, kind, kids }
    | .block _ =>
      let stSrc := printStmt ind s
      out := out.push { stmtIdx := sIdx, armIdx := 0, spectecSrc := stSrc, text := "<block>", kind := .none, kids := #[] }
    | _ =>
      let stSrc := printStmt ind s
      let text := renderLeafStmtLine cx s
      let (kind, kids) := match stmtClosure s with
        | some cl => (UnitKind.closure cl, renderUnitsAt cx cx.closures[cl]!.body.toArray (ind + 2) s!"cl{cl}")
        | none => (UnitKind.none, #[])
      out := out.push { stmtIdx := sIdx, armIdx := 0, spectecSrc := stSrc, text, kind, kids }
  return out

end

def renderEquationLine (cx : Ctx) (r : SdoRowDef) : Option String := Id.run do
  let gs := r.keys.map fun k => s!"<emu-grammar>{k}</emu-grammar>"
  let gStr ← match gs with
    | [] => return none
    | [a] => pure a
    | [a, b] => pure s!"{a} or of {b}"
    | _ => pure (" or of ".intercalate gs)
  let stepsArr := r.steps.toArray
  let tail ←
    if stepsArr.size == 1 then
      match stepsArr[0]! with
      | .if_ c (.inline (.ret (some e1))) [] (some (.mk _ (.inline (.ret (some e2))))) =>
        pure s!"{(renderExpr cx e1).inline} if {(renderCond cx c).inline}. Otherwise, it is {(renderExpr cx e2).inline}"
      | .ret (some e) =>
        pure (renderExpr cx e).inline
      | _ => return none
    else if stepsArr.size > 1 then
      let .ret (some e) := stepsArr[stepsArr.size - 1]!
        | return none
      let mut s := (renderExpr cx e).inline
      for i in [0 : stepsArr.size - 1] do
        let .let_ v val := stepsArr[i]!
          | return none
        let kw := if i == 0 then "where" else "and"
        s := s ++ s!", {kw} {varText v} is {(renderExpr cx val).inline}"
      pure s
    else
      return none
  return some s!"The {r.sdo} of {gStr} is {tail}."

partial def renderEarlySent (cx : Ctx) (s : EarlySent) : String :=
  match s with
  | .syntaxError early cond unless_ =>
    let hd := if early then "It is an early Syntax Error if" else "It is a Syntax Error if"
    let u := match unless_ with
      | none => ""
      | some (.plain, k) => s!" unless {(renderCond cx k).inline}"
      | some (.comma, k) => s!", unless {(renderCond cx k).inline}"
      | some (.optional, k) => s!"<span normative-optional>, unless {(renderCond cx k).inline}</span>"
    s!"{hd} {(renderCond cx cond).inline}{u}."
  | .syntaxErrorIns a b =>
    s!"It is a Syntax Error if {(renderCond cx a).inline} <ins>and {(renderCond cx b).inline}</ins>."
  | .mustCover p t =>
    let tyStr := match t with
      | .nt n =>
        let art := if startsWithAEIO n then "an" else "a"
        s!"{art} |{n}|"
      | _ => renderTy cx t
    s!"{(renderExpr cx p).inline} must cover {tyStr}."
  | .rulesApplied _ raw => s!"The Early Error rules for {raw} are applied."
  | .ifInline c inner => s!"If {(renderCond cx c).inline}, {lowerFirst (renderEarlySent cx inner)}"
  | .info st | .notApplied _ st | .forEachIn _ _ _ _ st | .stmt st =>
    renderLeafStmtLine cx st

def renderEarlyBody (cx : Ctx) (r : EarlyRow) (layout : String) (indent : Nat) : String :=
  let text := " ".intercalate (r.sentences.map (renderEarlySent cx ·))
  match layout with
  | "block" => "\n" ++ repeatSpaces (indent + 2) ++ text ++ "\n" ++ repeatSpaces indent
  | _ => text

def renderStmtsCanonical (ind : Nat) (stmts : Array Stmt) : String :=
  let pad := repeatSpaces ind
  let ls := stmts.toList.map fun s => pad ++ printStmt ind s
  "\n".intercalate ls

def renderEarlyCanonical (r : EarlyRow) : String := Id.run do
  let full := printEarlyRow r
  let openPat := "  sentences {\n"
  let closePat := "\n  }"
  let fb := full.toUTF8
  let some pos := findBytesIn fb 0 fb.size openPat.toUTF8
    | return ""
  let start := pos + openPat.utf8ByteSize
  let some endPos := findBytesIn fb start fb.size closePat.toUTF8
    | return ""
  return sliceStr fb start endPos

def checkCanRenderStmts (s : String) (expectedStmts : Array Stmt) (ind : Nat) : Except String Unit := do
  let bodyText :=
    if ind == 2 then s
    else
      let lines := rustLines s
      let shifted := lines.toList.map fun l =>
        let lb := l.toUTF8
        let allSpaces :=
          lb.size ≥ ind &&
          Id.run do
            for k in [0:ind] do
              if lb[k]! != ' '.toNat.toUInt8 then
                return false
            return true
        let trimmed := if allSpaces then sliceStr lb ind lb.size else trimStartStr l
        "  " ++ trimmed
      "\n".intercalate shifted
  let wrapped := "def @check \"check\" (kind ao params []) vars [] {\n" ++ bodyText ++ "\n}\n\n"
  let sf ← parseStr "patch.spectec" wrapped
  let some (.def_ defn) := sf.items.head?
    | throw "failed to parse patch statements"
  if !listEqBy beqStmt defn.body expectedStmts.toList then
    throw "parsed patch @@spectec AST does not equal live SpecTec AST slice"
  return ()

end Tools.SpecTecHtml
