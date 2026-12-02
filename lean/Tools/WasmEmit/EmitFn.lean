/-
  Tools.WasmEmit.EmitFn:
  Compiles reachable `Lean.IR.Decl`s (`FnBody` + `IR.Expr`), dynamic 0-arg memoized constants,
  closure trampolines, `lean_init`, and `lean_run_main` into a complete `WasmModule`.
-/
import Lean
import Tools.WasmEmit.Binary
import Tools.WasmEmit.StaticHeap
import Tools.WasmEmit.Runtime
import Tools.WasmEmit.Externs

open Lean Lean.IR

namespace Tools.WasmEmit

/-- How a Lean symbol `fn` is invoked by direct `.fap` callers. -/
inductive SymTarget where
  | staticConst (cv : ConstVal)
  | initGlobal  (gVal : UInt32) (vt? : Option ValType)
  | directFn    (fidx : UInt32) (ft : FuncType) (paramTys : Array IRType)
  | externDecl  (cname : String) (ft : FuncType) (paramTys : Array IRType)
  deriving Inhabited

/-- Open control-flow frame on the Wasm block stack (innermost last). -/
inductive LabelFrame where
  | anon
  | jp (jIdx : Nat) (paramLocals : Array (UInt32 × IRType))
  deriving Inhabited

/-- Per-function compilation context. -/
structure FnCtx where
  env        : Environment
  rt         : CoreRuntime
  sh         : StaticHeap
  syms       : Std.HashMap Name SymTarget
  elemIdxMap : Std.HashMap Name UInt32
  fnRetTy    : IRType
  fnResults  : Array ValType
  varLocals  : Std.HashMap Nat UInt32
  jpParams   : Std.HashMap Nat (Array Param)
  tmpI32     : UInt32
  tmpI64     : UInt32

/-- Compute direct Wasm `FuncType` for `xs -> rty` (stripping zero-width `.erased` / `.void` parameters). -/
def declWasmType (xs : Array Param) (rty : IRType) : FuncType :=
  let ps := xs.foldl (init := #[]) fun acc p =>
    match toValType? p.ty with
    | some vt => acc.push vt
    | none    => acc
  let rs := match toValType? rty with
    | some vt => #[vt]
    | none    => #[]
  { params := ps, results := rs }

/-- Scan `FnBody` to collect all bound `vdecl` and `jdecl` local variables and `jdecl` parameter lists. -/
private partial def collectLocals (b : FnBody)
    (vmap : Std.HashMap Nat UInt32) (locals : Array ValType) (nextIdx : UInt32)
    (jps : Std.HashMap Nat (Array Param)) :
    Std.HashMap Nat UInt32 × Array ValType × UInt32 × Std.HashMap Nat (Array Param) :=
  let bindVar (x : VarId) (ty : IRType)
      (st : Std.HashMap Nat UInt32 × Array ValType × UInt32) :=
    let (vm, ls, ni) := st
    if vm.contains x.idx then (vm, ls, ni)
    else
      match toValType? ty with
      | some vt => (vm.insert x.idx ni, ls.push vt, ni + 1)
      | none    => (vm, ls, ni)
  match b with
  | .vdecl x ty _ rest =>
    let (vm, ls, ni) := bindVar x ty (vmap, locals, nextIdx)
    collectLocals rest vm ls ni jps
  | .jdecl j params jb rest =>
    let (vm, ls, ni) := params.foldl (fun st p => bindVar p.x p.ty st) (vmap, locals, nextIdx)
    let jps := jps.insert j.idx params
    let (vm, ls, ni, jps) := collectLocals jb vm ls ni jps
    collectLocals rest vm ls ni jps
  | .set _ _ _ rest | .setTag _ _ rest | .uset _ _ _ rest | .sset _ _ _ _ _ rest
  | .inc _ _ _ _ rest | .dec _ _ _ _ rest | .del _ rest =>
    collectLocals rest vmap locals nextIdx jps
  | .case _ _ _ alts =>
    alts.foldl (init := (vmap, locals, nextIdx, jps)) fun (vm, ls, ni, jp) alt =>
      match alt with
      | .ctor _ body | .default body => collectLocals body vm ls ni jp
  | .ret _ | .jmp _ _ | .unreachable =>
    (vmap, locals, nextIdx, jps)

/-- Push an `Arg` of expected `IRType` `ty` onto `b` (no-op if `isZeroWidth ty`). -/
private def pushTypedArg (ctx : FnCtx) (b : Buf) (a : Arg) (ty : IRType) : Buf :=
  match toValType? ty with
  | none => b
  | some vt =>
    match a with
    | .var x =>
      match ctx.varLocals[x.idx]? with
      | some lidx => b.localGet lidx
      | none =>
        -- Variable was declared with `.erased`/`.void` type, coerced to boxed `box(0)` (`1 : i64`)
        match vt with
        | .i64 => b.i64Const (boxScalar 0)
        | .i32 => b.i32Const 0
        | .f64 => b.f64Const 0.0
        | .f32 => b
    | .erased =>
      match vt with
      | .i64 => b.i64Const (boxScalar 0)
      | .i32 => b.i32Const 0
      | .f64 => b.f64Const 0.0
      | .f32 => b

/-- Push an `Arg` as a boxed `i64` Lean handle (used for `ctor`, `set`, `pap`, and `ap` arguments). -/
private def pushBoxedArg (ctx : FnCtx) (b : Buf) (a : Arg) : Buf :=
  pushTypedArg ctx b a .tobject

/-- Find branch depth (0 = innermost frame) for join point `jIdx`. -/
private def findJpDepth (frames : Array LabelFrame) (jIdx : Nat) : Option (Nat × Array (UInt32 × IRType)) := Id.run do
  let n := frames.size
  for rev in [:n] do
    let idx := n - 1 - rev
    if let .jp id plocs := frames[idx]! then
      if id == jIdx then
        return some (rev, plocs)
  return none

/-! ### Expression & Statement Compiler -/

private def emitConstVal (b : Buf) : ConstVal → Buf
  | .i32 v => b.i32Const v
  | .i64 v => b.i64Const v
  | .f64 v => b.f64Const v

/-- Emit a `.fap callee args` call (either normal call or `isTail == true` `return_call` when result types match).
    Returns `(updatedModule, updatedExternReg, updatedBuf, didTailReturn)`. -/
private def emitFap (ctx : FnCtx) (m : WasmModule) (reg : ExternRegistry) (b : Buf)
    (callee : Name) (args : Array Arg) (vty : IRType) (isTail : Bool) :
    Except String (WasmModule × ExternRegistry × Buf × Bool) := do
  -- 1. Check `StaticHeap.constCache` first for pre-baked 0-arg constants!
  if args.isEmpty then
    if let some (some cv) := ctx.sh.constCache[callee]? then
      let b := if (toValType? vty).isSome then emitConstVal b cv else b
      return (m, reg, b, false)

  let some target := ctx.syms[callee]?
    | throw s!"wasm-emit: unknown callee `{callee}`"

  match target with
  | .staticConst cv =>
    let b := if (toValType? vty).isSome then emitConstVal b cv else b
    return (m, reg, b, false)

  | .initGlobal gVal vt? =>
    let b := match vt?, toValType? vty with
      | some _, some _ => b.globalGet gVal
      | none, some .i64 => b.i64Const (boxScalar 0)
      | _, _ => b
    return (m, reg, b, false)

  | .directFn fidx ft paramTys =>
    let mut b := b
    for i in [:args.size] do
      let pty := if h_p : i < paramTys.size then paramTys[i] else .tobject
      b := pushTypedArg ctx b args[i]! pty
    if isTail && ft.results == ctx.fnResults then
      return (m, reg, b.returnCall fidx, true)
    b := b.call fidx
    -- Reconcile zero-width result vs boxed `vty` (e.g., function returning `void` bound to `erased`/`tobj`)
    b := match ft.results.size, toValType? vty with
      | 0, some .i64 => b.i64Const (boxScalar 0)
      | 1, none      => b.drop
      | _, _         => b
    return (m, reg, b, false)

  | .externDecl cname ft paramTys =>
    let mut argBufs : Array Buf := #[]
    for i in [:args.size] do
      let pty := if h_p : i < paramTys.size then paramTys[i] else .tobject
      if !isZeroWidth pty then
        argBufs := argBufs.push (pushTypedArg ctx Buf.empty args[i]! pty)
    if let some inlined := tryEmitInlineExtern ctx.rt ctx.sh cname argBufs then
      let b1 := b.append inlined
      let b2 := if ft.results.size == 1 && (toValType? vty).isNone then b1.drop else b1
      return (m, reg, b2, false)
    let (m, _, reg, fidx) ← getOrEmitExternFn m ctx.rt ctx.sh reg cname
    let mut b := b
    for ab in argBufs do
      b := b.append ab
    if isTail && ft.results == ctx.fnResults then
      return (m, reg, b.returnCall fidx, true)
    b := b.call fidx
    b := match ft.results.size, toValType? vty with
      | 0, some .i64 => b.i64Const (boxScalar 0)
      | 1, none      => b.drop
      | _, _         => b
    return (m, reg, b, false)

/-- Emit closure application `.ap closVar args` (chaining `$rt_apply_16` if `args.size > 16`, tail-calling when `isTail`). -/
private def emitAp (ctx : FnCtx) (b : Buf) (closVar : VarId) (args : Array Arg) (isTail : Bool) : Buf × Bool := Id.run do
  let mut b := pushTypedArg ctx b (.var closVar) .object
  let total := args.size
  if total == 0 then
    return (b, false)
  let mut pos := 0
  while pos < total do
    let rem := total - pos
    let chunk := min 16 rem
    for k in [:chunk] do
      b := pushBoxedArg ctx b args[pos + k]!
    pos := pos + chunk
    let applyIdx := ctx.rt.applyFns[chunk - 1]!
    if pos == total && isTail && ctx.fnResults == #[.i64] then
      return (b.returnCall applyIdx, true)
    else
      b := b.call applyIdx
  return (b, false)

/-- Compile a single `IR.Expr` whose result (if `toValType? vty` is `some`) is left on top of `b`. -/
private def emitExpr (ctx : FnCtx) (m : WasmModule) (reg : ExternRegistry) (b : Buf)
    (vty : IRType) (e : IR.Expr) : Except String (WasmModule × ExternRegistry × Buf) := do
  match e with
  | .lit (.str s) =>
    let some addr := ctx.sh.strPool[s]?
      | throw s!"wasm-emit: uninterned string literal `{s}`"
    return (m, reg, b.i64Const addr.toUInt64)

  | .lit (.num n) =>
    let b ← match vty with
      | .uint8  => pure (b.i32Const (UInt32.ofNat (n % 256)))
      | .uint16 => pure (b.i32Const (UInt32.ofNat (n % 65536)))
      | .uint32 => pure (b.i32Const (UInt32.ofNat n))
      | .uint64 | .usize => pure (b.i64Const (UInt64.ofNat n))
      | _ =>
        if n < (1 <<< 63) then
          pure (b.i64Const (boxScalar n))
        else
          let some addr := ctx.sh.mpzPool[n]?
            | throw s!"wasm-emit: uninterned big nat literal `{n}`"
          pure (b.i64Const addr.toUInt64)
    return (m, reg, b)

  | .ctor cinfo args =>
    if cinfo.size == 0 && cinfo.usize == 0 && cinfo.ssize == 0 then
      return (m, reg, b.i64Const (boxScalar cinfo.cidx))
    let payloadBytes := align8 (8 * (cinfo.size + cinfo.usize) + cinfo.ssize)
    let mut b := b
      |>.i32ConstNat cinfo.cidx
      |>.i32ConstNat cinfo.size
      |>.i32ConstNat payloadBytes
      |>.call ctx.rt.allocCtor
      |>.localSet ctx.tmpI32
    -- Zero scalar/usize region when `usize + ssize > 0` so padding/unwritten bytes start deterministic (`0`)
    let objBytes := 8 * cinfo.size
    if payloadBytes > objBytes then
      b := b.localGet ctx.tmpI32 |>.i32ConstNat (8 + objBytes) |>.i32Add
            |>.i32Const 0 |>.i32ConstNat (payloadBytes - objBytes) |>.memoryFill
    for i in [:args.size] do
      b := b.localGet ctx.tmpI32
      b := pushBoxedArg ctx b args[i]!
      b := b.i64Store (UInt32.ofNat (8 + 8 * i))
    b := b.localGet ctx.tmpI32 |>.i64ExtendI32U
    return (m, reg, b)

  | .proj i x | .uproj i x =>
    let b := pushTypedArg ctx b (.var x) .object
      |>.i32WrapI64
      |>.i64Load (UInt32.ofNat (8 + 8 * i))
    return (m, reg, b)

  | .sproj n off x =>
    let byteOff := UInt32.ofNat (8 + 8 * n + off)
    let b := pushTypedArg ctx b (.var x) .object |>.i32WrapI64
    let b ← match vty with
      | .uint8  => pure (b.i32Load8U byteOff)
      | .uint16 => pure (b.i32Load16U byteOff 0)
      | .uint32 => pure (b.i32Load byteOff 0)
      | .uint64 | .usize => pure (b.i64Load byteOff 0)
      | .float  => pure (b.f64Load byteOff 0)
      | _ => throw s!"wasm-emit: unsupported sproj type `{vty}`"
    return (m, reg, b)

  | .box bty x =>
    let b ← match bty with
      | .uint8  =>
        pure (pushTypedArg ctx b (.var x) .uint8 |>.i32Const 0xFF |>.i32And
              |>.i64ExtendI32U |>.i64Const 1 |>.i64Shl |>.i64Const 1 |>.i64Or)
      | .uint16 =>
        pure (pushTypedArg ctx b (.var x) .uint16 |>.i32Const 0xFFFF |>.i32And
              |>.i64ExtendI32U |>.i64Const 1 |>.i64Shl |>.i64Const 1 |>.i64Or)
      | .uint32 =>
        pure (pushTypedArg ctx b (.var x) .uint32
              |>.i64ExtendI32U |>.i64Const 1 |>.i64Shl |>.i64Const 1 |>.i64Or)
      | .uint64 | .usize =>
        pure (pushTypedArg ctx b (.var x) .uint64 |>.call ctx.rt.boxU64)
      | .float =>
        pure (pushTypedArg ctx b (.var x) .float |>.call ctx.rt.boxF64)
      | _ => throw s!"wasm-emit: unsupported box type `{bty}`"
    return (m, reg, b)

  | .unbox x =>
    let b := pushTypedArg ctx b (.var x) .tobject
    let b ← match vty with
      | .uint8  => pure (b.i64Const 1 |>.i64ShrU |>.i32WrapI64 |>.i32Const 0xFF |>.i32And)
      | .uint16 => pure (b.i64Const 1 |>.i64ShrU |>.i32WrapI64 |>.i32Const 0xFFFF |>.i32And)
      | .uint32 => pure (b.i64Const 1 |>.i64ShrU |>.i32WrapI64)
      | .uint64 | .usize => pure (b.i32WrapI64 |>.i64Load 8)
      | .float  => pure (b.i32WrapI64 |>.f64Load 8)
      | _ => throw s!"wasm-emit: unsupported unbox target type `{vty}`"
    return (m, reg, b)

  | .isShared x =>
    let b := pushTypedArg ctx b (.var x) .tobject
      |>.localTee ctx.tmpI64
      |>.i64Const 1 |>.i64And |>.i64Eqz
      |>.if_ (.val .i32)
        |>.localGet ctx.tmpI64 |>.i32WrapI64 |>.i32Load 0 |>.i32Const 1 |>.i32Ne
      |>.else_
        |>.i32Const 1
      |>.end_
    return (m, reg, b)

  | .pap fn args =>
    let some elemIdx := ctx.elemIdxMap[fn]?
      | throw s!"wasm-emit: missing table elemIdx for pap target `{fn}`"
    let some d := findEnvDecl ctx.env fn
      | throw s!"wasm-emit: missing decl for pap target `{fn}`"
    let arity := declArity d
    let nfixed := args.size
    let szBytes := 16 + 8 * nfixed
    let mut b := b
      |>.i32ConstNat szBytes |>.call ctx.rt.alloc |>.localTee ctx.tmpI32
      |>.i32Const 1 |>.i32Store 0
      |>.localGet ctx.tmpI32 |>.i32ConstNat szBytes |>.i32Store16 4
      |>.localGet ctx.tmpI32 |>.i32Const 0 |>.i32Store8 6
      |>.localGet ctx.tmpI32 |>.i32Const tagClosure.toUInt32 |>.i32Store8 7
      |>.localGet ctx.tmpI32 |>.i32Const elemIdx |>.i32Store 8
      |>.localGet ctx.tmpI32 |>.i32ConstNat arity |>.i32Store16 12
      |>.localGet ctx.tmpI32 |>.i32ConstNat nfixed |>.i32Store16 14
    for i in [:nfixed] do
      b := b.localGet ctx.tmpI32
      b := pushBoxedArg ctx b args[i]!
      b := b.i64Store (UInt32.ofNat (16 + 8 * i))
    b := b.localGet ctx.tmpI32 |>.i64ExtendI32U
    return (m, reg, b)

  | .fap callee args =>
    let (m, reg, b, _) ← emitFap ctx m reg b callee args vty false
    return (m, reg, b)

  | .ap closVar args =>
    let (b, _) := emitAp ctx b closVar args false
    let b := if (toValType? vty).isNone then b.drop else b
    return (m, reg, b)

  | .reset _ _ | .reuse _ _ _ _ =>
    throw "wasm-emit: unexpected unexpanded reset/reuse in .olean IR"

/-- Compile a `FnBody` (all paths end in `return_`, `returnCall`, `br`, or `unreachable_`). -/
partial def emitFnBody (ctx : FnCtx) (frames : Array LabelFrame)
    (m : WasmModule) (reg : ExternRegistry) (b : Buf) (body : FnBody) :
    Except String (WasmModule × ExternRegistry × Buf) := do
  match body with
  -- Tail-call fast path: `let x := fap callee args; ret x`
  | .vdecl x vty (.fap callee args) (.ret (.var y)) =>
    if x.idx == y.idx then
      let (m, reg, b, didTail) ← emitFap ctx m reg b callee args vty true
      if didTail then
        return (m, reg, b)
      -- Non-tail (inlined op / const / global / mismatched result): store in `x` if needed and emit `.ret (.var y)`
      let b := match ctx.varLocals[x.idx]? with
        | some lidx => b.localSet lidx
        | none      => b
      emitFnBody ctx frames m reg b (.ret (.var y))
    else
      let (m, reg, b) ← emitExpr ctx m reg b vty (.fap callee args)
      let b := match ctx.varLocals[x.idx]? with
        | some lidx => b.localSet lidx
        | none      => b
      emitFnBody ctx frames m reg b (.ret (.var y))

  -- Tail-call fast path: `let x := ap clos args; ret x`
  | .vdecl x vty (.ap clos args) (.ret (.var y)) =>
    if x.idx == y.idx then
      let (b, didTail) := emitAp ctx b clos args true
      if didTail then
        return (m, reg, b)
      let b := match ctx.varLocals[x.idx]? with
        | some lidx => b.localSet lidx
        | none      => if (toValType? vty).isNone then b.drop else b
      emitFnBody ctx frames m reg b (.ret (.var y))
    else
      let (m, reg, b) ← emitExpr ctx m reg b vty (.ap clos args)
      let b := match ctx.varLocals[x.idx]? with
        | some lidx => b.localSet lidx
        | none      => b
      emitFnBody ctx frames m reg b (.ret (.var y))

  | .vdecl x vty expr rest =>
    let (m, reg, b) ← emitExpr ctx m reg b vty expr
    let b := match ctx.varLocals[x.idx]? with
      | some lidx => b.localSet lidx
      | none      => b
    emitFnBody ctx frames m reg b rest

  | .jdecl j params jbody rest =>
    let mut plocs : Array (UInt32 × IRType) := #[]
    for p in params do
      if let some lidx := ctx.varLocals[p.x.idx]? then
        plocs := plocs.push (lidx, p.ty)
    let b := b.block_ .empty
    let (m, reg, b) ← emitFnBody ctx (frames.push (.jp j.idx plocs)) m reg b rest
    let b := b.end_
    emitFnBody ctx frames m reg b jbody

  | .jmp j args =>
    let some (depth, _plocs) := findJpDepth frames j.idx
      | throw s!"wasm-emit: jump to unknown or out-of-scope join point `jp_{j.idx}`"
    let some params := ctx.jpParams[j.idx]?
      | throw s!"wasm-emit: missing params for `jp_{j.idx}`"
    -- Evaluate all non-zero-width args onto stack first, then pop in reverse order into `params` locals!
    let mut b := b
    let mut targetLocs : Array UInt32 := #[]
    for i in [:params.size] do
      let p := params[i]!
      if let some lidx := ctx.varLocals[p.x.idx]? then
        let a := if h_a : i < args.size then args[i] else .erased
        b := pushTypedArg ctx b a p.ty
        targetLocs := targetLocs.push lidx
    for rev in [:targetLocs.size] do
      let lidx := targetLocs[targetLocs.size - 1 - rev]!
      b := b.localSet lidx
    return (m, reg, b.br depth)

  | .set x i y rest =>
    let mut b := pushTypedArg ctx b (.var x) .object |>.i32WrapI64
    b := pushBoxedArg ctx b y
    b := b.i64Store (UInt32.ofNat (8 + 8 * i))
    emitFnBody ctx frames m reg b rest

  | .uset x i y rest =>
    let mut b := pushTypedArg ctx b (.var x) .object |>.i32WrapI64
    b := pushTypedArg ctx b (.var y) .usize
    b := b.i64Store (UInt32.ofNat (8 + 8 * i))
    emitFnBody ctx frames m reg b rest

  | .sset x n off y ty rest =>
    let byteOff := UInt32.ofNat (8 + 8 * n + off)
    let mut b := pushTypedArg ctx b (.var x) .object |>.i32WrapI64
    b := pushTypedArg ctx b (.var y) ty
    b ← match ty with
      | .uint8  => pure (b.i32Store8 byteOff)
      | .uint16 => pure (b.i32Store16 byteOff 0)
      | .uint32 => pure (b.i32Store byteOff 0)
      | .uint64 | .usize => pure (b.i64Store byteOff 0)
      | .float  => pure (b.f64Store byteOff 0)
      | _ => throw s!"wasm-emit: unsupported sset type `{ty}`"
    emitFnBody ctx frames m reg b rest

  | .setTag x cidx rest =>
    let b := pushTypedArg ctx b (.var x) .object |>.i32WrapI64
      |>.i32ConstNat cidx |>.i32Store8 7
    emitFnBody ctx frames m reg b rest

  | .inc x n _ persistent rest =>
    let mut b := b
    if !persistent && n > 0 then
      if let some lidx := ctx.varLocals[x.idx]? then
        if n == 1 then
          b := b.localGet lidx |>.call ctx.rt.inc
        else
          b := b.localGet lidx |>.i32ConstNat n |>.call ctx.rt.incN
    emitFnBody ctx frames m reg b rest

  | .dec x n _ persistent rest =>
    let mut b := b
    if !persistent && n > 0 then
      if let some lidx := ctx.varLocals[x.idx]? then
        if n == 1 then
          b := b.localGet lidx |>.call ctx.rt.dec
        else
          b := b.localGet lidx |>.i32ConstNat n |>.call ctx.rt.decN
    emitFnBody ctx frames m reg b rest

  | .del x rest =>
    let mut b := b
    if let some lidx := ctx.varLocals[x.idx]? then
      b := b.localGet lidx |>.call ctx.rt.del
    emitFnBody ctx frames m reg b rest

  | .case _ x xTy alts =>
    if alts.isEmpty then
      return (m, reg, b.unreachable_)
    if alts.size == 1 then
      match alts[0]! with
      | .ctor _ body | .default body =>
        return (← emitFnBody ctx frames m reg b body)

    -- Compute `disc : i32` into `ctx.tmpI32`
    let mut b := b
    match xTy with
    | .uint8 | .uint16 | .uint32 =>
      b := pushTypedArg ctx b (.var x) xTy |>.localSet ctx.tmpI32
    | _ =>
      b := pushTypedArg ctx b (.var x) .tobject
        |>.localTee ctx.tmpI64
        |>.i64Const 1 |>.i64And |>.i64Eqz
        |>.if_ (.val .i32)
          |>.localGet ctx.tmpI64 |>.i32WrapI64 |>.i32Load8U 7
        |>.else_
          |>.localGet ctx.tmpI64 |>.i64Const 1 |>.i64ShrU |>.i32WrapI64
        |>.end_
        |>.localSet ctx.tmpI32

    let numAlts := alts.size
    -- Open `numAlts` nested `block`s (`alt_{numAlts-1}` outermost, `alt_0` innermost)
    for _ in [:numAlts] do
      b := b.block_ .empty

    -- Determine default target index and max `cidx`
    let mut defaultAltIdx : Nat := numAlts - 1
    let mut maxCidx : Nat := 0
    for idx in [:numAlts] do
      match alts[idx]! with
      | .default _ => defaultAltIdx := idx
      | .ctor ci _ => if ci.cidx > maxCidx then maxCidx := ci.cidx

    if maxCidx <= 256 then
      let mut table := Array.replicate (maxCidx + 1) defaultAltIdx
      for idx in [:numAlts] do
        if let .ctor ci _ := alts[idx]! then
          table := table.set! ci.cidx idx
      b := b.localGet ctx.tmpI32 |>.brTable table defaultAltIdx
    else
      -- Sparse scalar `u16`/`u32` switch: emit linear comparisons jumping to `idx`
      for idx in [:numAlts] do
        if let .ctor ci _ := alts[idx]! then
          b := b.localGet ctx.tmpI32 |>.i32ConstNat ci.cidx |>.i32Eq |>.brIf idx
      b := b.br defaultAltIdx

    -- Emit each alternative `idx` right after closing its `block` (`numAlts - 1 - idx` outer `case` blocks remain open!)
    let mut m := m
    let mut reg := reg
    for idx in [:numAlts] do
      b := b.end_
      let remBlocks := numAlts - 1 - idx
      let mut altFrames := frames
      for _ in [:remBlocks] do
        altFrames := altFrames.push .anon
      let altBody := match alts[idx]! with | .ctor _ bd | .default bd => bd
      let (m', reg', b') ← emitFnBody ctx altFrames m reg b altBody
      m := m'; reg := reg'; b := b'
    return (m, reg, b)

  | .ret a =>
    let mut b := pushTypedArg ctx b a ctx.fnRetTy
    return (m, reg, b.return_)

  | .unreachable =>
    return (m, reg, b.unreachable_)

/-! ### Full Program Compiler (`compileProgram`) -/

/-- Compile an entire `ProgramIR` into a finished `WasmModule` `.wasm` binary! -/
def compileProgram (env : Environment) (prog : StaticHeap.ProgramIR)
    (minPages : UInt32 := 1024) (maxPages : UInt32 := 65536) : Except String ByteArray := do
  let sh := prog.staticHeap
  let initialBump : UInt32 := heapBaseAddr + UInt32.ofNat (align8 sh.data.size)
  let neededPages : UInt32 := (initialBump + 65535) / 65536 + 16
  let actualMinPages : UInt32 := if neededPages > minPages then neededPages else minPages
  let actualMaxPages : UInt32 := if actualMinPages > maxPages then actualMinPages else maxPages

  let mut m : WasmModule := { minPages := actualMinPages, maxPages := actualMaxPages }
  let (m', imps) := registerHostImports m; m := m'
  let (m', rt)   := emitCoreRuntime m imps initialBump; m := m'
  let mut reg : ExternRegistry := {}

  -- Pre-emit `lean_mk_empty_array_with_capacity` and `lean_array_push` and export them for JS `fs_read_dir`!
  let (m1, _, reg1, arrEmptyFn) ← getOrEmitExternFn m rt sh reg "lean_mk_empty_array_with_capacity"
  let (m2, _, reg2, arrPushFn)  ← getOrEmitExternFn m1 rt sh reg1 "lean_array_push"
  m := m2
    |>.addExport "rt_array_empty" (.func arrEmptyFn)
    |>.addExport "rt_array_push"  (.func arrPushFn)
  reg := reg2

  -- 1. Register symbol targets (`syms`) for all reachable `externs` and `fdecls`!
  let mut syms : Std.HashMap Name SymTarget := {}

  for d in prog.externs do
    if let .extern fn xs rty _ := d then
      let some cname := getExternNameFor env `c fn
        | throw s!"wasm-emit: extern `{fn}` has no standard C name"
      let ft := declWasmType xs rty
      syms := syms.insert fn (.externDecl cname ft (xs.map (·.ty)))

  -- Reserve globals & functions for `@[init]` constants, dynamic 0-arg constants, and normal functions!
  let mut dynZeroArgInits : Array (Decl × UInt32 × UInt32 × Option UInt32) := #[]
  -- `(decl, initBodyFidx, getterFidx, optValGlobal)`
  let mut normalFdecls : Array (Decl × UInt32) := #[]
  let mut initGlobalMap : Std.HashMap Name (UInt32 × Option ValType) := {}

  for d in prog.fdecls do
    if let .fdecl fn xs rty _ _ := d then
      if prog.initConstSet.contains fn then
        match toValType? rty with
        | some vt =>
          let initG : GlobalInit := match vt with
            | .i32 => .i32 0 true
            | .i64 => .i64 0 true
            | .f64 => .i64 0 true  -- note: check if any `@[init]` has raw `f64` type!
            | .f32 => .i32 0 true
          let (m', gIdx) := m.addGlobal initG; m := m'
          syms := syms.insert fn (.initGlobal gIdx (some vt))
          initGlobalMap := initGlobalMap.insert fn (gIdx, some vt)
        | none =>
          syms := syms.insert fn (.initGlobal 0 none)
          initGlobalMap := initGlobalMap.insert fn (0, none)
      else if xs.isEmpty then
        let ft := declWasmType #[] rty
        let (m1, initBodyFidx) := reserveFunc m ft
        let (m2, getterFidx)   := reserveFunc m1 ft
        m := m2
        -- Emit memoizing getter right now!
        match rty with
        | .object | .tobject | .tagged =>
          let (m', gVal) := m.addGlobal (.i64 0 true); m := m'
          let getterBody := Buf.empty
            |>.globalGet gVal |>.i64Eqz
            |>.if_
              |>.call initBodyFidx |>.localTee 0
              |>.call rt.markPersistent
              |>.localGet 0 |>.globalSet gVal
            |>.end_
            |>.globalGet gVal
          m := setFuncBody m getterFidx #[.i64] getterBody
          dynZeroArgInits := dynZeroArgInits.push (d, initBodyFidx, getterFidx, some gVal)
        | _ =>
          let (m1, gDone) := m.addGlobal (.i32 0 true); m := m1
          match toValType? rty with
          | none =>
            let getterBody := Buf.empty
              |>.globalGet gDone |>.i32Eqz
              |>.if_
                |>.call initBodyFidx
                |>.i32Const 1 |>.globalSet gDone
              |>.end_
            m := setFuncBody m getterFidx #[] getterBody
            dynZeroArgInits := dynZeroArgInits.push (d, initBodyFidx, getterFidx, none)
          | some .i32 =>
            let (m2, gVal) := m.addGlobal (.i32 0 true); m := m2
            let getterBody := Buf.empty
              |>.globalGet gDone |>.i32Eqz
              |>.if_
                |>.call initBodyFidx |>.globalSet gVal
                |>.i32Const 1 |>.globalSet gDone
              |>.end_
              |>.globalGet gVal
            m := setFuncBody m getterFidx #[] getterBody
            dynZeroArgInits := dynZeroArgInits.push (d, initBodyFidx, getterFidx, some gVal)
          | some .i64 =>
            let (m2, gVal) := m.addGlobal (.i64 0 true); m := m2
            let getterBody := Buf.empty
              |>.globalGet gDone |>.i32Eqz
              |>.if_
                |>.call initBodyFidx |>.globalSet gVal
                |>.i32Const 1 |>.globalSet gDone
              |>.end_
              |>.globalGet gVal
            m := setFuncBody m getterFidx #[] getterBody
            dynZeroArgInits := dynZeroArgInits.push (d, initBodyFidx, getterFidx, some gVal)
          | some .f64 =>
            -- Store raw `f64` bits in an `i64` global via `i64.reinterpret_f64` / `f64.reinterpret_i64`!
            let (m2, gVal) := m.addGlobal (.i64 0 true); m := m2
            let getterBody := Buf.empty
              |>.globalGet gDone |>.i32Eqz
              |>.if_
                |>.call initBodyFidx |>.i64ReinterpretF64 |>.globalSet gVal
                |>.i32Const 1 |>.globalSet gDone
              |>.end_
              |>.globalGet gVal |>.f64ReinterpretI64
            m := setFuncBody m getterFidx #[] getterBody
            dynZeroArgInits := dynZeroArgInits.push (d, initBodyFidx, getterFidx, some gVal)
          | some .f32 =>
            throw "wasm-emit: unsupported f32 0-arg constant"
        syms := syms.insert fn (.directFn getterFidx ft #[])
      else
        let ft := declWasmType xs rty
        let (m', fidx) := reserveFunc m ft; m := m'
        normalFdecls := normalFdecls.push (d, fidx)
        syms := syms.insert fn (.directFn fidx ft (xs.map (·.ty)))

  -- 2. Build closure `tableElems` (slot 0 = `rt.trapFn`) and patch static closures in `sh.data`!
  let mut tableElems : Array UInt32 := #[rt.trapFn]
  let mut elemIdxMap : Std.HashMap Name UInt32 := {}

  for fn in prog.papTargets do
    let some d := findEnvDecl env fn
      | throw s!"wasm-emit: missing pap target decl `{fn}`"
    let xs := d.params
    let _rty := d.resultType
    let arity := xs.size
    if arity == 0 || arity > 16 then
      throw s!"wasm-emit: closure `{fn}` has unsupported arity {arity}"
    let some (.directFn directFidx directFt _) := syms[fn]?
      | throw s!"wasm-emit: pap target `{fn}` is not a compiled directFn"
    let closFt : FuncType := { params := Array.replicate arity .i64, results := #[.i64] }
    let tableFnIdx ←
      if directFt == closFt then
        pure directFidx
      else
        -- Emit tiny closure trampoline `(x_0 .. x_{arity-1} : i64) -> i64` dropping `.erased`/`.void` params!
        let mut tb := Buf.empty
        for i in [:arity] do
          if !isZeroWidth xs[i]!.ty then
            tb := tb.localGet (UInt32.ofNat i)
        if directFt.results == #[.i64] then
          tb := tb.returnCall directFidx
        else
          tb := tb.call directFidx |>.i64Const (boxScalar 0)
        let (m', trampIdx) := addFunc m closFt #[] tb
        m := m'
        pure trampIdx
    let elemIdx := UInt32.ofNat tableElems.size
    tableElems := tableElems.push tableFnIdx
    elemIdxMap := elemIdxMap.insert fn elemIdx

  m := { m with tableElems := tableElems }

  -- Patch `elemIdx` into all pre-baked static closures in `sh.data`!
  let mut heapData := sh.data
  for patch in sh.closurePatches do
    let some elemIdx := elemIdxMap[patch.targetFn]?
      | throw s!"wasm-emit: missing elemIdx for static closure `{patch.targetFn}`"
    heapData := StaticHeap.setU32LEAt heapData patch.heapRelOffset elemIdx
  if !heapData.isEmpty then
    m := { m with dataSegs := #[{ offset := heapBaseAddr, bytes := heapData }] }

  -- 3. Compile all dynamic 0-arg init bodies and all normal `fdecl` bodies!
  let compileOne (m : WasmModule) (reg : ExternRegistry) (xs : Array Param) (rty : IRType)
      (body : FnBody) (targetFidx : UInt32) : Except String (WasmModule × ExternRegistry) := do
    let ft := declWasmType xs rty
    let mut vmap : Std.HashMap Nat UInt32 := {}
    let mut nextIdx : UInt32 := 0
    for p in xs do
      if (toValType? p.ty).isSome then
        vmap := vmap.insert p.x.idx nextIdx
        nextIdx := nextIdx + 1
    let (vmap', extraLocals, nextIdx', jpParams) := collectLocals body vmap #[] nextIdx {}
    let tmpI32 := nextIdx'
    let tmpI64 := nextIdx' + 1
    let extraLocals := extraLocals |>.push .i32 |>.push .i64
    let ctx : FnCtx := {
      env        := env
      rt         := rt
      sh         := sh
      syms       := syms
      elemIdxMap := elemIdxMap
      fnRetTy    := rty
      fnResults  := ft.results
      varLocals  := vmap'
      jpParams   := jpParams
      tmpI32     := tmpI32
      tmpI64     := tmpI64
    }
    let (m, reg, b) ← emitFnBody ctx #[] m reg Buf.empty body
    -- Every `FnBody` terminates in `return_`, `returnCall`, or `unreachable_`; append trailing `unreachable_`
    -- when `ft.results` is non-empty just in case an outer `block` ended before implicit function `end`.
    let b := if ft.results.isEmpty then b else b.unreachable_
    return (setFuncBody m targetFidx extraLocals b, reg)

  for (d, initBodyFidx, _, _) in dynZeroArgInits do
    if let .fdecl _ _ rty body _ := d then
      let (m', reg') ← compileOne m reg #[] rty body initBodyFidx
      m := m'; reg := reg'

  for (d, fidx) in normalFdecls do
    if let .fdecl _ xs rty body _ := d then
      let (m', reg') ← compileOne m reg xs rty body fidx
      m := m'; reg := reg'

  -- 4. Emit exported `lean_init() -> i32` (initializes static `mpz`s + runs module `@[init]` hooks in order)
  let (m1, gInited) := m.addGlobal (.i32 0 true); m := m1
  let mut initBuf := Buf.empty
    |>.globalGet gInited |>.i32Const 0 |>.i32Ne
    |>.if_ |>.i32Const 0 |>.return_ |>.end_
    |>.i32Const 1 |>.globalSet gInited

  for mpz in sh.mpzInits do
    initBuf := initBuf
      |>.i32Const mpz.objAddr
      |>.i32Const mpz.strAddr |>.i32Const mpz.strLen |>.call imps.mpzOfStr
      |>.i32Store 8

  -- Initialize persistent `stdin`, `stdout`, `stderr` `IO.FS.Stream`s BEFORE running user `@[init]` hooks!
  if let some (.directFn ofHandleFidx ofHandleFt _) := syms[`IO.FS.Stream.ofHandle]? then
    if ofHandleFt.params == #[.i64] && ofHandleFt.results == #[.i64] then
      for (hAddr, gStream) in #[(sh.stdinAddr, rt.gStdinStream), (sh.stdoutAddr, rt.gStdoutStream), (sh.stderrAddr, rt.gStderrStream)] do
        initBuf := initBuf
          |>.i64Const hAddr.toUInt64 |>.call ofHandleFidx |>.localTee 1
          |>.call rt.markPersistent
          |>.localGet 1 |>.globalSet gStream

  -- Locals for `lean_init`: `0: res (i64)`, `1: val (i64)`
  for entry in prog.modInits do
    let some (.directFn initFidx initFt initParamTys) := syms[entry.initFn]?
      | throw s!"wasm-emit: missing initFn `{entry.initFn}`"
    let (gIdx, gVt?) := initGlobalMap.getD entry.constName (0, none)
    if initParamTys.size == 1 && initParamTys[0]! == .void && initFt.results == #[.i64] then
      -- Standard `IO α` initializer returning `EST.Out α` (`ctor_0 [val]` or `ctor_1 [err]`)
      initBuf := initBuf
        |>.call initFidx |>.localTee 0
        |>.i32WrapI64 |>.i32Load8U 7 |>.i32Const 0 |>.i32Ne
        |>.if_
          |>.localGet 0 |>.call rt.dec
          |>.i32Const 1 |>.return_
        |>.end_
        |>.localGet 0 |>.i32WrapI64 |>.i64Load 8 |>.localTee 1
        |>.call rt.inc
        |>.localGet 0 |>.call rt.dec
      match entry.rty, gVt? with
      | .object, some .i64 | .tobject, some .i64 | .tagged, some .i64 =>
        initBuf := initBuf
          |>.localGet 1 |>.call rt.markPersistent
          |>.localGet 1 |>.globalSet gIdx
      | .uint8, some .i32 | .uint16, some .i32 | .uint32, some .i32 =>
        initBuf := initBuf
          |>.localGet 1 |>.i64Const 1 |>.i64ShrU |>.i32WrapI64 |>.globalSet gIdx
          |>.localGet 1 |>.call rt.dec
      | .uint64, some .i64 | .usize, some .i64 =>
        initBuf := initBuf
          |>.localGet 1 |>.i32WrapI64 |>.i64Load 8 |>.globalSet gIdx
          |>.localGet 1 |>.call rt.dec
      | _, none =>
        initBuf := initBuf |>.localGet 1 |>.call rt.dec
      | _, _ =>
        throw s!"wasm-emit: unsupported @[init] type `{entry.rty}` on `{entry.constName}`"
    else if initFt.params.isEmpty then
      -- Pure 0-arg initializer
      if let some .i64 := gVt? then
        initBuf := initBuf |>.call initFidx |>.localTee 1 |>.call rt.markPersistent |>.localGet 1 |>.globalSet gIdx
      else if let some .i32 := gVt? then
        initBuf := initBuf |>.call initFidx |>.globalSet gIdx
      else
        initBuf := initBuf |>.call initFidx
    else
      throw s!"wasm-emit: unexpected signature for initFn `{entry.initFn}`"

  initBuf := initBuf |>.i32Const 0
  let (m2, leanInitFn) := addFunc m { params := #[], results := #[.i32] } #[.i64, .i64] initBuf
  m := m2.addExport "lean_init" (.func leanInitFn)

  -- 5. Emit exported `lean_run_main(argvList : i64) -> i32`
  let some mainDecl := findEnvDecl env prog.mainFn
    | throw s!"wasm-emit: missing main decl `{prog.mainFn}`"
  let some (.directFn mainFidx mainFt _) := syms[prog.mainFn]?
    | throw s!"wasm-emit: main `{prog.mainFn}` is not a directFn"

  -- Locals for `lean_run_main`: `0: argvList (param i64)`, `1: res (i64)`, `2: val (i64)`, `3: code (i32)`
  let mut mainBuf := Buf.empty
    |>.call leanInitFn |>.i32Const 0 |>.i32Ne
    |>.if_
      |>.localGet 0 |>.call rt.dec
      |>.i32Const 1 |>.return_
    |>.end_

  let mparams := mainDecl.params
  if mainFt.params == #[.i64] && mainFt.results == #[.i64] then
    -- `main (args : List String) : IO UInt32 / IO Unit`
    mainBuf := mainBuf |>.localGet 0 |>.call mainFidx |>.localSet 1
    if mparams[0]!.borrow then
      mainBuf := mainBuf |>.localGet 0 |>.call rt.dec
  else if mainFt.params.isEmpty && mainFt.results == #[.i64] then
    -- `main : IO UInt32 / IO Unit`
    mainBuf := mainBuf |>.localGet 0 |>.call rt.dec |>.call mainFidx |>.localSet 1
  else
    throw s!"wasm-emit: unsupported `main` Wasm signature `{repr mainFt}`"

  -- Inspect `EST.Out` (`ctor_0 [val]` = ok, `ctor_1 [err]` = uncaught IO.Error)
  mainBuf := mainBuf
    |>.localGet 1 |>.i32WrapI64 |>.i32Load8U 7 |>.i32Eqz
    |>.if_ (.val .i32)
      -- `val` is either `Unit.unit = box(0) = 1` (`1 >>> 1 == 0`) or boxed `UInt32` (`(code <<< 1) | 1` -> `code`)!
      |>.localGet 1 |>.i32WrapI64 |>.i64Load 8
      |>.i64Const 1 |>.i64ShrU |>.i32WrapI64 |>.localSet 3
      |>.localGet 1 |>.call rt.dec
      |>.localGet 3
    |>.else_
      -- Uncaught `IO.Error`: format with `IO.Error.toString` if available and write to stderr (`fd = 2`)!
      |>.localGet 1 |>.i32WrapI64 |>.i64Load 8 |>.localSet 2
  if let some (.directFn errStrFn errFt _) := syms[`IO.Error.toString]? then
    if let some errDecl := findEnvDecl env `IO.Error.toString then
      if errFt.params == #[.i64] && errFt.results == #[.i64] then
        if !(errDecl.params.getD 0 { x := ⟨0⟩, borrow := false, ty := .object }).borrow then
          mainBuf := mainBuf |>.localGet 2 |>.call rt.inc
        mainBuf := mainBuf
          |>.localGet 2 |>.call errStrFn |>.localSet 2
          |>.i32Const 2
          |>.localGet 2 |>.i32WrapI64 |>.i32Const 24 |>.i32Add
          |>.localGet 2 |>.i32WrapI64 |>.i32Load 8
          |>.call imps.fsWrite |>.call rt.dec
          |>.localGet 2 |>.call rt.dec
  mainBuf := mainBuf
      |>.localGet 1 |>.call rt.dec
      |>.i32Const 1
    |>.end_

  let (m3, runMainFn) := addFunc m { params := #[.i64], results := #[.i32] } #[.i64, .i64, .i32] mainBuf
  m := m3.addExport "lean_run_main" (.func runMainFn)

  return m.encode

end Tools.WasmEmit
