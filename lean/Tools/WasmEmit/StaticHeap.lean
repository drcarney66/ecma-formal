/-
  Tools.WasmEmit.StaticHeap:
  1. Reachability collector over `.olean` `Lean.IR.Decl`s and module `@[init]` / `@[builtin_init]` hooks.
  2. Compile-time static heap packer (`wasm32` active data segment starting at address `16`, 8-byte aligned):
     - Pre-allocates persistent `stdin`/`stdout`/`stderr` handles, all `String` literals, and `>= 2^63` `Nat` literals.
     - Evaluates pure 0-arg `fdecl`s (`_closed_N`, AST/spec tables, etc.) directly into static memory (`m_rc = 0`).
-/
import Lean
import Tools.WasmEmit.Binary

open Lean Lean.IR

namespace Tools.WasmEmit

/-! ### Runtime Object Layout Constants (`wasm32` 8-byte aligned pointers, `i64` handles) -/

def tagMaxCtor   : UInt8 := 244
def tagClosure   : UInt8 := 245
def tagArray     : UInt8 := 246
def tagByteArray : UInt8 := 248
def tagString    : UInt8 := 249
def tagMpz       : UInt8 := 250
def tagThunk     : UInt8 := 251
def tagRef       : UInt8 := 253
def tagHandle    : UInt8 := 254

/-- Bytes `0..15` are reserved zero; `16..207` hold the 48 `i32` freelist heads; static heap starts at `256`. -/
def heapBaseAddr : UInt32 := 256

@[inline] def align8 (n : Nat) : Nat :=
  (n + 7) / 8 * 8

@[inline] def boxScalar (n : Nat) : UInt64 :=
  ((UInt64.ofNat n) <<< 1) ||| 1

@[inline] def boxSmallInt (i : Int) : UInt64 :=
  let u32 : UInt32 := UInt32.ofBitVec (BitVec.ofInt 32 i)
  (u32.toUInt64 <<< 1) ||| 1

/-- Exact `IRType` -> `Option ValType` mapping (`usize` = `i64` to match 64-bit `.olean` platform invariants). -/
def toValType? : IRType → Option ValType
  | .uint8 | .uint16 | .uint32 => some .i32
  | .uint64 | .usize | .object | .tobject | .tagged => some .i64
  | .float => some .f64
  | .erased | .void => none
  | .float32 => some .f32
  | .struct .. | .union .. => some .i64

def isZeroWidth (t : IRType) : Bool :=
  t == .erased || t == .void

/-- Total closure arity of a declaration (`d.params.size`, including `.erased` / `.void` slots which
    Lean passes as `box(0)` in `pap` and `ap`). -/
def declArity (d : Decl) : Nat :=
  d.params.size

/-! ### Patch & Init Descriptors -/

/-- A static closure in the data segment whose `elemIdx` (`u32` at `heapRelOffset` inside `StaticHeap.data`)
    must be patched once closure trampoline table indices are assigned. -/
structure ClosurePatch where
  heapRelOffset : Nat
  targetFn      : Name
  deriving Repr

/-- A static `mpz` object (`>= 2^63` literal) whose JS `BigInt` handle (`i32` at `objAddr + 8`)
    must be populated in `lean_init` via `env.mpz_of_str(strAddr, strLen)`. -/
structure StaticMpzInit where
  objAddr : UInt32
  strAddr : UInt32
  strLen  : UInt32
  deriving Repr

/-- An `@[init]` / `@[builtin_init]` constant `constName` initialized by running `initFn` in `lean_init`. -/
structure ModuleInitEntry where
  constName : Name
  initFn    : Name
  rty       : IRType
  deriving Repr

/-- Compile-time constant value produced by `StaticHeap` for a pure 0-arg `fdecl`. -/
inductive ConstVal where
  | i32 (v : UInt32)
  | i64 (v : UInt64)
  | f64 (v : Float)
  deriving Inhabited, Repr

/-! ### Static Heap State -/

structure StaticHeap where
  /-- Raw bytes of the active data segment starting at `heapBaseAddr` (`16`). -/
  data          : ByteArray := ByteArray.emptyWithCapacity (4 * 1024 * 1024)
  strPool       : Std.HashMap String UInt32 := {}
  mpzPool       : Std.HashMap Nat UInt32 := {}
  mpzInits      : Array StaticMpzInit := #[]
  closurePatches: Array ClosurePatch := #[]
  papTargets    : Std.HashSet Name := {}
  papTargetList : Array Name := #[]
  /-- Evaluated 0-arg `fdecl`s (`some val` = baked statically; `none` = dynamic). -/
  constCache    : Std.HashMap Name (Option ConstVal) := {}
  inProgress    : Std.HashSet Name := {}
  stdinAddr     : UInt32 := 0
  stdoutAddr    : UInt32 := 0
  stderrAddr    : UInt32 := 0
  deriving Inhabited

namespace StaticHeap

@[inline] def currentAddr (h : StaticHeap) : UInt32 :=
  heapBaseAddr + UInt32.ofNat h.data.size

def padTo8 (h : StaticHeap) : StaticHeap := Id.run do
  let mut d := h.data
  while d.size % 8 != 0 do
    d := d.push 0
  return { h with data := d }

@[inline] def pushU16LE (d : ByteArray) (v : UInt16) : ByteArray :=
  d.push (v &&& 0xFF).toUInt8
   |>.push ((v >>> 8) &&& 0xFF).toUInt8

@[inline] def pushU32LE (d : ByteArray) (v : UInt32) : ByteArray :=
  d.push (v &&& 0xFF).toUInt8
   |>.push ((v >>> 8) &&& 0xFF).toUInt8
   |>.push ((v >>> 16) &&& 0xFF).toUInt8
   |>.push ((v >>> 24) &&& 0xFF).toUInt8

@[inline] def pushU64LE (d : ByteArray) (v : UInt64) : ByteArray :=
  d.push (v &&& 0xFF).toUInt8
   |>.push ((v >>> 8) &&& 0xFF).toUInt8
   |>.push ((v >>> 16) &&& 0xFF).toUInt8
   |>.push ((v >>> 24) &&& 0xFF).toUInt8
   |>.push ((v >>> 32) &&& 0xFF).toUInt8
   |>.push ((v >>> 40) &&& 0xFF).toUInt8
   |>.push ((v >>> 48) &&& 0xFF).toUInt8
   |>.push ((v >>> 56) &&& 0xFF).toUInt8

def setU8At (d : ByteArray) (off : Nat) (v : UInt8) : ByteArray :=
  d.set! off v

def setU16LEAt (d : ByteArray) (off : Nat) (v : UInt16) : ByteArray :=
  d.set! off (v &&& 0xFF).toUInt8
   |>.set! (off + 1) ((v >>> 8) &&& 0xFF).toUInt8

def setU32LEAt (d : ByteArray) (off : Nat) (v : UInt32) : ByteArray :=
  d.set! off (v &&& 0xFF).toUInt8
   |>.set! (off + 1) ((v >>> 8) &&& 0xFF).toUInt8
   |>.set! (off + 2) ((v >>> 16) &&& 0xFF).toUInt8
   |>.set! (off + 3) ((v >>> 24) &&& 0xFF).toUInt8

def setU64LEAt (d : ByteArray) (off : Nat) (v : UInt64) : ByteArray :=
  d.set! off (v &&& 0xFF).toUInt8
   |>.set! (off + 1) ((v >>> 8) &&& 0xFF).toUInt8
   |>.set! (off + 2) ((v >>> 16) &&& 0xFF).toUInt8
   |>.set! (off + 3) ((v >>> 24) &&& 0xFF).toUInt8
   |>.set! (off + 4) ((v >>> 32) &&& 0xFF).toUInt8
   |>.set! (off + 5) ((v >>> 40) &&& 0xFF).toUInt8
   |>.set! (off + 6) ((v >>> 48) &&& 0xFF).toUInt8
   |>.set! (off + 7) ((v >>> 56) &&& 0xFF).toUInt8

def getU8At (d : ByteArray) (off : Nat) : UInt8 :=
  d.get! off

def getU16LEAt (d : ByteArray) (off : Nat) : UInt16 :=
  (d.get! off).toUInt16 ||| ((d.get! (off + 1)).toUInt16 <<< 8)

def getU32LEAt (d : ByteArray) (off : Nat) : UInt32 :=
  (d.get! off).toUInt32
  ||| ((d.get! (off + 1)).toUInt32 <<< 8)
  ||| ((d.get! (off + 2)).toUInt32 <<< 16)
  ||| ((d.get! (off + 3)).toUInt32 <<< 24)

def getU64LEAt (d : ByteArray) (off : Nat) : UInt64 :=
  (d.get! off).toUInt64
  ||| ((d.get! (off + 1)).toUInt64 <<< 8)
  ||| ((d.get! (off + 2)).toUInt64 <<< 16)
  ||| ((d.get! (off + 3)).toUInt64 <<< 24)
  ||| ((d.get! (off + 4)).toUInt64 <<< 32)
  ||| ((d.get! (off + 5)).toUInt64 <<< 40)
  ||| ((d.get! (off + 6)).toUInt64 <<< 48)
  ||| ((d.get! (off + 7)).toUInt64 <<< 56)

/-- Emit an 8-byte persistent header (`m_rc = 0`). -/
@[inline] private def pushHeader (d : ByteArray) (csSz : Nat) (other : UInt8) (tag : UInt8) : ByteArray :=
  let sz16 : UInt16 := UInt16.ofNat (min 65535 csSz)
  let d := pushU32LE d 0
  let d := pushU16LE d sz16
  (d.push other).push tag

def recordPapTarget (h : StaticHeap) (fn : Name) : StaticHeap :=
  if h.papTargets.contains fn then h
  else { h with papTargets := h.papTargets.insert fn, papTargetList := h.papTargetList.push fn }

def allocStaticHandle (h : StaticHeap) (fd : UInt32) : StaticHeap × UInt32 :=
  let h := h.padTo8
  let addr := h.currentAddr
  let d := pushHeader h.data 16 0 tagHandle
  let d := pushU32LE d fd
  let d := pushU32LE d 0
  ({ h with data := d }, addr)

def internString (h : StaticHeap) (s : String) : StaticHeap × UInt64 := Id.run do
  if let some addr := h.strPool[s]? then
    return (h, addr.toUInt64)
  let h := h.padTo8
  let addr := h.currentAddr
  let utf8 := s.toUTF8
  let byteLen := utf8.size
  let cap := byteLen + 1
  let charLen := s.length
  let mut d := pushHeader h.data 0 0 tagString
  d := pushU32LE d (UInt32.ofNat byteLen)
  d := pushU32LE d (UInt32.ofNat cap)
  d := pushU32LE d (UInt32.ofNat charLen)
  d := pushU32LE d 0
  d := d ++ utf8
  d := d.push 0
  while d.size % 8 != 0 do
    d := d.push 0
  return ({ h with data := d, strPool := h.strPool.insert s addr }, addr.toUInt64)

def init : StaticHeap :=
  let h : StaticHeap := {}
  let (h, sin)  := h.allocStaticHandle 0
  let (h, sout) := h.allocStaticHandle 1
  let (h, serr) := h.allocStaticHandle 2
  let (h, _)    := h.internString ""
  let (h, _)    := h.internString "/ecma"
  let (h, _)    := h.internString "no snapshots in this build"
  { h with stdinAddr := sin, stdoutAddr := sout, stderrAddr := serr }

def internNat (h : StaticHeap) (n : Nat) : StaticHeap × UInt64 := Id.run do
  if n < (1 <<< 63) then
    return (h, boxScalar n)
  if let some addr := h.mpzPool[n]? then
    return (h, addr.toUInt64)
  let ascii := (toString n).toUTF8
  let h := h.padTo8
  let strAddr := h.currentAddr
  let mut d := h.data ++ ascii
  while d.size % 8 != 0 do
    d := d.push 0
  let objAddr := heapBaseAddr + UInt32.ofNat d.size
  d := pushHeader d 16 0 tagMpz
  d := pushU32LE d 0
  d := pushU32LE d 0
  let initEntry : StaticMpzInit := {
    objAddr := objAddr
    strAddr := strAddr
    strLen  := UInt32.ofNat ascii.size
  }
  return ({ h with
    data     := d
    mpzPool  := h.mpzPool.insert n objAddr
    mpzInits := h.mpzInits.push initEntry
  }, objAddr.toUInt64)

def allocBoxed64 (h : StaticHeap) (bits : UInt64) : StaticHeap × UInt64 :=
  let h := h.padTo8
  let addr := h.currentAddr
  let d := pushHeader h.data 16 0 0
  let d := pushU64LE d bits
  ({ h with data := d }, addr.toUInt64)

def allocStaticArray (h : StaticHeap) (elems : Array UInt64) : StaticHeap × UInt64 := Id.run do
  let h := h.padTo8
  let addr := h.currentAddr
  let n := elems.size
  let totalBytes := 16 + 8 * n
  let mut d := pushHeader h.data totalBytes 0 tagArray
  d := pushU32LE d (UInt32.ofNat n)
  d := pushU32LE d (UInt32.ofNat n)
  for e in elems do
    d := pushU64LE d e
  return ({ h with data := d }, addr.toUInt64)

def allocStaticCtor (h : StaticHeap) (cinfo : CtorInfo) (objFields : Array UInt64) : StaticHeap × UInt64 := Id.run do
  if cinfo.size == 0 && cinfo.usize == 0 && cinfo.ssize == 0 then
    return (h, boxScalar cinfo.cidx)
  let h := h.padTo8
  let addr := h.currentAddr
  let payloadBytes := align8 (8 * (cinfo.size + cinfo.usize) + cinfo.ssize)
  let totalBytes := 8 + payloadBytes
  let mut d := pushHeader h.data totalBytes (UInt8.ofNat cinfo.size) (UInt8.ofNat cinfo.cidx)
  for i in [:cinfo.size] do
    let v := if h_i : i < objFields.size then objFields[i] else boxScalar 0
    d := pushU64LE d v
  let written := 8 * cinfo.size
  for _ in [written:payloadBytes] do
    d := d.push 0
  return ({ h with data := d }, addr.toUInt64)

def allocStaticClosure (h : StaticHeap) (fn : Name) (arity : Nat) (fixedArgs : Array UInt64) : StaticHeap × UInt64 := Id.run do
  let h := (h.padTo8).recordPapTarget fn
  let addr := h.currentAddr
  let n := fixedArgs.size
  let totalBytes := 16 + 8 * n
  let mut d := pushHeader h.data totalBytes 0 tagClosure
  let patchRelOff := d.size
  d := pushU32LE d 0
  d := pushU16LE d (UInt16.ofNat arity)
  d := pushU16LE d (UInt16.ofNat n)
  for a in fixedArgs do
    d := pushU64LE d a
  return ({ h with
    data           := d
    closurePatches := h.closurePatches.push { heapRelOffset := patchRelOff, targetFn := fn }
  }, addr.toUInt64)

/-! ### Monotonic Compile-Time Evaluator (`OptionT (StateM StaticHeap)`) -/

private inductive EvalVal where
  | i32 (v : UInt32)
  | i64 (v : UInt64)
  | f64 (v : Float)
  | erased
  | arrBuilder (elems : Array UInt64)
  deriving Inhabited

private abbrev EvalM := OptionT (StateM StaticHeap)

@[inline] private def liftHeap (f : StaticHeap → StaticHeap × α) : EvalM α :=
  OptionT.lift (modifyGet fun h => let (h', a) := f h; (a, h'))

private def materializeM : EvalVal → EvalM UInt64
  | .i64 v => pure v
  | .erased => pure (boxScalar 0)
  | .arrBuilder elems => liftHeap (fun h => h.allocStaticArray elems)
  | _ => failure

private def evalArgM (locals : Std.HashMap Nat EvalVal) : Arg → EvalM EvalVal
  | .erased => pure .erased
  | .var x => OptionT.mk (pure locals[x.idx]?)

private def evalArgI64M (locals : Std.HashMap Nat EvalVal) (a : Arg) : EvalM UInt64 := do
  materializeM (← evalArgM locals a)

mutual

partial def tryEvalZeroArgM (env : Environment) (fn : Name) : EvalM ConstVal := do
  let h ← get
  if let some cached := h.constCache[fn]? then
    match cached with
    | some cv => return cv
    | none    => failure
  if h.inProgress.contains fn then
    failure
  match findEnvDecl env fn with
  | some (.fdecl _ xs rty body _) =>
    if !xs.isEmpty then
      modify fun s => { s with constCache := s.constCache.insert fn none }
      failure
    modify fun s => { s with inProgress := s.inProgress.insert fn }
    let res? ← OptionT.lift ((evalBodyM env {} rty body).run)
    modify fun s => { s with
      inProgress := s.inProgress.erase fn
      constCache := s.constCache.insert fn res?
    }
    match res? with
    | some cv => return cv
    | none    => failure
  | _ =>
    modify fun s => { s with constCache := s.constCache.insert fn none }
    failure

private partial def evalBodyM (env : Environment) (locals : Std.HashMap Nat EvalVal)
    (rty : IRType) (b : FnBody) : EvalM ConstVal := do
  match b with
  | .vdecl x vty expr rest =>
    let val ← evalExprM env locals vty expr
    evalBodyM env (locals.insert x.idx val) rty rest
  | .uset x i y rest =>
    let ptr ← materializeM (← OptionT.mk (pure locals[x.idx]?))
    if (ptr &&& 1) != 0 then failure
    let val ← match ← OptionT.mk (pure locals[y.idx]?) with | .i64 u => pure u | _ => failure
    let relOff := ptr.toNat - heapBaseAddr.toNat + 8 + 8 * i
    modify fun h => { h with data := setU64LEAt h.data relOff val }
    evalBodyM env locals rty rest
  | .set x i y rest =>
    let ptr ← materializeM (← OptionT.mk (pure locals[x.idx]?))
    if (ptr &&& 1) != 0 then failure
    let val ← evalArgI64M locals y
    let relOff := ptr.toNat - heapBaseAddr.toNat + 8 + 8 * i
    modify fun h => { h with data := setU64LEAt h.data relOff val }
    evalBodyM env locals rty rest
  | .sset x n off y ty rest =>
    let ptr ← materializeM (← OptionT.mk (pure locals[x.idx]?))
    if (ptr &&& 1) != 0 then failure
    let relOff := ptr.toNat - heapBaseAddr.toNat + 8 + 8 * n + off
    let yv ← OptionT.mk (pure locals[y.idx]?)
    let h ← get
    let d ← match ty, yv with
      | .uint8,  .i32 v => pure (setU8At h.data relOff v.toUInt8)
      | .uint16, .i32 v => pure (setU16LEAt h.data relOff v.toUInt16)
      | .uint32, .i32 v => pure (setU32LEAt h.data relOff v)
      | .uint64, .i64 v => pure (setU64LEAt h.data relOff v)
      | .usize,  .i64 v => pure (setU64LEAt h.data relOff v)
      | .float,  .f64 v => pure (setU64LEAt h.data relOff v.toBits)
      | _, _ => failure
    set { h with data := d }
    evalBodyM env locals rty rest
  | .inc _ _ _ _ rest =>
    evalBodyM env locals rty rest
  | .dec _ _ _ _ rest =>
    evalBodyM env locals rty rest
  | .ret a =>
    let v ← evalArgM locals a
    match toValType? rty, v with
    | some .i32, .i32 u => pure (.i32 u)
    | some .f64, .f64 f => pure (.f64 f)
    | some .i64, _ => pure (.i64 (← materializeM v))
    | none, _ => pure (.i64 (boxScalar 0))
    | _, _ => failure
  | _ => failure

private partial def evalExprM (env : Environment) (locals : Std.HashMap Nat EvalVal)
    (vty : IRType) (e : IR.Expr) : EvalM EvalVal := do
  match e with
  | .lit (.str s) =>
    .i64 <$> liftHeap (fun h => h.internString s)
  | .lit (.num n) =>
    match vty with
    | .uint8  => pure (.i32 (UInt32.ofNat (n % 256)))
    | .uint16 => pure (.i32 (UInt32.ofNat (n % 65536)))
    | .uint32 => pure (.i32 (UInt32.ofNat n))
    | .uint64 | .usize => pure (.i64 (UInt64.ofNat n))
    | _ => .i64 <$> liftHeap (fun h => h.internNat n)
  | .ctor cinfo args =>
    let mut vals : Array UInt64 := Array.mkEmpty args.size
    for a in args do
      vals := vals.push (← evalArgI64M locals a)
    .i64 <$> liftHeap (fun h => h.allocStaticCtor cinfo vals)
  | .box bty x =>
    let xv ← OptionT.mk (pure locals[x.idx]?)
    match bty, xv with
    | .uint8,  .i32 v => pure (.i64 (((v &&& 0xFF).toUInt64 <<< 1) ||| 1))
    | .uint16, .i32 v => pure (.i64 (((v &&& 0xFFFF).toUInt64 <<< 1) ||| 1))
    | .uint32, .i32 v => pure (.i64 ((v.toUInt64 <<< 1) ||| 1))
    | .uint64, .i64 v => .i64 <$> liftHeap (fun h => h.allocBoxed64 v)
    | .usize,  .i64 v => .i64 <$> liftHeap (fun h => h.allocBoxed64 v)
    | .float,  .f64 v => .i64 <$> liftHeap (fun h => h.allocBoxed64 v.toBits)
    | _, _ => failure
  | .unbox x =>
    let u ← materializeM (← OptionT.mk (pure locals[x.idx]?))
    let h ← get
    match vty with
    | .uint8  => if (u &&& 1) != 0 then pure (.i32 ((u >>> 1).toUInt32 &&& 0xFF)) else failure
    | .uint16 => if (u &&& 1) != 0 then pure (.i32 ((u >>> 1).toUInt32 &&& 0xFFFF)) else failure
    | .uint32 => if (u &&& 1) != 0 then pure (.i32 (u >>> 1).toUInt32) else failure
    | .uint64 | .usize =>
      if (u &&& 1) == 0 then
        pure (.i64 (getU64LEAt h.data (u.toNat - heapBaseAddr.toNat + 8)))
      else failure
    | .float =>
      if (u &&& 1) == 0 then
        pure (.f64 (Float.ofBits (getU64LEAt h.data (u.toNat - heapBaseAddr.toNat + 8))))
      else failure
    | _ => failure
  | .proj i x | .uproj i x =>
    let ptr ← materializeM (← OptionT.mk (pure locals[x.idx]?))
    if (ptr &&& 1) != 0 then failure
    let h ← get
    pure (.i64 (getU64LEAt h.data (ptr.toNat - heapBaseAddr.toNat + 8 + 8 * i)))
  | .sproj n off x =>
    let ptr ← materializeM (← OptionT.mk (pure locals[x.idx]?))
    if (ptr &&& 1) != 0 then failure
    let h ← get
    let relOff := ptr.toNat - heapBaseAddr.toNat + 8 + 8 * n + off
    match vty with
    | .uint8  => pure (.i32 (getU8At h.data relOff).toUInt32)
    | .uint16 => pure (.i32 (getU16LEAt h.data relOff).toUInt32)
    | .uint32 => pure (.i32 (getU32LEAt h.data relOff))
    | .uint64 | .usize => pure (.i64 (getU64LEAt h.data relOff))
    | .float  => pure (.f64 (Float.ofBits (getU64LEAt h.data relOff)))
    | _ => failure
  | .pap fn args =>
    let d ← OptionT.mk (pure (findEnvDecl env fn))
    let mut fixed : Array UInt64 := #[]
    for a in args do
      fixed := fixed.push (← evalArgI64M locals a)
    let arity := declArity d
    .i64 <$> liftHeap (fun h => h.allocStaticClosure fn arity fixed)
  | .fap fn args =>
    if args.isEmpty then
      match findEnvDecl env fn with
      | some (.fdecl _ xs _ _ _) =>
        if xs.isEmpty then
          match ← tryEvalZeroArgM env fn with
          | .i32 v => pure (.i32 v)
          | .i64 v => pure (.i64 v)
          | .f64 v => pure (.f64 v)
        else failure
      | _ => failure
    else
      evalPureExternCallM env locals fn args
  | _ => failure

private partial def evalPureExternCallM (env : Environment) (locals : Std.HashMap Nat EvalVal)
    (fn : Name) (args : Array Arg) : EvalM EvalVal := do
  let cname ← OptionT.mk (pure (getExternNameFor env `c fn))
  let d ← OptionT.mk (pure (findEnvDecl env fn))
  let params := d.params
  let mut realArgs : Array EvalVal := #[]
  for i in [:args.size] do
    if h_p : i < params.size then
      if !isZeroWidth params[i].ty then
        realArgs := realArgs.push (← evalArgM locals args[i]!)
  match cname, realArgs with
  | "lean_mk_empty_array_with_capacity", #[_] =>
    pure (.arrBuilder #[])
  | "lean_array_push", #[.arrBuilder es, elem] =>
    let u ← materializeM elem
    pure (.arrBuilder (es.push u))
  | "lean_nat_to_int", #[.i64 u] =>
    if (u &&& 1) != 0 && (u >>> 1) <= 2147483647 then pure (.i64 u) else failure
  | "lean_int_neg_succ_of_nat", #[.i64 u] =>
    if (u &&& 1) != 0 && (u >>> 1).toNat < 2147483648 then
      let negVal : Int := -((Int.ofNat (u >>> 1).toNat) + 1)
      pure (.i64 (boxSmallInt negVal))
    else failure
  | "lean_uint8_of_nat",  #[.i64 u] => if (u &&& 1) != 0 then pure (.i32 (((u >>> 1) &&& 0xFF).toUInt32)) else failure
  | "lean_uint16_of_nat", #[.i64 u] => if (u &&& 1) != 0 then pure (.i32 (((u >>> 1) &&& 0xFFFF).toUInt32)) else failure
  | "lean_uint32_of_nat", #[.i64 u] => if (u &&& 1) != 0 then pure (.i32 (u >>> 1).toUInt32) else failure
  | "lean_uint64_of_nat", #[.i64 u] => if (u &&& 1) != 0 then pure (.i64 (u >>> 1)) else failure
  | "lean_usize_of_nat",  #[.i64 u] => if (u &&& 1) != 0 then pure (.i64 (u >>> 1)) else failure
  | "lean_string_utf8_byte_size", #[.i64 ptr] =>
    if (ptr &&& 1) == 0 then
      let h ← get
      let byteLen := getU32LEAt h.data (ptr.toNat - heapBaseAddr.toNat + 8)
      pure (.i64 (boxScalar byteLen.toNat))
    else failure
  | "lean_system_platform_nbits", _ => pure (.i64 (boxScalar 64))
  | "lean_system_platform_windows", _ => pure (.i32 0)
  | _, _ => failure

end

def tryEvalZeroArg (env : Environment) (h : StaticHeap) (fn : Name) : StaticHeap × Option ConstVal :=
  let (res?, h') := ((tryEvalZeroArgM env fn).run).run h
  (h', res?)

/-! ### Reachability & Pre-Baking Driver -/

structure ProgramIR where
  fdecls        : Array Decl
  externs       : Array Decl
  modInits      : Array ModuleInitEntry
  initConstSet  : Std.HashSet Name
  papTargets    : Std.HashSet Name
  staticHeap    : StaticHeap
  mainFn        : Name

private partial def scanBodyDecls (b : FnBody) (callees : Array Name) (h : StaticHeap) :
    Array Name × StaticHeap :=
  match b with
  | .vdecl _ vty e rest =>
    let (callees, h) := match e with
      | .fap c _ => (callees.push c, h)
      | .pap c _ => (callees.push c, h.recordPapTarget c)
      | .lit (.str s) =>
        let (h, _) := h.internString s
        (callees, h)
      | .lit (.num n) =>
        if vty == .object || vty == .tobject || vty == .tagged then
          let (h, _) := h.internNat n
          (callees, h)
        else
          (callees, h)
      | _ => (callees, h)
    scanBodyDecls rest callees h
  | .jdecl _ _ jb rest =>
    let (callees, h) := scanBodyDecls jb callees h
    scanBodyDecls rest callees h
  | .set _ _ _ rest | .setTag _ _ rest | .uset _ _ _ rest | .sset _ _ _ _ _ rest
  | .inc _ _ _ _ rest | .dec _ _ _ _ rest | .del _ rest =>
    scanBodyDecls rest callees h
  | .case _ _ _ alts =>
    alts.foldl (init := (callees, h)) fun (c, h) alt =>
      match alt with
      | .ctor _ body | .default body => scanBodyDecls body c h
  | .ret _ | .jmp _ _ | .unreachable => (callees, h)

/-- Collect reachable declarations from `mainFn` + module initializers, pre-baking pure 0-arg constants! -/
def collectAndBake (env : Environment) (rootMod : Name) : Except String ProgramIR := Id.run do
  let mainCandidates := #[`main, rootMod ++ `main, `_lean_main]
  let mut mainFn? : Option Name := none
  for cand in mainCandidates do
    if mainFn?.isNone && (findEnvDecl env cand).isSome then
      mainFn? := some cand
  let some mainFn := mainFn?
    | return .error s!"wasm-emit: could not find `main` declaration in {rootMod}"

  let mut modInits : Array ModuleInitEntry := #[]
  let mut initConstSet : Std.HashSet Name := {}
  let mut queue : Array Name := #[mainFn]
  for helper in [`IO.Error.toString, `IO.FS.Stream.ofHandle] do
    if (findEnvDecl env helper).isSome then
      queue := queue.push helper

  for modIdx in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[modIdx]!
    if modName.getRoot == `Lean then continue
    for cname in env.header.moduleData[modIdx]!.constNames do
      let initFn? := match getBuiltinInitFnNameFor? env cname with
        | some fn => some fn
        | none    => getInitFnNameFor? env cname
      if let some initFn := initFn? then
        if let some d := findEnvDecl env cname then
          if (findEnvDecl env initFn).isSome then
            modInits := modInits.push { constName := cname, initFn := initFn, rty := d.resultType }
            initConstSet := initConstSet.insert cname
            queue := queue.push cname |>.push initFn

  let mut h := StaticHeap.init
  let mut seen : Std.HashSet Name := {}
  let mut fdecls : Array Decl := #[]
  let mut externs : Array Decl := #[]
  let mut syncedPapIdx : Nat := 0

  let mut qIdx := 0
  while h_q : qIdx < queue.size do
    let name := queue[qIdx]
    qIdx := qIdx + 1
    if seen.contains name then continue
    seen := seen.insert name

    match findEnvDecl env name with
    | none =>
      return .error s!"wasm-emit: missing IR declaration for `{name}`"
    | some (d@(.extern fn _ _ _)) =>
      -- If `Init`/`Std` provides a pure Lean `...Impl` `fdecl` for this `@[extern]`, compile that `fdecl` directly!
      if let some (.fdecl _ ixs irty ibody iinfo) := findEnvDecl env (fn.appendAfter "Impl") then
        fdecls := fdecls.push (.fdecl fn ixs irty ibody iinfo)
        let (callees, h') := scanBodyDecls ibody #[] h
        h := h'
        for c in callees do
          if !seen.contains c then queue := queue.push c
      else
        externs := externs.push d
    | some (d@(.fdecl fn xs _ body _)) =>
      if initConstSet.contains fn then
        fdecls := fdecls.push d
      else if xs.isEmpty then
        let (h', cv?) := h.tryEvalZeroArg env fn
        h := h'
        if cv?.isNone then
          fdecls := fdecls.push d
          let (callees, h'') := scanBodyDecls body #[] h
          h := h''
          for c in callees do
            if !seen.contains c then queue := queue.push c
      else
        fdecls := fdecls.push d
        let (callees, h') := scanBodyDecls body #[] h
        h := h'
        for c in callees do
          if !seen.contains c then queue := queue.push c

    while syncedPapIdx < h.papTargetList.size do
      let pt := h.papTargetList[syncedPapIdx]!
      syncedPapIdx := syncedPapIdx + 1
      if !seen.contains pt then
        queue := queue.push pt

  h := h.padTo8
  return .ok {
    fdecls       := fdecls
    externs      := externs
    modInits     := modInits
    initConstSet := initConstSet
    papTargets   := h.papTargets
    staticHeap   := h
    mainFn       := mainFn
  }

end StaticHeap
end Tools.WasmEmit
