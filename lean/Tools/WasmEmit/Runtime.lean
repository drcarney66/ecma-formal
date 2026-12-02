/-
  Tools.WasmEmit.Runtime:
  Core WebAssembly runtime emitted directly into the `.wasm` module:
  - Host `"env"` import table (`Math.*`, `BigInt` slow paths, OS/virtual FS I/O)
  - Size-class + power-of-2 freelist memory allocator (`$rt_alloc`, `$rt_dealloc_obj`)
  - Perceus reference counting with tail-looping destructor & persistence marker
  - Closure partial-application / saturation / over-application dispatchers (`$rt_apply_1..16`)
  - Exported constructors used by the thin JS host (`rt_mk_string`, `rt_io_ok`, `rt_alloc_mpz`, ...)
-/
import Tools.WasmEmit.Binary
import Tools.WasmEmit.StaticHeap

namespace Tools.WasmEmit

/-- Indices of `"env"` host imports in the Wasm function index space. -/
structure HostImports where
  -- Math transcendentals `(f64) -> f64`
  mathMap      : Std.HashMap String UInt32 := {}
  -- BigInt (`mpz`) slow-path & lifecycle imports
  mpzOfStr     : UInt32 := 0  -- (ptr: i32, len: i32) -> handle: i32
  mpzFree      : UInt32 := 0  -- (handle: i32) -> ()
  u64ToNatBig  : UInt32 := 0  -- (u: i64) -> tobj: i64
  i64ToIntBig  : UInt32 := 0  -- (s: i64) -> tobj: i64
  bignumToU64  : UInt32 := 0  -- (h: i64) -> u64: i64
  bignumToF64  : UInt32 := 0  -- (h: i64) -> f64
  bignumUnop   : UInt32 := 0  -- (op: i32, a: i64) -> tobj: i64
  bignumBinop  : UInt32 := 0  -- (op: i32, a: i64, b: i64) -> tobj: i64
  bignumCmp    : UInt32 := 0  -- (op: i32, a: i64, b: i64) -> u8: i32
  -- Host I/O & system imports
  fsOpen       : UInt32 := 0  -- (pathPtr: i32, pathLen: i32, mode: i32) -> EST.Out Handle (i64)
  fsClose      : UInt32 := 0  -- (fd: i32) -> ()
  fsRead       : UInt32 := 0  -- (fd: i32, maxBytes: i64) -> EST.Out ByteArray (i64)
  fsWrite      : UInt32 := 0  -- (fd: i32, ptr: i32, len: i32) -> EST.Out Unit (i64)
  fsGetLine    : UInt32 := 0  -- (fd: i32) -> EST.Out String (i64)
  fsFlush      : UInt32 := 0  -- (fd: i32) -> EST.Out Unit (i64)
  fsIsTty      : UInt32 := 0  -- (fd: i32) -> i32
  fsMetadata   : UInt32 := 0  -- (pathPtr: i32, pathLen: i32) -> EST.Out Metadata (i64)
  fsReadDir    : UInt32 := 0  -- (rootStr: i64, pathPtr: i32, pathLen: i32) -> EST.Out (Array DirEntry) (i64)
  fsDirOp      : UInt32 := 0  -- (op: i32, p1: i32, l1: i32, p2: i32, l2: i32) -> EST.Out Unit (i64)
  sysGetenv    : UInt32 := 0  -- (namePtr: i32, nameLen: i32) -> Option String (i64)
  sysRandBytes : UInt32 := 0  -- (n: i64) -> EST.Out ByteArray (i64)
  sysTime      : UInt32 := 0  -- (op: i32) -> tobj (i64)
  sysExit      : UInt32 := 0  -- (code: i32) -> ()
  sysDbgWrite  : UInt32 := 0  -- (ptr: i32, len: i32) -> ()
  deriving Inhabited

/-- Indices of core internal runtime Wasm functions & globals. -/
structure CoreRuntime where
  imports        : HostImports
  gBumpPtr       : UInt32
  gHeapLimit     : UInt32
  gStdinStream   : UInt32
  gStdoutStream  : UInt32
  gStderrStream  : UInt32
  trapFn         : UInt32
  alloc          : UInt32  -- (bytes: i32) -> ptr: i32
  freeRaw        : UInt32  -- (ptr: i32, bytes: i32) -> ()
  deallocObj     : UInt32  -- (ptr: i32) -> ()
  allocCtor      : UInt32  -- (tag: i32, numObjs: i32, payloadBytes: i32) -> ptr: i32
  boxU64         : UInt32  -- (v: i64) -> obj: i64
  boxF64         : UInt32  -- (v: f64) -> obj: i64
  inc            : UInt32  -- (x: i64) -> ()
  incN           : UInt32  -- (x: i64, n: i32) -> ()
  dec            : UInt32  -- (x: i64) -> ()
  decN           : UInt32  -- (x: i64, n: i32) -> ()
  del            : UInt32  -- (x: i64) -> ()
  freeUnique     : UInt32  -- (p: i32) -> ()
  markPersistent : UInt32  -- (x: i64) -> ()
  applyFns       : Array UInt32  -- index `k - 1` (`k = 1..16`) is `$rt_apply_k : (f: i64, a0..a_{k-1}: i64) -> i64`
  closureTypes   : Array UInt32  -- index `arity - 1` (`arity = 1..16`) is `typeIdx` of `(i64^arity) -> i64`
  -- Exported host helpers
  allocMpz       : UInt32  -- (handle: i32) -> i64
  mkString       : UInt32  -- (byteLen: i32, charLen: i32) -> i64 (bytes at ptr + 24)
  mkByteArray    : UInt32  -- (size: i32) -> i64 (bytes at ptr + 16)
  mkHandle       : UInt32  -- (fd: i32) -> i64
  ioOk           : UInt32  -- (val: i64) -> i64
  ioUserErr      : UInt32  -- (msg: i64) -> i64
  ioSysErr       : UInt32  -- (kind: i32, fname: i64, code: i32, details: i64) -> i64
  mkOptionSome   : UInt32  -- (val: i64) -> i64
  mkCons         : UInt32  -- (head: i64, tail: i64) -> i64
  mkMetadata     : UInt32  -- (accSec: i64, accNsec: i32, modSec: i64, modNsec: i32, byteSz: i64, ftype: i32, nlinks: i64) -> i64
  mkDirEntry     : UInt32  -- (root: i64, fname: i64) -> i64
  deriving Inhabited

/-- Helper to reserve a new internal function index in `WasmModule` before filling its body. -/
def reserveFunc (m : WasmModule) (ft : FuncType) : WasmModule × UInt32 :=
  let (m, tidx) := m.internType ft
  let fidx := UInt32.ofNat (m.imports.size + m.funcs.size)
  let placeholder : FuncDef := { typeIdx := tidx, locals := #[], body := ByteArray.empty }
  ({ m with funcs := m.funcs.push placeholder }, fidx)

def setFuncBody (m : WasmModule) (fidx : UInt32) (locals : Array ValType) (body : Buf) : WasmModule :=
  let internalIdx := fidx.toNat - m.imports.size
  let old := m.funcs[internalIdx]!
  { m with funcs := m.funcs.set! internalIdx { old with locals := locals, body := body.data } }

def addFunc (m : WasmModule) (ft : FuncType) (locals : Array ValType) (body : Buf) : WasmModule × UInt32 :=
  let (m, fidx) := reserveFunc m ft
  (setFuncBody m fidx locals body, fidx)

/-- Register all `"env"` imports on `WasmModule` (must be called BEFORE adding any internal functions!). -/
def registerHostImports (m : WasmModule) : WasmModule × HostImports := Id.run do
  let mut m := m
  let mut mathMap : Std.HashMap String UInt32 := {}
  let mathNames := #[
    "acos", "acosh", "asin", "asinh", "atan", "atanh", "cbrt",
    "cos", "cosh", "exp", "log", "log10", "log2", "sin", "sinh", "tan", "tanh"
  ]
  for name in mathNames do
    let (m', idx) := m.addImport name { params := #[.f64], results := #[.f64] }
    m := m'
    mathMap := mathMap.insert name idx

  let (m', mpzOfStr)    := m.addImport "mpz_of_str"    { params := #[.i32, .i32], results := #[.i32] }; m := m'
  let (m', mpzFree)     := m.addImport "mpz_free"      { params := #[.i32], results := #[] }; m := m'
  let (m', u64ToNatBig) := m.addImport "u64_to_nat_big" { params := #[.i64], results := #[.i64] }; m := m'
  let (m', i64ToIntBig) := m.addImport "i64_to_int_big" { params := #[.i64], results := #[.i64] }; m := m'
  let (m', bignumToU64) := m.addImport "bignum_to_u64" { params := #[.i64], results := #[.i64] }; m := m'
  let (m', bignumToF64) := m.addImport "bignum_to_f64" { params := #[.i64], results := #[.f64] }; m := m'
  let (m', bignumUnop)  := m.addImport "bignum_unop"   { params := #[.i32, .i64], results := #[.i64] }; m := m'
  let (m', bignumBinop) := m.addImport "bignum_binop"  { params := #[.i32, .i64, .i64], results := #[.i64] }; m := m'
  let (m', bignumCmp)   := m.addImport "bignum_cmp"    { params := #[.i32, .i64, .i64], results := #[.i32] }; m := m'

  let (m', fsOpen)      := m.addImport "fs_open"       { params := #[.i32, .i32, .i32], results := #[.i64] }; m := m'
  let (m', fsClose)     := m.addImport "fs_close"      { params := #[.i32], results := #[] }; m := m'
  let (m', fsRead)      := m.addImport "fs_read"       { params := #[.i32, .i64], results := #[.i64] }; m := m'
  let (m', fsWrite)     := m.addImport "fs_write"      { params := #[.i32, .i32, .i32], results := #[.i64] }; m := m'
  let (m', fsGetLine)   := m.addImport "fs_get_line"   { params := #[.i32], results := #[.i64] }; m := m'
  let (m', fsFlush)     := m.addImport "fs_flush"      { params := #[.i32], results := #[.i64] }; m := m'
  let (m', fsIsTty)     := m.addImport "fs_is_tty"     { params := #[.i32], results := #[.i32] }; m := m'
  let (m', fsMetadata)  := m.addImport "fs_metadata"   { params := #[.i32, .i32], results := #[.i64] }; m := m'
  let (m', fsReadDir)   := m.addImport "fs_read_dir"   { params := #[.i64, .i32, .i32], results := #[.i64] }; m := m'
  let (m', fsDirOp)     := m.addImport "fs_dir_op"     { params := #[.i32, .i32, .i32, .i32, .i32], results := #[.i64] }; m := m'
  let (m', sysGetenv)   := m.addImport "sys_getenv"    { params := #[.i32, .i32], results := #[.i64] }; m := m'
  let (m', sysRandBytes):= m.addImport "sys_random_bytes" { params := #[.i64], results := #[.i64] }; m := m'
  let (m', sysTime)     := m.addImport "sys_time"      { params := #[.i32], results := #[.i64] }; m := m'
  let (m', sysExit)     := m.addImport "sys_exit"      { params := #[.i32], results := #[] }; m := m'
  let (m', sysDbgWrite) := m.addImport "sys_dbg_write" { params := #[.i32, .i32], results := #[] }; m := m'

  return (m, {
    mathMap, mpzOfStr, mpzFree, u64ToNatBig, i64ToIntBig, bignumToU64, bignumToF64,
    bignumUnop, bignumBinop, bignumCmp,
    fsOpen, fsClose, fsRead, fsWrite, fsGetLine, fsFlush, fsIsTty, fsMetadata, fsReadDir, fsDirOp,
    sysGetenv, sysRandBytes, sysTime, sysExit, sysDbgWrite
  })

/-! ### Allocator, Perceus RC, Closures, and Exported Helpers -/

/-- Build and attach the entire `CoreRuntime` to `m` given the end of the static heap (`initialBump`). -/
def emitCoreRuntime (m : WasmModule) (imps : HostImports) (initialBump : UInt32) : WasmModule × CoreRuntime := Id.run do
  let mut m := m
  let initHeapBytes := m.minPages * 65536
  let (m', gBumpPtr)      := m.addGlobal (.i32 initialBump true); m := m'
  let (m', gHeapLimit)    := m.addGlobal (.i32 initHeapBytes true); m := m'
  let (m', gStdinStream)  := m.addGlobal (.i64 0 true); m := m'
  let (m', gStdoutStream) := m.addGlobal (.i64 0 true); m := m'
  let (m', gStderrStream) := m.addGlobal (.i64 0 true); m := m'

  -- Dummy trap function for table slot 0
  let (m', trapFn) := addFunc m { params := #[], results := #[] } #[] (Buf.empty.unreachable_); m := m'

  -- Intern closure function types `(i64^arity) -> i64` for `arity = 1..16`
  let mut closureTypes : Array UInt32 := #[]
  for arity in [1:17] do
    let ft : FuncType := { params := Array.replicate arity .i64, results := #[.i64] }
    let (m', tidx) := m.internType ft
    m := m'
    closureTypes := closureTypes.push tidx

  -- Pre-reserve mutually recursive runtime functions
  let (m', alloc)          := reserveFunc m { params := #[.i32], results := #[.i32] }; m := m'
  let (m', freeRaw)        := reserveFunc m { params := #[.i32, .i32], results := #[] }; m := m'
  let (m', deallocObj)     := reserveFunc m { params := #[.i32], results := #[] }; m := m'
  let (m', allocCtor)      := reserveFunc m { params := #[.i32, .i32, .i32], results := #[.i32] }; m := m'
  let (m', boxU64)         := reserveFunc m { params := #[.i64], results := #[.i64] }; m := m'
  let (m', boxF64)         := reserveFunc m { params := #[.f64], results := #[.i64] }; m := m'
  let (m', inc)            := reserveFunc m { params := #[.i64], results := #[] }; m := m'
  let (m', incN)           := reserveFunc m { params := #[.i64, .i32], results := #[] }; m := m'
  let (m', dec)            := reserveFunc m { params := #[.i64], results := #[] }; m := m'
  let (m', decN)           := reserveFunc m { params := #[.i64, .i32], results := #[] }; m := m'
  let (m', del)            := reserveFunc m { params := #[.i64], results := #[] }; m := m'
  let (m', freeUnique)     := reserveFunc m { params := #[.i32], results := #[] }; m := m'
  let (m', markPersistent) := reserveFunc m { params := #[.i64], results := #[] }; m := m'

  let mut applyFns : Array UInt32 := #[]
  for k in [1:17] do
    let ft : FuncType := { params := Array.replicate (k + 1) .i64, results := #[.i64] }
    let (m', fidx) := reserveFunc m ft
    m := m'
    applyFns := applyFns.push fidx

  let mut b := Buf.empty

  /-
    1. `$alloc(reqBytes : i32) -> i32`
    Freelists at linear memory `16 + 4 * cls`:
    - `cls = 0..31`: exact 8-byte classes `16, 24, ..., 264` (`cls = (sz >>> 3) - 2`).
    - `cls = 32..47`: power-of-2 classes `512, 1024, ..., 16777216` (`sz = 1 <<< log2ceil(reqBytes)`).
    - Larger than `16 MiB`: bump-allocated directly (8-byte aligned).
    Locals: `0: reqBytes (param)`, `1: sz`, `2: cls`, `3: slotAddr`, `4: p`, `5: next`, `6: needPages`
  -/
  if true then
    b := Buf.empty
    -- sz = max(16, (reqBytes + 7) & -8)
    b := b.localGet 0 |>.i32Const 7 |>.i32Add |>.i32Const 0xFFFFFFF8 |>.i32And
    b := b.localTee 1 |>.i32Const 16 |>.i32LtU
    b := b.if_ |>.i32Const 16 |>.localSet 1 |>.end_

    -- Compute freelist class `cls` (-1 if > 16 MiB)
    b := b.localGet 1 |>.i32Const 264 |>.i32LeU
    b := b.if_
      -- Small class: cls = (sz >>> 3) - 2  (in 0..31)
      |>.localGet 1 |>.i32Const 3 |>.i32ShrU |>.i32Const 2 |>.i32Sub |>.localSet 2
    |>.else_
      |>.localGet 1 |>.i32Const 0x1000000 |>.i32LeU
      |>.if_
        -- Power-of-2 bucket: k = 32 - clz(max(512, sz) - 1), where k in 9..24 -> cls = 32 + (k - 9) = k + 23
        |>.localGet 1 |>.i32Const 512 |>.i32LtU
        |>.if_ |>.i32Const 512 |>.localSet 1 |>.end_
        |>.i32Const 32 |>.localGet 1 |>.i32Const 1 |>.i32Sub |>.i32Clz |>.i32Sub
        |>.localSet 2  -- k in 9..24
        |>.i32Const 1 |>.localGet 2 |>.i32Shl |>.localSet 1  -- round `sz` up to exact `1 <<< k`!
        |>.localGet 2 |>.i32Const 23 |>.i32Add |>.localSet 2 -- cls in 32..47
      |>.else_
        |>.i32Const 0xFFFFFFFF |>.localSet 2
      |>.end_
    |>.end_

    -- Check freelist if `cls <u 48`
    b := b.localGet 2 |>.i32Const 48 |>.i32LtU
    b := b.if_
      |>.localGet 2 |>.i32Const 2 |>.i32Shl |>.i32Const 16 |>.i32Add |>.localTee 3
      |>.i32Load 0 |>.localTee 4
      |>.i32Const 0 |>.i32Ne
      |>.if_
        -- Pop `p` from freelist: `*slotAddr = *p; return p`
        |>.localGet 3 |>.localGet 4 |>.i32Load 0 |>.i32Store 0
        |>.localGet 4 |>.return_
      |>.end_
    |>.end_

    -- Bump allocate `sz` bytes from `$gBumpPtr`
    b := b.globalGet gBumpPtr |>.localTee 4
    b := b.localGet 1 |>.i32Add |>.localTee 5
    -- Note: check unsigned overflow (`next <u p`) OR `next >u $gHeapLimit`
    b := b.localGet 4 |>.i32LtU
    b := b.if_ |>.unreachable_ |>.end_
    b := b.localGet 5 |>.globalGet gHeapLimit |>.i32GtU
    b := b.if_
      -- needPages = ((next - heapLimit) + 65535) >>> 16; grow by max(64, needPages)
      |>.localGet 5 |>.globalGet gHeapLimit |>.i32Sub |>.i32Const 65535 |>.i32Add |>.i32Const 16 |>.i32ShrU
      |>.localTee 6 |>.i32Const 64 |>.i32LtU
      |>.if_ |>.i32Const 64 |>.localSet 6 |>.end_
      |>.localGet 6 |>.memoryGrow |>.i32Const 0xFFFFFFFF |>.i32Eq
      |>.if_
        -- Retry exact `needPages` before trapping on OOM
        |>.localGet 5 |>.globalGet gHeapLimit |>.i32Sub |>.i32Const 65535 |>.i32Add |>.i32Const 16 |>.i32ShrU
        |>.memoryGrow |>.i32Const 0xFFFFFFFF |>.i32Eq
        |>.if_ |>.unreachable_ |>.end_
      |>.end_
      |>.memorySize |>.i32Const 16 |>.i32Shl |>.globalSet gHeapLimit
    |>.end_
    b := b.localGet 5 |>.globalSet gBumpPtr
    b := b.localGet 4
    m := setFuncBody m alloc #[.i32, .i32, .i32, .i32, .i32, .i32] b

  /-
    2. `$freeRaw(ptr : i32, reqBytes : i32)`
    Locals: `0: ptr`, `1: reqBytes`, `2: sz`, `3: cls`, `4: slotAddr`
  -/
  if true then
    b := Buf.empty
    -- Ignore static heap pointers (`ptr <u initialBump`) just in case!
    b := b.localGet 0 |>.i32Const initialBump |>.i32LtU
    b := b.if_ |>.return_ |>.end_

    b := b.localGet 1 |>.i32Const 7 |>.i32Add |>.i32Const 0xFFFFFFF8 |>.i32And
    b := b.localTee 2 |>.i32Const 16 |>.i32LtU
    b := b.if_ |>.i32Const 16 |>.localSet 2 |>.end_

    b := b.localGet 2 |>.i32Const 264 |>.i32LeU
    b := b.if_
      |>.localGet 2 |>.i32Const 3 |>.i32ShrU |>.i32Const 2 |>.i32Sub |>.localSet 3
    |>.else_
      |>.localGet 2 |>.i32Const 0x1000000 |>.i32LeU
      |>.if_
        |>.localGet 2 |>.i32Const 512 |>.i32LtU
        |>.if_ |>.i32Const 512 |>.localSet 2 |>.end_
        |>.i32Const 32 |>.localGet 2 |>.i32Const 1 |>.i32Sub |>.i32Clz |>.i32Sub
        |>.i32Const 23 |>.i32Add |>.localSet 3
      |>.else_
        |>.return_
      |>.end_
    |>.end_

    b := b.localGet 3 |>.i32Const 2 |>.i32Shl |>.i32Const 16 |>.i32Add |>.localSet 4
    -- `*ptr = *slotAddr; *slotAddr = ptr`
    b := b.localGet 0 |>.localGet 4 |>.i32Load 0 |>.i32Store 0
    b := b.localGet 4 |>.localGet 0 |>.i32Store 0
    m := setFuncBody m freeRaw #[.i32, .i32, .i32] b

  /-
    3. `$deallocObj(p : i32)`: compute byte size of object at `p` from its tag & capacity, then `$freeRaw(p, sz)`.
    Locals: `0: p`, `1: tag`, `2: sz`
  -/
  if true then
    b := Buf.empty
    b := b.localGet 0 |>.i32Load8U 7 |>.localTee 1
    -- Array (246): 16 + 8 * cap (cap at p + 12)
    b := b.i32Const tagArray.toUInt32 |>.i32Eq
    b := b.if_
      |>.localGet 0 |>.i32Load 12 |>.i32Const 3 |>.i32Shl |>.i32Const 16 |>.i32Add |>.localSet 2
    |>.else_
      |>.localGet 1 |>.i32Const tagByteArray.toUInt32 |>.i32Eq
      |>.if_
        -- ByteArray (248): 16 + cap
        |>.localGet 0 |>.i32Load 12 |>.i32Const 16 |>.i32Add |>.localSet 2
      |>.else_
        |>.localGet 1 |>.i32Const tagString.toUInt32 |>.i32Eq
        |>.if_
          -- String (249): 24 + cap
          |>.localGet 0 |>.i32Load 12 |>.i32Const 24 |>.i32Add |>.localSet 2
        |>.else_
          -- Ctor / Closure / Mpz / Thunk / Ref / Handle: m_cs_sz at p + 4
          |>.localGet 0 |>.i32Load16U 4 |>.localSet 2
        |>.end_
      |>.end_
    |>.end_
    b := b.localGet 0 |>.localGet 2 |>.call freeRaw
    m := setFuncBody m deallocObj #[.i32, .i32] b

  /-
    4. `$allocCtor(tag : i32, numObjs : i32, payloadBytes : i32) -> i32`
    Allocates `sz = 8 + ((payloadBytes + 7) & -8)`, sets `m_rc = 1`, `m_cs_sz = sz`, `m_other = numObjs`, `m_tag = tag`.
    Locals: `0: tag`, `1: numObjs`, `2: payloadBytes`, `3: sz`, `4: p`
  -/
  if true then
    b := Buf.empty
    b := b.localGet 2 |>.i32Const 7 |>.i32Add |>.i32Const 0xFFFFFFF8 |>.i32And |>.i32Const 8 |>.i32Add |>.localTee 3
    b := b.call alloc |>.localTee 4
    b := b.i32Const 1 |>.i32Store 0
    b := b.localGet 4 |>.localGet 3 |>.i32Store16 4
    b := b.localGet 4 |>.localGet 1 |>.i32Store8 6
    b := b.localGet 4 |>.localGet 0 |>.i32Store8 7
    b := b.localGet 4
    m := setFuncBody m allocCtor #[.i32, .i32] b

  -- 5. `$boxU64(v : i64) -> i64` and `$boxF64(v : f64) -> i64`
  if true then
    b := Buf.empty
    b := b.i32Const 0 |>.i32Const 0 |>.i32Const 8 |>.call allocCtor |>.localTee 1
    b := b.localGet 0 |>.i64Store 8
    b := b.localGet 1 |>.i64ExtendI32U
    m := setFuncBody m boxU64 #[.i32] b
  if true then
    b := Buf.empty
    b := b.i32Const 0 |>.i32Const 0 |>.i32Const 8 |>.call allocCtor |>.localTee 1
    b := b.localGet 0 |>.f64Store 8
    b := b.localGet 1 |>.i64ExtendI32U
    m := setFuncBody m boxF64 #[.i32] b

  -- 6. `$inc(x : i64)` and `$incN(x : i64, n : i32)`
  if true then
    b := Buf.empty
    b := b.localGet 0 |>.i64Const 1 |>.i64And |>.i64Eqz
    b := b.if_
      |>.localGet 0 |>.i32WrapI64 |>.localTee 1
      |>.i32Load 0 |>.localTee 2
      |>.i32Const 0 |>.i32Ne
      |>.if_
        |>.localGet 1 |>.localGet 2 |>.i32Const 1 |>.i32Add |>.i32Store 0
      |>.end_
    |>.end_
    m := setFuncBody m inc #[.i32, .i32] b

  if true then
    b := Buf.empty
    b := b.localGet 0 |>.i64Const 1 |>.i64And |>.i64Eqz
    b := b.if_
      |>.localGet 0 |>.i32WrapI64 |>.localTee 2
      |>.i32Load 0 |>.localTee 3
      |>.i32Const 0 |>.i32Ne
      |>.if_
        |>.localGet 2 |>.localGet 3 |>.localGet 1 |>.i32Add |>.i32Store 0
      |>.end_
    |>.end_
    m := setFuncBody m incN #[.i32, .i32] b

  -- 7. `$dec(x : i64)`, `$decN(x : i64, n : i32)`, `$del(x : i64)`
  if true then
    b := Buf.empty
    b := b.localGet 0 |>.i64Const 1 |>.i64And |>.i64Eqz
    b := b.if_
      |>.localGet 0 |>.i32WrapI64 |>.localTee 1
      |>.i32Load 0 |>.localTee 2
      |>.i32Const 1 |>.i32GtS
      |>.if_
        |>.localGet 1 |>.localGet 2 |>.i32Const 1 |>.i32Sub |>.i32Store 0
      |>.else_
        |>.localGet 2 |>.i32Const 1 |>.i32Eq
        |>.if_
          |>.localGet 1 |>.call freeUnique
        |>.end_
      |>.end_
    |>.end_
    m := setFuncBody m dec #[.i32, .i32] b

  if true then
    b := Buf.empty
    b := b.localGet 0 |>.i64Const 1 |>.i64And |>.i64Eqz
    b := b.if_
      |>.localGet 0 |>.i32WrapI64 |>.localTee 2
      |>.i32Load 0 |>.localTee 3
      |>.localGet 1 |>.i32GtS
      |>.if_
        |>.localGet 2 |>.localGet 3 |>.localGet 1 |>.i32Sub |>.i32Store 0
      |>.else_
        |>.localGet 3 |>.i32Const 0 |>.i32Ne
        |>.if_
          |>.localGet 2 |>.call freeUnique
        |>.end_
      |>.end_
    |>.end_
    m := setFuncBody m decN #[.i32, .i32] b

  if true then
    b := Buf.empty
    b := b.localGet 0 |>.i64Const 1 |>.i64And |>.i64Eqz
    b := b.if_
      |>.localGet 0 |>.i32WrapI64 |>.localTee 1
      |>.i32Load 0 |>.i32Const 0 |>.i32Ne
      |>.if_
        |>.localGet 1 |>.call deallocObj
      |>.end_
    |>.end_
    m := setFuncBody m del #[.i32] b

  /-
    8. `$freeUnique(p : i32)`: frees object `p` whose `m_rc` was `1`, decrementing children.
    Tail-loops on the LAST child of `Ctor` (`tag <= 244`) so dropping deep `List`s takes O(1) Wasm stack!
    Locals: `0: p`, `1: tag`, `2: n`, `3: i`, `4: lastChild`, `5: rc`
  -/
  if true then
    b := Buf.empty
    b := b.loop_  -- $tail_loop (depth 0 inside loop)
      |>.localGet 0 |>.i32Load8U 7 |>.localTee 1
      |>.i32Const tagMaxCtor.toUInt32 |>.i32LeU
      |>.if_  -- Ctor (depth 1 -> loop is depth 1!)
        |>.localGet 0 |>.i32Load8U 6 |>.localTee 2
        |>.i32Eqz
        |>.if_
          |>.localGet 0 |>.call deallocObj |>.return_
        |>.end_
        -- Dec children `0 .. n - 2`
        |>.i32Const 0 |>.localSet 3
        |>.block_ |>.loop_
          |>.localGet 3 |>.localGet 2 |>.i32Const 1 |>.i32Sub |>.i32GeU |>.brIf 1
          |>.localGet 0 |>.localGet 3 |>.i32Const 3 |>.i32Shl |>.i32Add |>.i64Load 8 |>.call dec
          |>.localGet 3 |>.i32Const 1 |>.i32Add |>.localSet 3
          |>.br 0
        |>.end_ |>.end_
        -- Load last child `n - 1`, dealloc `p`, and tail-loop if last child becomes uniquely dead!
        |>.localGet 0 |>.localGet 2 |>.i32Const 1 |>.i32Sub |>.i32Const 3 |>.i32Shl |>.i32Add |>.i64Load 8 |>.localSet 4
        |>.localGet 0 |>.call deallocObj
        |>.localGet 4 |>.i64Const 1 |>.i64And |>.i64Eqz
        |>.if_  -- inside this `if`, `$tail_loop` is at depth 2!
          |>.localGet 4 |>.i32WrapI64 |>.localTee 0
          |>.i32Load 0 |>.localTee 5
          |>.i32Const 1 |>.i32GtS
          |>.if_
            |>.localGet 0 |>.localGet 5 |>.i32Const 1 |>.i32Sub |>.i32Store 0
          |>.else_
            |>.localGet 5 |>.i32Const 1 |>.i32Eq
            |>.if_  -- `$tail_loop` is at depth 4 (`if` -> `else/if` -> `if(non-scalar)` -> `if(ctor)` -> `loop`)!
              |>.br 4
            |>.end_
          |>.end_
        |>.end_
        |>.return_
      |>.end_

      -- Closure (245): `numFixed` at `p + 14`, elems at `p + 16 + 8*i`
      |>.localGet 1 |>.i32Const tagClosure.toUInt32 |>.i32Eq
      |>.if_
        |>.localGet 0 |>.i32Load16U 14 |>.localSet 2
        |>.i32Const 0 |>.localSet 3
        |>.block_ |>.loop_
          |>.localGet 3 |>.localGet 2 |>.i32GeU |>.brIf 1
          |>.localGet 0 |>.localGet 3 |>.i32Const 3 |>.i32Shl |>.i32Add |>.i64Load 16 |>.call dec
          |>.localGet 3 |>.i32Const 1 |>.i32Add |>.localSet 3
          |>.br 0
        |>.end_ |>.end_
        |>.localGet 0 |>.call deallocObj |>.return_
      |>.end_

      -- Array (246): `size` at `p + 8`, elems at `p + 16 + 8*i`
      |>.localGet 1 |>.i32Const tagArray.toUInt32 |>.i32Eq
      |>.if_
        |>.localGet 0 |>.i32Load 8 |>.localSet 2
        |>.i32Const 0 |>.localSet 3
        |>.block_ |>.loop_
          |>.localGet 3 |>.localGet 2 |>.i32GeU |>.brIf 1
          |>.localGet 0 |>.localGet 3 |>.i32Const 3 |>.i32Shl |>.i32Add |>.i64Load 16 |>.call dec
          |>.localGet 3 |>.i32Const 1 |>.i32Add |>.localSet 3
          |>.br 0
        |>.end_ |>.end_
        |>.localGet 0 |>.call deallocObj |>.return_
      |>.end_

      -- Mpz (250): release JS BigInt handle at `p + 8`
      |>.localGet 1 |>.i32Const tagMpz.toUInt32 |>.i32Eq
      |>.if_
        |>.localGet 0 |>.i32Load 8 |>.call imps.mpzFree
        |>.localGet 0 |>.call deallocObj |>.return_
      |>.end_

      -- Thunk (251): `m_value` at `p + 8`, `m_closure` at `p + 16` (`0` if absent)
      |>.localGet 1 |>.i32Const tagThunk.toUInt32 |>.i32Eq
      |>.if_
        |>.localGet 0 |>.i64Load 8 |>.localTee 4 |>.i64Const 0 |>.i64Ne
        |>.if_ |>.localGet 4 |>.call dec |>.end_
        |>.localGet 0 |>.i64Load 16 |>.localTee 4 |>.i64Const 0 |>.i64Ne
        |>.if_ |>.localGet 4 |>.call dec |>.end_
        |>.localGet 0 |>.call deallocObj |>.return_
      |>.end_

      -- Ref (253): `m_value` at `p + 8`
      |>.localGet 1 |>.i32Const tagRef.toUInt32 |>.i32Eq
      |>.if_
        |>.localGet 0 |>.i64Load 8 |>.call dec
        |>.localGet 0 |>.call deallocObj |>.return_
      |>.end_

      -- Handle (254): close OS/virtual fd at `p + 8`
      |>.localGet 1 |>.i32Const tagHandle.toUInt32 |>.i32Eq
      |>.if_
        |>.localGet 0 |>.i32Load 8 |>.call imps.fsClose
        |>.localGet 0 |>.call deallocObj |>.return_
      |>.end_

      -- ByteArray (248) / String (249): no child refs
      |>.localGet 0 |>.call deallocObj
    |>.end_
    m := setFuncBody m freeUnique #[.i32, .i32, .i32, .i64, .i32] b

  /-
    9. `$markPersistent(x : i64)`: recursively sets `m_rc = 0` on `x` and all reachable heap children
    (tail-looping on last child of `Ctor`!).
    Locals: `0: x (i64)`, `1: p (i32)`, `2: tag (i32)`, `3: n (i32)`, `4: i (i32)`, `5: child (i64)`
  -/
  if true then
    b := Buf.empty
    b := b.loop_  -- $mp_loop
      |>.localGet 0 |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne
      |>.if_ |>.return_ |>.end_
      |>.localGet 0 |>.i32WrapI64 |>.localTee 1
      |>.i32Load 0 |>.i32Eqz
      |>.if_ |>.return_ |>.end_
      -- Set m_rc = 0
      |>.localGet 1 |>.i32Const 0 |>.i32Store 0
      |>.localGet 1 |>.i32Load8U 7 |>.localTee 2
      |>.i32Const tagMaxCtor.toUInt32 |>.i32LeU
      |>.if_  -- Ctor (inside `if`, `$mp_loop` is at depth 1)
        |>.localGet 1 |>.i32Load8U 6 |>.localTee 3
        |>.i32Eqz
        |>.if_ |>.return_ |>.end_
        |>.i32Const 0 |>.localSet 4
        |>.block_ |>.loop_
          |>.localGet 4 |>.localGet 3 |>.i32Const 1 |>.i32Sub |>.i32GeU |>.brIf 1
          |>.localGet 1 |>.localGet 4 |>.i32Const 3 |>.i32Shl |>.i32Add |>.i64Load 8 |>.call markPersistent
          |>.localGet 4 |>.i32Const 1 |>.i32Add |>.localSet 4
          |>.br 0
        |>.end_ |>.end_
        |>.localGet 1 |>.localGet 3 |>.i32Const 1 |>.i32Sub |>.i32Const 3 |>.i32Shl |>.i32Add |>.i64Load 8 |>.localSet 0
        |>.br 1  -- jump to `$mp_loop`!
      |>.end_
      |>.localGet 2 |>.i32Const tagClosure.toUInt32 |>.i32Eq
      |>.if_
        |>.localGet 1 |>.i32Load16U 14 |>.localSet 3
        |>.i32Const 0 |>.localSet 4
        |>.block_ |>.loop_
          |>.localGet 4 |>.localGet 3 |>.i32GeU |>.brIf 1
          |>.localGet 1 |>.localGet 4 |>.i32Const 3 |>.i32Shl |>.i32Add |>.i64Load 16 |>.call markPersistent
          |>.localGet 4 |>.i32Const 1 |>.i32Add |>.localSet 4
          |>.br 0
        |>.end_ |>.end_
        |>.return_
      |>.end_
      |>.localGet 2 |>.i32Const tagArray.toUInt32 |>.i32Eq
      |>.if_
        |>.localGet 1 |>.i32Load 8 |>.localSet 3
        |>.i32Const 0 |>.localSet 4
        |>.block_ |>.loop_
          |>.localGet 4 |>.localGet 3 |>.i32GeU |>.brIf 1
          |>.localGet 1 |>.localGet 4 |>.i32Const 3 |>.i32Shl |>.i32Add |>.i64Load 16 |>.call markPersistent
          |>.localGet 4 |>.i32Const 1 |>.i32Add |>.localSet 4
          |>.br 0
        |>.end_ |>.end_
        |>.return_
      |>.end_
      |>.localGet 2 |>.i32Const tagThunk.toUInt32 |>.i32Eq
      |>.if_
        |>.localGet 1 |>.i64Load 8 |>.localTee 5 |>.i64Const 0 |>.i64Ne
        |>.if_ |>.localGet 5 |>.call markPersistent |>.end_
        |>.localGet 1 |>.i64Load 16 |>.localTee 5 |>.i64Const 0 |>.i64Ne
        |>.if_ |>.localGet 5 |>.call markPersistent |>.end_
        |>.return_
      |>.end_
      |>.localGet 2 |>.i32Const tagRef.toUInt32 |>.i32Eq
      |>.if_
        |>.localGet 1 |>.i64Load 8 |>.localSet 0
        |>.br 1
      |>.end_
    |>.end_
    m := setFuncBody m markPersistent #[.i32, .i32, .i32, .i32, .i64] b

  /-
    10. `$rt_apply_1(f : i64, a0 : i64) -> i64`
    Consumes `f` and `a0`.
    - Fast path (`nfixed == 0 && arity == 1`): dec/free `f`, `return_call_indirect (type 1) (a0, elemIdx)`!
    - Under-application (`nfixed + 1 < arity`): allocate new closure (`nfixed + 1`), copy fixed args (`inc` if `rc(f) != 1`),
      store `a0`, dec/dealloc `f`, return new closure!
    - Exact saturation (`nfixed + 1 == arity`, where `arity` in `2..16`):
      load `elemIdx`, load `fixed[0..arity-2]` into locals (`inc` if `rc(f) != 1`), dealloc/dec `f`,
      dispatch on `arity` to `return_call_indirect (type arity) (fixed[0..arity-2], a0, elemIdx)`!
    Locals:
      `0: f`, `1: a0` (params)
      `2: p (i32)`, `3: elemIdx (i32)`, `4: arity (i32)`, `5: nfixed (i32)`, `6: rc (i32)`,
      `7: p2 (i32)`, `8: i (i32)`,
      `9..23`: 15 `i64` locals holding `fixed[0..14]`!
  -/
  if true then
    let apply1 := applyFns[0]!
    b := Buf.empty
    b := b.localGet 0 |>.i32WrapI64 |>.localTee 2
    b := b.i32Load 8 |>.localSet 3     -- elemIdx
    b := b.localGet 2 |>.i32Load16U 12 |>.localSet 4  -- arity
    b := b.localGet 2 |>.i32Load16U 14 |>.localTee 5  -- nfixed

    -- Ultra-hot fast path: `nfixed == 0 && arity == 1`
    b := b.i32Eqz
    b := b.if_
      |>.localGet 4 |>.i32Const 1 |>.i32Eq
      |>.if_
        |>.localGet 2 |>.i32Load 0 |>.localTee 6
        |>.i32Const 1 |>.i32Eq
        |>.if_
          |>.localGet 2 |>.call deallocObj
        |>.else_
          |>.localGet 6 |>.i32Const 1 |>.i32GtS
          |>.if_ |>.localGet 2 |>.localGet 6 |>.i32Const 1 |>.i32Sub |>.i32Store 0 |>.end_
        |>.end_
        |>.localGet 1 |>.localGet 3 |>.returnCallIndirect closureTypes[0]!
      |>.end_
    |>.end_

    -- Under-saturation: `nfixed + 1 <u arity`
    b := b.localGet 5 |>.i32Const 1 |>.i32Add |>.localGet 4 |>.i32LtU
    b := b.if_
      -- sz = 16 + 8 * (nfixed + 1)
      |>.localGet 5 |>.i32Const 1 |>.i32Add |>.i32Const 3 |>.i32Shl |>.i32Const 16 |>.i32Add |>.localTee 8
      |>.call alloc |>.localTee 7
      |>.i32Const 1 |>.i32Store 0
      |>.localGet 7 |>.localGet 8 |>.i32Store16 4
      |>.localGet 7 |>.i32Const 0 |>.i32Store8 6
      |>.localGet 7 |>.i32Const tagClosure.toUInt32 |>.i32Store8 7
      |>.localGet 7 |>.localGet 3 |>.i32Store 8
      |>.localGet 7 |>.localGet 4 |>.i32Store16 12
      |>.localGet 7 |>.localGet 5 |>.i32Const 1 |>.i32Add |>.i32Store16 14
      -- Check if `f` is exclusive (`rc == 1`): if so, move fixed args without `inc` and `deallocObj(p)`!
      |>.localGet 2 |>.i32Load 0 |>.localTee 6 |>.i32Const 1 |>.i32Eq
      |>.if_
        |>.localGet 7 |>.i32Const 16 |>.i32Add
        |>.localGet 2 |>.i32Const 16 |>.i32Add
        |>.localGet 5 |>.i32Const 3 |>.i32Shl
        |>.memoryCopy
        |>.localGet 2 |>.call deallocObj
      |>.else_
        |>.i32Const 0 |>.localSet 8
        |>.block_ |>.loop_
          |>.localGet 8 |>.localGet 5 |>.i32GeU |>.brIf 1
          |>.localGet 2 |>.localGet 8 |>.i32Const 3 |>.i32Shl |>.i32Add |>.i64Load 16
          |>.localTee 9 |>.call inc
          |>.localGet 7 |>.localGet 8 |>.i32Const 3 |>.i32Shl |>.i32Add |>.localGet 9 |>.i64Store 16
          |>.localGet 8 |>.i32Const 1 |>.i32Add |>.localSet 8
          |>.br 0
        |>.end_ |>.end_
        |>.localGet 6 |>.i32Const 1 |>.i32GtS
        |>.if_ |>.localGet 2 |>.localGet 6 |>.i32Const 1 |>.i32Sub |>.i32Store 0 |>.end_
      |>.end_
      -- Store `a0` at `p2 + 16 + 8 * nfixed` and return `p2`
      |>.localGet 7 |>.localGet 5 |>.i32Const 3 |>.i32Shl |>.i32Add |>.localGet 1 |>.i64Store 16
      |>.localGet 7 |>.i64ExtendI32U |>.return_
    |>.end_

    -- Exact saturation (`nfixed + 1 == arity`, `arity` in `2..16`, so `nfixed` in `1..15`):
    -- Load fixed[0..nfixed-1] into locals `9 .. 9 + nfixed - 1`, managing RC of `f`!
    b := b.localGet 2 |>.i32Load 0 |>.localSet 6
    for idx in [:15] do
      let locIdx : UInt32 := UInt32.ofNat (9 + idx)
      b := b.localGet 5 |>.i32ConstNat idx |>.i32GtU
      b := b.if_
        |>.localGet 2 |>.i64Load (UInt32.ofNat (16 + 8 * idx)) |>.localSet locIdx
        |>.localGet 6 |>.i32Const 1 |>.i32Ne
        |>.if_ |>.localGet locIdx |>.call inc |>.end_
      |>.end_
    b := b.localGet 6 |>.i32Const 1 |>.i32Eq
    b := b.if_
      |>.localGet 2 |>.call deallocObj
    |>.else_
      |>.localGet 6 |>.i32Const 1 |>.i32GtS
      |>.if_ |>.localGet 2 |>.localGet 6 |>.i32Const 1 |>.i32Sub |>.i32Store 0 |>.end_
    |>.end_

    -- Dispatch on `arity` (`2..16`) to `return_call_indirect`!
    for arity in [2:17] do
      b := b.localGet 4 |>.i32ConstNat arity |>.i32Eq
      b := b.if_
      for idx in [:(arity - 1)] do
        b := b.localGet (UInt32.ofNat (9 + idx))
      b := b.localGet 1 |>.localGet 3 |>.returnCallIndirect closureTypes[arity - 1]!
      b := b.end_
    b := b.unreachable_

    let locals : Array ValType := #[.i32, .i32, .i32, .i32, .i32, .i32, .i32] ++ Array.replicate 15 .i64
    m := setFuncBody m apply1 locals b

  /-
    11. `$rt_apply_k(f : i64, a0 .. a_{k-1} : i64) -> i64` for `k = 2..16`:
    - Fast path (`nfixed == 0 && arity == k`): dec/dealloc `f`, `return_call_indirect (type k) (a0..a_{k-1}, elemIdx)`!
    - General fallback (curried, partially applied, or over-applied!):
      `f1 = call $rt_apply_1(f, a0); return_call $rt_apply_{k-1}(f1, a1..a_{k-1})`!
  -/
  for k in [2:17] do
    let fidx := applyFns[k - 1]!
    let prevFidx := applyFns[k - 2]!
    -- Params: `0: f`, `1..k: a0..a_{k-1}`. Extra locals: `k+1: p (i32)`, `k+2: elemIdx (i32)`, `k+3: rc (i32)`
    let pLoc    := UInt32.ofNat (k + 1)
    let elemLoc := UInt32.ofNat (k + 2)
    let rcLoc   := UInt32.ofNat (k + 3)
    let mut b2 := Buf.empty
    b2 := b2.localGet 0 |>.i32WrapI64 |>.localTee pLoc
    b2 := b2.i32Load16U 14 |>.i32Eqz
    b2 := b2.if_
      |>.localGet pLoc |>.i32Load16U 12 |>.i32ConstNat k |>.i32Eq
      |>.if_
        |>.localGet pLoc |>.i32Load 8 |>.localSet elemLoc
        |>.localGet pLoc |>.i32Load 0 |>.localTee rcLoc |>.i32Const 1 |>.i32Eq
        |>.if_
          |>.localGet pLoc |>.call deallocObj
        |>.else_
          |>.localGet rcLoc |>.i32Const 1 |>.i32GtS
          |>.if_ |>.localGet pLoc |>.localGet rcLoc |>.i32Const 1 |>.i32Sub |>.i32Store 0 |>.end_
        |>.end_
    for argIdx in [1:(k + 1)] do
      b2 := b2.localGet (UInt32.ofNat argIdx)
    b2 := b2.localGet elemLoc |>.returnCallIndirect closureTypes[k - 1]!
    b2 := b2.end_.end_
    -- Fallback: `return_call $rt_apply_{k-1}(call $rt_apply_1(f, a0), a1..a_{k-1})`
    b2 := b2.localGet 0 |>.localGet 1 |>.call applyFns[0]!
    for argIdx in [2:(k + 1)] do
      b2 := b2.localGet (UInt32.ofNat argIdx)
    b2 := b2.returnCall prevFidx
    m := setFuncBody m fidx #[.i32, .i32, .i32] b2

  /-
    12. Exported host helper constructors (`rt_alloc_mpz`, `rt_mk_string`, `rt_mk_byte_array`, `rt_mk_handle`,
        `rt_io_ok`, `rt_io_user_err`, `rt_io_sys_err`, `rt_mk_option_some`, `rt_mk_cons`, `rt_mk_metadata`, `rt_mk_dir_entry`)
  -/
  -- `rt_alloc_mpz(handle : i32) -> i64`
  let (m', allocMpz) := addFunc m { params := #[.i32], results := #[.i64] } #[.i32] (
    Buf.empty
    |>.i32Const 16 |>.call alloc |>.localTee 1
    |>.i32Const 1 |>.i32Store 0
    |>.localGet 1 |>.i32Const 16 |>.i32Store16 4
    |>.localGet 1 |>.i32Const 0 |>.i32Store8 6
    |>.localGet 1 |>.i32Const tagMpz.toUInt32 |>.i32Store8 7
    |>.localGet 1 |>.localGet 0 |>.i32Store 8
    |>.localGet 1 |>.i32Const 0 |>.i32Store 12
    |>.localGet 1 |>.i64ExtendI32U
  ); m := m'

  -- `rt_mk_string(byteLen : i32, charLen : i32) -> i64` (caller writes UTF-8 bytes at `i32.wrap_i64(res) + 24`)
  let (m', mkString) := addFunc m { params := #[.i32, .i32], results := #[.i64] } #[.i32, .i32] (
    Buf.empty
    |>.localGet 0 |>.i32Const 1 |>.i32Add |>.localTee 2  -- cap = byteLen + 1
    |>.i32Const 24 |>.i32Add |>.call alloc |>.localTee 3
    |>.i32Const 1 |>.i32Store 0
    |>.localGet 3 |>.i32Const 0 |>.i32Store16 4
    |>.localGet 3 |>.i32Const 0 |>.i32Store8 6
    |>.localGet 3 |>.i32Const tagString.toUInt32 |>.i32Store8 7
    |>.localGet 3 |>.localGet 0 |>.i32Store 8   -- utf8ByteLen
    |>.localGet 3 |>.localGet 2 |>.i32Store 12  -- cap
    |>.localGet 3 |>.localGet 1 |>.i32Store 16  -- charLen
    |>.localGet 3 |>.i32Const 0 |>.i32Store 20
    |>.localGet 3 |>.localGet 0 |>.i32Add |>.i32Const 0 |>.i32Store8 24  -- trailing NUL
    |>.localGet 3 |>.i64ExtendI32U
  ); m := m'

  -- `rt_mk_byte_array(size : i32) -> i64` (caller writes bytes at `i32.wrap_i64(res) + 16`)
  let (m', mkByteArray) := addFunc m { params := #[.i32], results := #[.i64] } #[.i32] (
    Buf.empty
    |>.localGet 0 |>.i32Const 16 |>.i32Add |>.call alloc |>.localTee 1
    |>.i32Const 1 |>.i32Store 0
    |>.localGet 1 |>.i32Const 0 |>.i32Store16 4
    |>.localGet 1 |>.i32Const 0 |>.i32Store8 6
    |>.localGet 1 |>.i32Const tagByteArray.toUInt32 |>.i32Store8 7
    |>.localGet 1 |>.localGet 0 |>.i32Store 8
    |>.localGet 1 |>.localGet 0 |>.i32Store 12
    |>.localGet 1 |>.i64ExtendI32U
  ); m := m'

  -- `rt_mk_handle(fd : i32) -> i64`
  let (m', mkHandle) := addFunc m { params := #[.i32], results := #[.i64] } #[.i32] (
    Buf.empty
    |>.i32Const 16 |>.call alloc |>.localTee 1
    |>.i32Const 1 |>.i32Store 0
    |>.localGet 1 |>.i32Const 16 |>.i32Store16 4
    |>.localGet 1 |>.i32Const 0 |>.i32Store8 6
    |>.localGet 1 |>.i32Const tagHandle.toUInt32 |>.i32Store8 7
    |>.localGet 1 |>.localGet 0 |>.i32Store 8
    |>.localGet 1 |>.i32Const 0 |>.i32Store 12
    |>.localGet 1 |>.i64ExtendI32U
  ); m := m'

  -- `rt_io_ok(val : i64) -> i64` (`EST.Out.ok val` = `ctor_0 [val]`)
  let (m', ioOk) := addFunc m { params := #[.i64], results := #[.i64] } #[.i32] (
    Buf.empty
    |>.i32Const 0 |>.i32Const 1 |>.i32Const 8 |>.call allocCtor |>.localTee 1
    |>.localGet 0 |>.i64Store 8
    |>.localGet 1 |>.i64ExtendI32U
  ); m := m'

  -- `rt_io_user_err(msg : i64) -> i64` (`EST.Out.error (IO.Error.userError msg)` = `ctor_1 [ctor_18 [msg]]`)
  let (m', ioUserErr) := addFunc m { params := #[.i64], results := #[.i64] } #[.i32, .i32] (
    Buf.empty
    |>.i32Const 18 |>.i32Const 1 |>.i32Const 8 |>.call allocCtor |>.localTee 1
    |>.localGet 0 |>.i64Store 8
    |>.i32Const 1 |>.i32Const 1 |>.i32Const 8 |>.call allocCtor |>.localTee 2
    |>.localGet 1 |>.i64ExtendI32U |>.i64Store 8
    |>.localGet 2 |>.i64ExtendI32U
  ); m := m'

  /-
    `rt_io_sys_err(kind : i32, fname : i64, code : i32, details : i64) -> i64`:
    - `kind == 11`: `IO.Error.noFileOrDirectory fname code details` (`ctor_11.0.4 [fname, details], sset[2,0]=code`)
    - `kind == 0`:  `IO.Error.alreadyExists (some fname) code details` (`ctor_0.0.4 [some fname, details], sset[2,0]=code`)
    - otherwise:    `IO.Error.otherError code details` (`ctor_1.0.4 [details], sset[1,0]=code`, dec `fname`)
    Wrapped in `EST.Out.error` (`ctor_1 [err]`).
  -/
  let (m', ioSysErr) := addFunc m { params := #[.i32, .i64, .i32, .i64], results := #[.i64] } #[.i32, .i32] (
    Buf.empty
    |>.localGet 0 |>.i32Const 11 |>.i32Eq
    |>.if_
      |>.i32Const 11 |>.i32Const 2 |>.i32Const 20 |>.call allocCtor |>.localTee 4
      |>.localGet 1 |>.i64Store 8
      |>.localGet 4 |>.localGet 3 |>.i64Store 16
      |>.localGet 4 |>.localGet 2 |>.i32Store 24
    |>.else_
      |>.localGet 0 |>.i32Eqz
      |>.if_
        -- Option.some fname = ctor_1 [fname]
        |>.i32Const 1 |>.i32Const 1 |>.i32Const 8 |>.call allocCtor |>.localTee 5
        |>.localGet 1 |>.i64Store 8
        |>.i32Const 0 |>.i32Const 2 |>.i32Const 20 |>.call allocCtor |>.localTee 4
        |>.localGet 5 |>.i64ExtendI32U |>.i64Store 8
        |>.localGet 4 |>.localGet 3 |>.i64Store 16
        |>.localGet 4 |>.localGet 2 |>.i32Store 24
      |>.else_
        |>.localGet 1 |>.call dec
        |>.i32Const 1 |>.i32Const 1 |>.i32Const 12 |>.call allocCtor |>.localTee 4
        |>.localGet 3 |>.i64Store 8
        |>.localGet 4 |>.localGet 2 |>.i32Store 16
      |>.end_
    |>.end_
    |>.i32Const 1 |>.i32Const 1 |>.i32Const 8 |>.call allocCtor |>.localTee 5
    |>.localGet 4 |>.i64ExtendI32U |>.i64Store 8
    |>.localGet 5 |>.i64ExtendI32U
  ); m := m'

  -- `rt_mk_option_some(val : i64) -> i64` (`ctor_1 [val]`)
  let (m', mkOptionSome) := addFunc m { params := #[.i64], results := #[.i64] } #[.i32] (
    Buf.empty
    |>.i32Const 1 |>.i32Const 1 |>.i32Const 8 |>.call allocCtor |>.localTee 1
    |>.localGet 0 |>.i64Store 8
    |>.localGet 1 |>.i64ExtendI32U
  ); m := m'

  -- `rt_mk_cons(head : i64, tail : i64) -> i64` (`ctor_1 [head, tail]`)
  let (m', mkCons) := addFunc m { params := #[.i64, .i64], results := #[.i64] } #[.i32] (
    Buf.empty
    |>.i32Const 1 |>.i32Const 2 |>.i32Const 16 |>.call allocCtor |>.localTee 2
    |>.localGet 0 |>.i64Store 8
    |>.localGet 2 |>.localGet 1 |>.i64Store 16
    |>.localGet 2 |>.i64ExtendI32U
  ); m := m'

  /-
    `rt_mk_metadata(accSec: i64, accNsec: i32, modSec: i64, modNsec: i32, byteSz: i64, ftype: i32, nlinks: i64) -> i64`
    Matches exact Lean 4.35 `IO.FS.Metadata.mk` IR layout:
    - `t1 = ctor_0.0.4 [accSec], sset[1,0]:u32 = accNsec`
    - `t2 = ctor_0.0.4 [modSec], sset[1,0]:u32 = modNsec`
    - `meta = ctor_0.0.17 [t1, t2], sset[2,0]:u64 = byteSz, sset[2,8]:u64 = nlinks, sset[2,16]:u8 = ftype`
  -/
  let (m', mkMetadata) := addFunc m
      { params := #[.i64, .i32, .i64, .i32, .i64, .i32, .i64], results := #[.i64] }
      #[.i32, .i32, .i32] (
    Buf.empty
    |>.i32Const 0 |>.i32Const 1 |>.i32Const 12 |>.call allocCtor |>.localTee 7
    |>.localGet 0 |>.i64Store 8
    |>.localGet 7 |>.localGet 1 |>.i32Store 16
    |>.i32Const 0 |>.i32Const 1 |>.i32Const 12 |>.call allocCtor |>.localTee 8
    |>.localGet 2 |>.i64Store 8
    |>.localGet 8 |>.localGet 3 |>.i32Store 16
    |>.i32Const 0 |>.i32Const 2 |>.i32Const 33 |>.call allocCtor |>.localTee 9
    |>.localGet 7 |>.i64ExtendI32U |>.i64Store 8
    |>.localGet 9 |>.localGet 8 |>.i64ExtendI32U |>.i64Store 16
    |>.localGet 9 |>.localGet 4 |>.i64Store 24
    |>.localGet 9 |>.localGet 6 |>.i64Store 32
    |>.localGet 9 |>.localGet 5 |>.i32Store8 40
    |>.localGet 9 |>.i64ExtendI32U
  ); m := m'

  -- `rt_mk_dir_entry(root : i64, fname : i64) -> i64` (`ctor_0 [root, fname]`, `inc(root)` so `root` can be reused across entries!)
  let (m', mkDirEntry) := addFunc m { params := #[.i64, .i64], results := #[.i64] } #[.i32] (
    Buf.empty
    |>.localGet 0 |>.call inc
    |>.i32Const 0 |>.i32Const 2 |>.i32Const 16 |>.call allocCtor |>.localTee 2
    |>.localGet 0 |>.i64Store 8
    |>.localGet 2 |>.localGet 1 |>.i64Store 16
    |>.localGet 2 |>.i64ExtendI32U
  ); m := m'

  -- Export the host helpers so JS can construct Lean values directly!
  m := m.addExport "memory"           (.memory 0)
        |>.addExport "rt_alloc_mpz"   (.func allocMpz)
        |>.addExport "rt_mk_string"   (.func mkString)
        |>.addExport "rt_mk_byte_array" (.func mkByteArray)
        |>.addExport "rt_mk_handle"   (.func mkHandle)
        |>.addExport "rt_io_ok"       (.func ioOk)
        |>.addExport "rt_io_user_err" (.func ioUserErr)
        |>.addExport "rt_io_sys_err"  (.func ioSysErr)
        |>.addExport "rt_mk_option_some" (.func mkOptionSome)
        |>.addExport "rt_mk_cons"     (.func mkCons)
        |>.addExport "rt_mk_metadata" (.func mkMetadata)
        |>.addExport "rt_mk_dir_entry" (.func mkDirEntry)
        |>.addExport "rt_dec"         (.func dec)

  return (m, {
    imports := imps
    gBumpPtr, gHeapLimit, gStdinStream, gStdoutStream, gStderrStream,
    trapFn, alloc, freeRaw, deallocObj, allocCtor, boxU64, boxF64,
    inc, incN, dec, decN, del, freeUnique, markPersistent, applyFns, closureTypes,
    allocMpz, mkString, mkByteArray, mkHandle, ioOk, ioUserErr, ioSysErr,
    mkOptionSome, mkCons, mkMetadata, mkDirEntry
  })

end Tools.WasmEmit
