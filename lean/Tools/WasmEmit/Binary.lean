/-
  Tools.WasmEmit.Binary: WebAssembly binary format encoder (wasm32 + bulk-memory + tail-call).
-/
import Std.Data.HashMap

namespace Tools.WasmEmit

/-- WebAssembly value types used by the Lean IR backend. -/
inductive ValType where
  | i32
  | i64
  | f32
  | f64
  deriving DecidableEq, Hashable, Repr, Inhabited

namespace ValType

def toByte : ValType → UInt8
  | .i32 => 0x7F
  | .i64 => 0x7E
  | .f32 => 0x7D
  | .f64 => 0x7C

end ValType

/-- WebAssembly block result type (`0x40` for empty, or a single `ValType`). -/
inductive BlockType where
  | empty
  | val (t : ValType)
  deriving DecidableEq, Repr, Inhabited

/-- WebAssembly function signature `(params) -> (results)`. -/
structure FuncType where
  params  : Array ValType
  results : Array ValType
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- Growable byte buffer with LEB128 and Wasm instruction encoders. -/
structure Buf where
  data : ByteArray := ByteArray.emptyWithCapacity 64
  deriving Inhabited

namespace Buf

@[inline] def empty : Buf := {}

@[inline] def size (b : Buf) : Nat := b.data.size

@[inline] def u8 (b : Buf) (x : UInt8) : Buf :=
  { data := b.data.push x }

@[inline] def bytes (b : Buf) (bs : ByteArray) : Buf :=
  { data := b.data ++ bs }

@[inline] def append (b1 b2 : Buf) : Buf :=
  { data := b1.data ++ b2.data }

partial def uleb (b : Buf) (n : Nat) : Buf :=
  let byte : UInt8 := UInt8.ofNat (n % 128)
  let rest := n / 128
  if rest == 0 then
    b.u8 byte
  else
    (b.u8 (byte ||| 0x80)).uleb rest

@[inline] def uleb32 (b : Buf) (n : UInt32) : Buf :=
  b.uleb n.toNat

/-- Signed 32-bit LEB128 (`i32.const` operand, interpreting `u : UInt32` as two's-complement `s32`). -/
partial def sleb32 (b : Buf) (u : UInt32) : Buf :=
  let byte : UInt8 := (u &&& 0x7F).toUInt8
  let sign := (u &&& 0x80000000) != 0
  let next : UInt32 := (u >>> 7) ||| (if sign then 0xFE000000 else 0)
  if (next == 0 && (byte &&& 0x40) == 0) || (next == 0xFFFFFFFF && (byte &&& 0x40) != 0) then
    b.u8 byte
  else
    (b.u8 (byte ||| 0x80)).sleb32 next

/-- Signed 64-bit LEB128 (`i64.const` operand, interpreting `u : UInt64` as two's-complement `s64`). -/
partial def sleb64 (b : Buf) (u : UInt64) : Buf :=
  let byte : UInt8 := (u &&& 0x7F).toUInt8
  let sign := (u &&& 0x8000000000000000) != 0
  let next : UInt64 := (u >>> 7) ||| (if sign then 0xFE00000000000000 else 0)
  if (next == 0 && (byte &&& 0x40) == 0) || (next == 0xFFFFFFFFFFFFFFFF && (byte &&& 0x40) != 0) then
    b.u8 byte
  else
    (b.u8 (byte ||| 0x80)).sleb64 next

def f64Bits (b : Buf) (bits : UInt64) : Buf :=
  b.u8 (bits &&& 0xFF).toUInt8
  |>.u8 ((bits >>> 8) &&& 0xFF).toUInt8
  |>.u8 ((bits >>> 16) &&& 0xFF).toUInt8
  |>.u8 ((bits >>> 24) &&& 0xFF).toUInt8
  |>.u8 ((bits >>> 32) &&& 0xFF).toUInt8
  |>.u8 ((bits >>> 40) &&& 0xFF).toUInt8
  |>.u8 ((bits >>> 48) &&& 0xFF).toUInt8
  |>.u8 ((bits >>> 56) &&& 0xFF).toUInt8

def str (b : Buf) (s : String) : Buf :=
  let utf8 := s.toUTF8
  (b.uleb utf8.size).bytes utf8

def blockTy (b : Buf) : BlockType → Buf
  | .empty => b.u8 0x40
  | .val t => b.u8 t.toByte

/-! ### Control instructions -/

@[inline] def unreachable_ (b : Buf) : Buf := b.u8 0x00
@[inline] def nop (b : Buf) : Buf := b.u8 0x01
@[inline] def block_ (b : Buf) (bt : BlockType := .empty) : Buf := (b.u8 0x02).blockTy bt
@[inline] def loop_ (b : Buf) (bt : BlockType := .empty) : Buf := (b.u8 0x03).blockTy bt
@[inline] def if_ (b : Buf) (bt : BlockType := .empty) : Buf := (b.u8 0x04).blockTy bt
@[inline] def else_ (b : Buf) : Buf := b.u8 0x05
@[inline] def end_ (b : Buf) : Buf := b.u8 0x0B
@[inline] def br (b : Buf) (depth : Nat) : Buf := (b.u8 0x0C).uleb depth
@[inline] def brIf (b : Buf) (depth : Nat) : Buf := (b.u8 0x0D).uleb depth

def brTable (b : Buf) (targets : Array Nat) (defaultTarget : Nat) : Buf :=
  let b := (b.u8 0x0E).uleb targets.size
  let b := targets.foldl (fun acc t => acc.uleb t) b
  b.uleb defaultTarget

@[inline] def return_ (b : Buf) : Buf := b.u8 0x0F
@[inline] def call (b : Buf) (funcIdx : UInt32) : Buf := (b.u8 0x10).uleb32 funcIdx
@[inline] def callIndirect (b : Buf) (typeIdx : UInt32) (tableIdx : UInt32 := 0) : Buf :=
  ((b.u8 0x11).uleb32 typeIdx).uleb32 tableIdx
@[inline] def returnCall (b : Buf) (funcIdx : UInt32) : Buf := (b.u8 0x12).uleb32 funcIdx
@[inline] def returnCallIndirect (b : Buf) (typeIdx : UInt32) (tableIdx : UInt32 := 0) : Buf :=
  ((b.u8 0x13).uleb32 typeIdx).uleb32 tableIdx

@[inline] def drop (b : Buf) : Buf := b.u8 0x1A
@[inline] def select_ (b : Buf) : Buf := b.u8 0x1B

/-! ### Variable & Global instructions -/

@[inline] def localGet (b : Buf) (idx : UInt32) : Buf := (b.u8 0x20).uleb32 idx
@[inline] def localSet (b : Buf) (idx : UInt32) : Buf := (b.u8 0x21).uleb32 idx
@[inline] def localTee (b : Buf) (idx : UInt32) : Buf := (b.u8 0x22).uleb32 idx
@[inline] def globalGet (b : Buf) (idx : UInt32) : Buf := (b.u8 0x23).uleb32 idx
@[inline] def globalSet (b : Buf) (idx : UInt32) : Buf := (b.u8 0x24).uleb32 idx

/-! ### Memory instructions (`wasm32` memarg: align_log2, offset) -/

@[inline] private def memOp (b : Buf) (op : UInt8) (alignLog2 : Nat) (offset : UInt32) : Buf :=
  ((b.u8 op).uleb alignLog2).uleb32 offset

@[inline] def i32Load (b : Buf) (offset : UInt32 := 0) (align : Nat := 2) : Buf := b.memOp 0x28 align offset
@[inline] def i64Load (b : Buf) (offset : UInt32 := 0) (align : Nat := 3) : Buf := b.memOp 0x29 align offset
@[inline] def f64Load (b : Buf) (offset : UInt32 := 0) (align : Nat := 3) : Buf := b.memOp 0x2B align offset
@[inline] def i32Load8S (b : Buf) (offset : UInt32 := 0) : Buf := b.memOp 0x2C 0 offset
@[inline] def i32Load8U (b : Buf) (offset : UInt32 := 0) : Buf := b.memOp 0x2D 0 offset
@[inline] def i32Load16U (b : Buf) (offset : UInt32 := 0) (align : Nat := 1) : Buf := b.memOp 0x2F align offset
@[inline] def i64Load32U (b : Buf) (offset : UInt32 := 0) (align : Nat := 2) : Buf := b.memOp 0x35 align offset

@[inline] def i32Store (b : Buf) (offset : UInt32 := 0) (align : Nat := 2) : Buf := b.memOp 0x36 align offset
@[inline] def i64Store (b : Buf) (offset : UInt32 := 0) (align : Nat := 3) : Buf := b.memOp 0x37 align offset
@[inline] def f64Store (b : Buf) (offset : UInt32 := 0) (align : Nat := 3) : Buf := b.memOp 0x39 align offset
@[inline] def i32Store8 (b : Buf) (offset : UInt32 := 0) : Buf := b.memOp 0x3A 0 offset
@[inline] def i32Store16 (b : Buf) (offset : UInt32 := 0) (align : Nat := 1) : Buf := b.memOp 0x3B align offset

@[inline] def memorySize (b : Buf) : Buf := (b.u8 0x3F).u8 0x00
@[inline] def memoryGrow (b : Buf) : Buf := (b.u8 0x40).u8 0x00
@[inline] def memoryCopy (b : Buf) : Buf := (((b.u8 0xFC).uleb 10).u8 0x00).u8 0x00
@[inline] def memoryFill (b : Buf) : Buf := ((b.u8 0xFC).uleb 11).u8 0x00

/-! ### Constants -/

@[inline] def i32Const (b : Buf) (v : UInt32) : Buf := (b.u8 0x41).sleb32 v
@[inline] def i32ConstNat (b : Buf) (n : Nat) : Buf := b.i32Const (UInt32.ofNat n)
@[inline] def i64Const (b : Buf) (v : UInt64) : Buf := (b.u8 0x42).sleb64 v
@[inline] def f64Const (b : Buf) (v : Float) : Buf := (b.u8 0x44).f64Bits v.toBits

/-! ### Numeric & Comparison instructions -/

@[inline] def i32Eqz (b : Buf) : Buf := b.u8 0x45
@[inline] def i32Eq  (b : Buf) : Buf := b.u8 0x46
@[inline] def i32Ne  (b : Buf) : Buf := b.u8 0x47
@[inline] def i32LtS (b : Buf) : Buf := b.u8 0x48
@[inline] def i32LtU (b : Buf) : Buf := b.u8 0x49
@[inline] def i32GtS (b : Buf) : Buf := b.u8 0x4A
@[inline] def i32GtU (b : Buf) : Buf := b.u8 0x4B
@[inline] def i32LeS (b : Buf) : Buf := b.u8 0x4C
@[inline] def i32LeU (b : Buf) : Buf := b.u8 0x4D
@[inline] def i32GeS (b : Buf) : Buf := b.u8 0x4E
@[inline] def i32GeU (b : Buf) : Buf := b.u8 0x4F

@[inline] def i64Eqz (b : Buf) : Buf := b.u8 0x50
@[inline] def i64Eq  (b : Buf) : Buf := b.u8 0x51
@[inline] def i64Ne  (b : Buf) : Buf := b.u8 0x52
@[inline] def i64LtS (b : Buf) : Buf := b.u8 0x53
@[inline] def i64LtU (b : Buf) : Buf := b.u8 0x54
@[inline] def i64GtS (b : Buf) : Buf := b.u8 0x55
@[inline] def i64GtU (b : Buf) : Buf := b.u8 0x56
@[inline] def i64LeS (b : Buf) : Buf := b.u8 0x57
@[inline] def i64LeU (b : Buf) : Buf := b.u8 0x58
@[inline] def i64GeS (b : Buf) : Buf := b.u8 0x59
@[inline] def i64GeU (b : Buf) : Buf := b.u8 0x5A

@[inline] def f64Eq  (b : Buf) : Buf := b.u8 0x61
@[inline] def f64Ne  (b : Buf) : Buf := b.u8 0x62
@[inline] def f64Lt  (b : Buf) : Buf := b.u8 0x63
@[inline] def f64Gt  (b : Buf) : Buf := b.u8 0x64
@[inline] def f64Le  (b : Buf) : Buf := b.u8 0x65
@[inline] def f64Ge  (b : Buf) : Buf := b.u8 0x66

@[inline] def i32Clz  (b : Buf) : Buf := b.u8 0x67
@[inline] def i32Ctz  (b : Buf) : Buf := b.u8 0x68
@[inline] def i32Popcnt (b : Buf) : Buf := b.u8 0x69
@[inline] def i32Add  (b : Buf) : Buf := b.u8 0x6A
@[inline] def i32Sub  (b : Buf) : Buf := b.u8 0x6B
@[inline] def i32Mul  (b : Buf) : Buf := b.u8 0x6C
@[inline] def i32DivS (b : Buf) : Buf := b.u8 0x6D
@[inline] def i32DivU (b : Buf) : Buf := b.u8 0x6E
@[inline] def i32RemS (b : Buf) : Buf := b.u8 0x6F
@[inline] def i32RemU (b : Buf) : Buf := b.u8 0x70
@[inline] def i32And  (b : Buf) : Buf := b.u8 0x71
@[inline] def i32Or   (b : Buf) : Buf := b.u8 0x72
@[inline] def i32Xor  (b : Buf) : Buf := b.u8 0x73
@[inline] def i32Shl  (b : Buf) : Buf := b.u8 0x74
@[inline] def i32ShrS (b : Buf) : Buf := b.u8 0x75
@[inline] def i32ShrU (b : Buf) : Buf := b.u8 0x76

@[inline] def i64Clz  (b : Buf) : Buf := b.u8 0x79
@[inline] def i64Ctz  (b : Buf) : Buf := b.u8 0x7A
@[inline] def i64Popcnt (b : Buf) : Buf := b.u8 0x7B
@[inline] def i64Add  (b : Buf) : Buf := b.u8 0x7C
@[inline] def i64Sub  (b : Buf) : Buf := b.u8 0x7D
@[inline] def i64Mul  (b : Buf) : Buf := b.u8 0x7E
@[inline] def i64DivS (b : Buf) : Buf := b.u8 0x7F
@[inline] def i64DivU (b : Buf) : Buf := b.u8 0x80
@[inline] def i64RemS (b : Buf) : Buf := b.u8 0x81
@[inline] def i64RemU (b : Buf) : Buf := b.u8 0x82
@[inline] def i64And  (b : Buf) : Buf := b.u8 0x83
@[inline] def i64Or   (b : Buf) : Buf := b.u8 0x84
@[inline] def i64Xor  (b : Buf) : Buf := b.u8 0x85
@[inline] def i64Shl  (b : Buf) : Buf := b.u8 0x86
@[inline] def i64ShrS (b : Buf) : Buf := b.u8 0x87
@[inline] def i64ShrU (b : Buf) : Buf := b.u8 0x88

@[inline] def f64Abs     (b : Buf) : Buf := b.u8 0x99
@[inline] def f64Neg     (b : Buf) : Buf := b.u8 0x9A
@[inline] def f64Ceil    (b : Buf) : Buf := b.u8 0x9B
@[inline] def f64Floor   (b : Buf) : Buf := b.u8 0x9C
@[inline] def f64Trunc   (b : Buf) : Buf := b.u8 0x9D
@[inline] def f64Nearest (b : Buf) : Buf := b.u8 0x9E
@[inline] def f64Sqrt    (b : Buf) : Buf := b.u8 0x9F
@[inline] def f64Add     (b : Buf) : Buf := b.u8 0xA0
@[inline] def f64Sub     (b : Buf) : Buf := b.u8 0xA1
@[inline] def f64Mul     (b : Buf) : Buf := b.u8 0xA2
@[inline] def f64Div     (b : Buf) : Buf := b.u8 0xA3

/-! ### Conversions & Reinterpretations -/

@[inline] def i32WrapI64        (b : Buf) : Buf := b.u8 0xA7
@[inline] def i64ExtendI32S     (b : Buf) : Buf := b.u8 0xAC
@[inline] def i64ExtendI32U     (b : Buf) : Buf := b.u8 0xAD
@[inline] def f64ConvertI32S    (b : Buf) : Buf := b.u8 0xB7
@[inline] def f64ConvertI32U    (b : Buf) : Buf := b.u8 0xB8
@[inline] def f64ConvertI64S    (b : Buf) : Buf := b.u8 0xB9
@[inline] def f64ConvertI64U    (b : Buf) : Buf := b.u8 0xBA
@[inline] def i64ReinterpretF64 (b : Buf) : Buf := b.u8 0xBD
@[inline] def f64ReinterpretI64 (b : Buf) : Buf := b.u8 0xBF
@[inline] def i32TruncSatF64S   (b : Buf) : Buf := (b.u8 0xFC).uleb 2
@[inline] def i32TruncSatF64U   (b : Buf) : Buf := (b.u8 0xFC).uleb 3
@[inline] def i64TruncSatF64S   (b : Buf) : Buf := (b.u8 0xFC).uleb 6
@[inline] def i64TruncSatF64U   (b : Buf) : Buf := (b.u8 0xFC).uleb 7

end Buf

/-- Imported host function in module `"env"`. -/
structure FuncImport where
  mod     : String := "env"
  name    : String
  typeIdx : UInt32
  deriving Repr

/-- Mutable global variable (`i32` or `i64`). -/
inductive GlobalInit where
  | i32 (val : UInt32) (mutable : Bool := true)
  | i64 (val : UInt64) (mutable : Bool := true)
  deriving Repr

/-- Exported entity. -/
inductive ExportKind where
  | func   (idx : UInt32)
  | table  (idx : UInt32)
  | memory (idx : UInt32)
  | global (idx : UInt32)
  deriving Repr

structure ExportEntry where
  name : String
  kind : ExportKind
  deriving Repr

/-- Compiled internal function body. -/
structure FuncDef where
  typeIdx : UInt32
  locals  : Array ValType
  body    : ByteArray  -- raw instruction bytes WITHOUT trailing `0x0B` (added by encoder)
  deriving Inhabited

/-- Active linear-memory data segment. -/
structure DataSeg where
  offset : UInt32
  bytes  : ByteArray

/-- Complete Wasm module builder. -/
structure WasmModule where
  types      : Array FuncType := #[]
  typeMap    : Std.HashMap FuncType UInt32 := {}
  imports    : Array FuncImport := #[]
  funcs      : Array FuncDef := #[]
  tableElems : Array UInt32 := #[]
  minPages   : UInt32 := 1024   -- 64 MiB default initial memory
  maxPages   : UInt32 := 65536  -- 4 GiB wasm32 maximum
  globals    : Array GlobalInit := #[]
  exports    : Array ExportEntry := #[]
  dataSegs   : Array DataSeg := #[]
  deriving Inhabited

namespace WasmModule

def internType (m : WasmModule) (ft : FuncType) : WasmModule × UInt32 :=
  match m.typeMap[ft]? with
  | some idx => (m, idx)
  | none =>
    let idx := UInt32.ofNat m.types.size
    ({ m with types := m.types.push ft, typeMap := m.typeMap.insert ft idx }, idx)

def addImport (m : WasmModule) (name : String) (ft : FuncType) (mod : String := "env") : WasmModule × UInt32 :=
  let (m, tidx) := m.internType ft
  let fidx := UInt32.ofNat m.imports.size
  ({ m with imports := m.imports.push { mod, name, typeIdx := tidx } }, fidx)

def addGlobal (m : WasmModule) (g : GlobalInit) : WasmModule × UInt32 :=
  let gidx := UInt32.ofNat m.globals.size
  ({ m with globals := m.globals.push g }, gidx)

def addExport (m : WasmModule) (name : String) (kind : ExportKind) : WasmModule :=
  { m with exports := m.exports.push { name, kind } }

private def emitSection (out : Buf) (secId : UInt8) (payload : Buf) : Buf :=
  ((out.u8 secId).uleb payload.size).append payload

private def compressLocals (locals : Array ValType) : Array (UInt32 × ValType) := Id.run do
  if locals.isEmpty then return #[]
  let mut runs : Array (UInt32 × ValType) := #[]
  let mut cur := locals[0]!
  let mut cnt : UInt32 := 1
  for i in [1:locals.size] do
    let t := locals[i]!
    if t == cur then
      cnt := cnt + 1
    else
      runs := runs.push (cnt, cur)
      cur := t
      cnt := 1
  runs := runs.push (cnt, cur)
  return runs

/-- Encode the entire `WasmModule` as a valid `.wasm` binary `ByteArray`. -/
def encode (m : WasmModule) : ByteArray := Id.run do
  -- Magic `\0asm` + version `1`
  let mut out := Buf.empty
    |>.u8 0x00 |>.u8 0x61 |>.u8 0x73 |>.u8 0x6D
    |>.u8 0x01 |>.u8 0x00 |>.u8 0x00 |>.u8 0x00

  -- Section 1: Type
  if !m.types.isEmpty then
    let mut s := Buf.empty.uleb m.types.size
    for ft in m.types do
      s := (s.u8 0x60).uleb ft.params.size
      for p in ft.params do s := s.u8 p.toByte
      s := s.uleb ft.results.size
      for r in ft.results do s := s.u8 r.toByte
    out := emitSection out 1 s

  -- Section 2: Import
  if !m.imports.isEmpty then
    let mut s := Buf.empty.uleb m.imports.size
    for imp in m.imports do
      s := (((s.str imp.mod).str imp.name).u8 0x00).uleb32 imp.typeIdx
    out := emitSection out 2 s

  -- Section 3: Function
  if !m.funcs.isEmpty then
    let mut s := Buf.empty.uleb m.funcs.size
    for f in m.funcs do
      s := s.uleb32 f.typeIdx
    out := emitSection out 3 s

  -- Section 4: Table (funcref 0x70, bounded exact size)
  if !m.tableElems.isEmpty then
    let n := m.tableElems.size
    let s := ((((Buf.empty.uleb 1).u8 0x70).u8 0x01).uleb n).uleb n
    out := emitSection out 4 s

  -- Section 5: Memory (wasm32 limits with maximum: flag 0x01)
  do
    let s := (((Buf.empty.uleb 1).u8 0x01).uleb32 m.minPages).uleb32 m.maxPages
    out := emitSection out 5 s

  -- Section 6: Global
  if !m.globals.isEmpty then
    let mut s := Buf.empty.uleb m.globals.size
    for g in m.globals do
      match g with
      | .i32 val mut_ =>
        s := ((((s.u8 ValType.i32.toByte).u8 (if mut_ then 1 else 0)).i32Const val).end_)
      | .i64 val mut_ =>
        s := ((((s.u8 ValType.i64.toByte).u8 (if mut_ then 1 else 0)).i64Const val).end_)
    out := emitSection out 6 s

  -- Section 7: Export
  if !m.exports.isEmpty then
    let mut s := Buf.empty.uleb m.exports.size
    for e in m.exports do
      s := s.str e.name
      match e.kind with
      | .func idx   => s := (s.u8 0x00).uleb32 idx
      | .table idx  => s := (s.u8 0x01).uleb32 idx
      | .memory idx => s := (s.u8 0x02).uleb32 idx
      | .global idx => s := (s.u8 0x03).uleb32 idx
    out := emitSection out 7 s

  -- Section 9: Element (active segment on table 0 starting at elem 0)
  if !m.tableElems.isEmpty then
    let mut s := (((Buf.empty.uleb 1).u8 0x00).i32Const 0).end_
    s := s.uleb m.tableElems.size
    for fidx in m.tableElems do
      s := s.uleb32 fidx
    out := emitSection out 9 s

  -- Section 10: Code
  if !m.funcs.isEmpty then
    let mut s := Buf.empty.uleb m.funcs.size
    for f in m.funcs do
      let runs := compressLocals f.locals
      let mut hdr := Buf.empty.uleb runs.size
      for (cnt, vt) in runs do
        hdr := (hdr.uleb32 cnt).u8 vt.toByte
      -- Body size = local header + raw body bytes + 1 byte for `end` (`0x0B`)
      let totalSize := hdr.size + f.body.size + 1
      s := (((s.uleb totalSize).append hdr).bytes f.body).u8 0x0B
    out := emitSection out 10 s

  -- Section 11: Data
  if !m.dataSegs.isEmpty then
    let mut s := Buf.empty.uleb m.dataSegs.size
    for seg in m.dataSegs do
      s := ((((s.u8 0x00).i32Const seg.offset).end_).uleb seg.bytes.size).bytes seg.bytes
    out := emitSection out 11 s

  return out.data

end WasmModule
end Tools.WasmEmit
