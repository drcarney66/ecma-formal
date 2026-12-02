/-
  Tools.WasmEmit.Externs:
  WebAssembly implementations of Lean 4's primitive `extern` operations:
  - Inline scalar / float / bitwise opcodes (zero call overhead)
  - Pure Wasm `Array`, `ByteArray`, `String` (MurmurHash64A + UTF-8), `ST.Ref`, `Thunk`
  - Fast-path 63-bit `Nat` and `int32` `Int` arithmetic with JS `BigInt` (`mpz`) slow-path fallback
  - Host `IO` & `IO.FS.Handle` wrappers
-/
import Lean
import Tools.WasmEmit.Binary
import Tools.WasmEmit.StaticHeap
import Tools.WasmEmit.Runtime

open Lean Lean.IR

namespace Tools.WasmEmit

/-- Registry of compiled Wasm helper functions for non-inlined `extern` C names. -/
structure ExternRegistry where
  fnByCName : Std.HashMap String UInt32 := {}
  deriving Inhabited

/-! ### Inline Extern Emission (0 Call Overhead) -/

/-- If `cname` can be emitted directly inline as a few Wasm instructions over `argBufs` (where each `argBufs[i]`
    pushes non-erased argument `i`), return `some buf`. Otherwise return `none` so `EmitFn` emits a `call`. -/
def tryEmitInlineExtern (rt : CoreRuntime) (sh : StaticHeap) (cname : String) (argBufs : Array Buf) : Option Buf := do
  match cname, argBufs with
  -- Float binary & unary ops
  | "lean_float_add", #[a, b] => some (a.append b |>.f64Add)
  | "lean_float_sub", #[a, b] => some (a.append b |>.f64Sub)
  | "lean_float_mul", #[a, b] => some (a.append b |>.f64Mul)
  | "lean_float_div", #[a, b] => some (a.append b |>.f64Div)
  | "lean_float_negate", #[a] => some (a.f64Neg)
  | "fabs", #[a]              => some (a.f64Abs)
  | "sqrt", #[a]              => some (a.f64Sqrt)
  | "ceil", #[a]              => some (a.f64Ceil)
  | "floor", #[a]             => some (a.f64Floor)
  | "lean_float_decLt", #[a, b] => some (a.append b |>.f64Lt)
  | "lean_float_decLe", #[a, b] => some (a.append b |>.f64Le)
  | "lean_float_beq",   #[a, b] => some (a.append b |>.f64Eq)
  | "lean_float_of_bits", #[a]  => some (a.f64ReinterpretI64)
  | "lean_float_to_bits", #[a]  => some (a.i64ReinterpretF64)
  | "lean_uint64_to_float", #[a] => some (a.f64ConvertI64U)
  | "lean_float_to_uint64", #[a] => some (a.i64TruncSatF64U)
  | "lean_float_to_uint32", #[a] => some (a.i32TruncSatF64U)
  | "lean_float_to_uint16", #[a] => some (a.i32TruncSatF64U |>.i32Const 0xFFFF |>.i32And)
  | "lean_float_to_uint8",  #[a] => some (a.i32TruncSatF64U |>.i32Const 0xFF |>.i32And)
  | "lean_float_to_usize",  #[a] => some (a.i64TruncSatF64U)
  -- Transcendentals via direct host import call
  | _, #[a] =>
    if let some impIdx := rt.imports.mathMap[cname]? then
      some (a.call impIdx)
    else
      inlineUnaryNonMath rt sh cname a
  | _, _ =>
    inlineMultiArg rt sh cname argBufs
where
  inlineUnaryNonMath (_rt : CoreRuntime) (sh : StaticHeap) (cname : String) (a : Buf) : Option Buf :=
    match cname with
    -- UInt8 unary / conversions
    | "lean_uint8_complement" => some (a.i32Const 0xFF |>.i32Xor)
    | "lean_uint8_to_nat"     => some (a.i64ExtendI32U |>.i64Const 1 |>.i64Shl |>.i64Const 1 |>.i64Or)
    | "lean_uint8_to_uint16"  => some a
    | "lean_uint8_to_uint32"  => some a
    | "lean_uint8_to_uint64"  => some (a.i64ExtendI32U)
    | "lean_uint8_to_usize"   => some (a.i64ExtendI32U)
    -- UInt16 unary / conversions
    | "lean_uint16_complement" => some (a.i32Const 0xFFFF |>.i32Xor)
    | "lean_uint16_to_nat"     => some (a.i64ExtendI32U |>.i64Const 1 |>.i64Shl |>.i64Const 1 |>.i64Or)
    | "lean_uint16_to_uint8"   => some (a.i32Const 0xFF |>.i32And)
    | "lean_uint16_to_uint32"  => some a
    | "lean_uint16_to_uint64"  => some (a.i64ExtendI32U)
    | "lean_uint16_to_usize"   => some (a.i64ExtendI32U)
    -- UInt32 unary / conversions
    | "lean_uint32_complement" => some (a.i32Const 0xFFFFFFFF |>.i32Xor)
    | "lean_uint32_to_nat"     => some (a.i64ExtendI32U |>.i64Const 1 |>.i64Shl |>.i64Const 1 |>.i64Or)
    | "lean_uint32_to_uint8"   => some (a.i32Const 0xFF |>.i32And)
    | "lean_uint32_to_uint16"  => some (a.i32Const 0xFFFF |>.i32And)
    | "lean_uint32_to_uint64"  => some (a.i64ExtendI32U)
    | "lean_uint32_to_usize"   => some (a.i64ExtendI32U)
    -- UInt64 / USize unary / conversions
    | "lean_uint64_complement" | "lean_usize_complement" =>
      some (a.i64Const 0xFFFFFFFFFFFFFFFF |>.i64Xor)
    | "lean_uint64_to_uint8"  | "lean_usize_to_uint8"  => some (a.i32WrapI64 |>.i32Const 0xFF |>.i32And)
    | "lean_uint64_to_uint16" | "lean_usize_to_uint16" => some (a.i32WrapI64 |>.i32Const 0xFFFF |>.i32And)
    | "lean_uint64_to_uint32" | "lean_usize_to_uint32" => some (a.i32WrapI64)
    | "lean_uint64_to_usize"  | "lean_usize_to_uint64" => some a
    -- Platform & pointer helpers
    | "lean_system_platform_nbits"   => some (a.drop |>.i64Const (boxScalar 64))
    | "lean_system_platform_windows" => some (a.drop |>.i32Const 0)
    | "lean_ptr_addr"                => some a
    -- Fast size / length projections
    | "lean_array_get_size" | "lean_byte_array_size" | "lean_string_utf8_byte_size" =>
      some (a.i32WrapI64 |>.i64Load32U 8 |>.i64Const 1 |>.i64Shl |>.i64Const 1 |>.i64Or)
    | "lean_array_size" =>
      some (a.i32WrapI64 |>.i64Load32U 8)
    | "lean_string_length" =>
      some (a.i32WrapI64 |>.i64Load32U 16 |>.i64Const 1 |>.i64Shl |>.i64Const 1 |>.i64Or)
    | _ =>
      let _ := sh
      none

  inlineMultiArg (rt : CoreRuntime) (_sh : StaticHeap) (cname : String) (args : Array Buf) : Option Buf :=
    match cname, args with
    -- Zero-arg standard `IO.FS.Stream`s (marked persistent in `lean_init`, so `inc`/`dec` are no-ops!)
    | "lean_get_stdin",  #[] => some (Buf.empty.globalGet rt.gStdinStream)
    | "lean_get_stdout", #[] => some (Buf.empty.globalGet rt.gStdoutStream)
    | "lean_get_stderr", #[] => some (Buf.empty.globalGet rt.gStderrStream)
    -- UInt8 binary ops
    | "lean_uint8_add", #[a, b] => some (a.append b |>.i32Add |>.i32Const 0xFF |>.i32And)
    | "lean_uint8_sub", #[a, b] => some (a.append b |>.i32Sub |>.i32Const 0xFF |>.i32And)
    | "lean_uint8_mul", #[a, b] => some (a.append b |>.i32Mul |>.i32Const 0xFF |>.i32And)
    | "lean_uint8_land", #[a, b] => some (a.append b |>.i32And)
    | "lean_uint8_lor",  #[a, b] => some (a.append b |>.i32Or)
    | "lean_uint8_xor",  #[a, b] => some (a.append b |>.i32Xor)
    | "lean_uint8_shift_left",  #[a, b] => some (a.append (b.i32Const 7 |>.i32And) |>.i32Shl |>.i32Const 0xFF |>.i32And)
    | "lean_uint8_shift_right", #[a, b] => some (a.append (b.i32Const 7 |>.i32And) |>.i32ShrU)
    | "lean_uint8_dec_eq", #[a, b] => some (a.append b |>.i32Eq)
    | "lean_uint8_dec_lt", #[a, b] => some (a.append b |>.i32LtU)
    | "lean_uint8_dec_le", #[a, b] => some (a.append b |>.i32LeU)
    -- UInt16 binary ops
    | "lean_uint16_add", #[a, b] => some (a.append b |>.i32Add |>.i32Const 0xFFFF |>.i32And)
    | "lean_uint16_sub", #[a, b] => some (a.append b |>.i32Sub |>.i32Const 0xFFFF |>.i32And)
    | "lean_uint16_mul", #[a, b] => some (a.append b |>.i32Mul |>.i32Const 0xFFFF |>.i32And)
    | "lean_uint16_land", #[a, b] => some (a.append b |>.i32And)
    | "lean_uint16_lor",  #[a, b] => some (a.append b |>.i32Or)
    | "lean_uint16_xor",  #[a, b] => some (a.append b |>.i32Xor)
    | "lean_uint16_shift_left",  #[a, b] => some (a.append (b.i32Const 15 |>.i32And) |>.i32Shl |>.i32Const 0xFFFF |>.i32And)
    | "lean_uint16_shift_right", #[a, b] => some (a.append (b.i32Const 15 |>.i32And) |>.i32ShrU)
    | "lean_uint16_dec_eq", #[a, b] => some (a.append b |>.i32Eq)
    | "lean_uint16_dec_lt", #[a, b] => some (a.append b |>.i32LtU)
    | "lean_uint16_dec_le", #[a, b] => some (a.append b |>.i32LeU)
    -- UInt32 binary ops
    | "lean_uint32_add", #[a, b] => some (a.append b |>.i32Add)
    | "lean_uint32_sub", #[a, b] => some (a.append b |>.i32Sub)
    | "lean_uint32_mul", #[a, b] => some (a.append b |>.i32Mul)
    | "lean_uint32_land", #[a, b] => some (a.append b |>.i32And)
    | "lean_uint32_lor",  #[a, b] => some (a.append b |>.i32Or)
    | "lean_uint32_xor",  #[a, b] => some (a.append b |>.i32Xor)
    | "lean_uint32_shift_left",  #[a, b] => some (a.append b |>.i32Shl)
    | "lean_uint32_shift_right", #[a, b] => some (a.append b |>.i32ShrU)
    | "lean_uint32_dec_eq", #[a, b] => some (a.append b |>.i32Eq)
    | "lean_uint32_dec_lt", #[a, b] => some (a.append b |>.i32LtU)
    | "lean_uint32_dec_le", #[a, b] => some (a.append b |>.i32LeU)
    -- UInt64 & USize binary ops
    | "lean_uint64_add", #[a, b] | "lean_usize_add", #[a, b] => some (a.append b |>.i64Add)
    | "lean_uint64_sub", #[a, b] | "lean_usize_sub", #[a, b] => some (a.append b |>.i64Sub)
    | "lean_uint64_mul", #[a, b] | "lean_usize_mul", #[a, b] => some (a.append b |>.i64Mul)
    | "lean_uint64_land", #[a, b] | "lean_usize_land", #[a, b] => some (a.append b |>.i64And)
    | "lean_uint64_lor",  #[a, b] | "lean_usize_lor",  #[a, b] => some (a.append b |>.i64Or)
    | "lean_uint64_xor",  #[a, b] | "lean_usize_xor",  #[a, b] => some (a.append b |>.i64Xor)
    | "lean_uint64_shift_left",  #[a, b] | "lean_usize_shift_left",  #[a, b] => some (a.append b |>.i64Shl)
    | "lean_uint64_shift_right", #[a, b] | "lean_usize_shift_right", #[a, b] => some (a.append b |>.i64ShrU)
    | "lean_uint64_dec_eq", #[a, b] | "lean_usize_dec_eq", #[a, b] => some (a.append b |>.i64Eq)
    | "lean_uint64_dec_lt", #[a, b] | "lean_usize_dec_lt", #[a, b] => some (a.append b |>.i64LtU)
    | "lean_uint64_dec_le", #[a, b] | "lean_usize_dec_le", #[a, b] => some (a.append b |>.i64LeU)
    -- Borrowed unchecked array & bytearray reads (super hot in HashMap & Machine!)
    | "lean_array_uget_borrowed", #[a, i] =>
      some (a.i32WrapI64 |>.append (i.i32WrapI64 |>.i32Const 3 |>.i32Shl) |>.i32Add |>.i64Load 16)
    | "lean_array_fget_borrowed", #[a, i] =>
      some (a.i32WrapI64 |>.append (i.i64Const 1 |>.i64ShrU |>.i32WrapI64 |>.i32Const 3 |>.i32Shl) |>.i32Add |>.i64Load 16)
    | "lean_byte_array_fget", #[a, i] =>
      some (a.i32WrapI64 |>.append (i.i64Const 1 |>.i64ShrU |>.i32WrapI64) |>.i32Add |>.i32Load8U 16)
    | "lean_string_uget_byte_fast", #[s, i] =>
      some (s.i32WrapI64 |>.append (i.i32WrapI64) |>.i32Add |>.i32Load8U 24)
    | "lean_array_propagate_mark", #[src, dst] =>
      some (src.drop |>.append dst)
    | _, _ => none

/-! ### Compiled Extern Runtime Functions (Emitted on Demand!) -/

/-- Build or look up a Wasm helper function for `cname` (`Decl.extern`), adding it to `m` only once when needed. -/
partial def getOrEmitExternFn (m : WasmModule) (rt : CoreRuntime) (sh : StaticHeap) (reg : ExternRegistry)
    (cname : String) : Except String (WasmModule × StaticHeap × ExternRegistry × UInt32) := Id.run do
  if let some fidx := reg.fnByCName[cname]? then
    return .ok (m, sh, reg, fidx)

  let mut m := m
  let mut sh := sh
  let mut reg := reg

  let regFn (m : WasmModule) (reg : ExternRegistry) (name : String) (ft : FuncType)
      (locals : Array ValType) (body : Buf) : WasmModule × ExternRegistry × UInt32 :=
    let (m, fidx) := addFunc m ft locals body
    (m, { fnByCName := reg.fnByCName.insert name fidx }, fidx)

  -- Ensure internal shared helpers (`$ensure_excl_array`, `$ensure_excl_sarray`, `$count_utf8_chars`, `$i64_to_int`)
  let getHelper (m : WasmModule) (sh : StaticHeap) (reg : ExternRegistry) (hname : String) :
      WasmModule × StaticHeap × ExternRegistry × UInt32 :=
    match getOrEmitExternFn m rt sh reg hname with
    | .ok res => res
    | .error _ => (m, sh, reg, rt.trapFn)

  match cname with
  /- #### Internal Shared Helpers -/
  | "__ensure_excl_array" =>
    -- `(a : i64, minCap : i32, grow : i32) -> p : i32`
    -- If `rc(a) == 1 && minCap <=u cap`: returns `wrap(a)` in place!
    -- Otherwise allocates `newCap` (if `grow != 0 && minCap >u cap` then `max(minCap, max(4, cap * 2))` else `max(sz, minCap)`),
    -- copies `sz` elements (`memory.copy` + `deallocObj` when `rc == 1`, else `inc` each + `dec(a)`), returns `newP`!
    -- Locals: `0:a(i64), 1:minCap(i32), 2:grow(i32)` | `3:p, 4:sz, 5:cap, 6:newCap, 7:newP, 8:i, 9:elem(i64)`
    let mut b := Buf.empty
    b := b.localGet 0 |>.i32WrapI64 |>.localTee 3
    b := b.i32Load 8 |>.localSet 4
    b := b.localGet 3 |>.i32Load 12 |>.localSet 5
    b := b.localGet 3 |>.i32Load 0 |>.i32Const 1 |>.i32Eq
    b := b.if_
      |>.localGet 1 |>.localGet 5 |>.i32LeU
      |>.if_ |>.localGet 3 |>.return_ |>.end_
    |>.end_
    -- Compute `newCap`
    b := b.localGet 1 |>.localGet 4 |>.i32GtU
    b := b.if_ (.val .i32) |>.localGet 1 |>.else_ |>.localGet 4 |>.end_ |>.localSet 6
    b := b.localGet 2 |>.i32Const 0 |>.i32Ne
    b := b.if_
      |>.localGet 1 |>.localGet 5 |>.i32GtU
      |>.if_
        |>.localGet 5 |>.i32Const 1 |>.i32Shl |>.localTee 8
        |>.i32Const 4 |>.i32LtU
        |>.if_ |>.i32Const 4 |>.localSet 8 |>.end_
        |>.localGet 8 |>.localGet 6 |>.i32GtU
        |>.if_ |>.localGet 8 |>.localSet 6 |>.end_
      |>.end_
    |>.end_
    -- Allocate `16 + 8 * newCap`
    b := b.localGet 6 |>.i32Const 3 |>.i32Shl |>.i32Const 16 |>.i32Add |>.localTee 8
    b := b.call rt.alloc |>.localTee 7
    b := b.i32Const 1 |>.i32Store 0
    b := b.localGet 7 |>.localGet 8 |>.i32Store16 4
    b := b.localGet 7 |>.i32Const 0 |>.i32Store8 6
    b := b.localGet 7 |>.i32Const tagArray.toUInt32 |>.i32Store8 7
    b := b.localGet 7 |>.localGet 4 |>.i32Store 8
    b := b.localGet 7 |>.localGet 6 |>.i32Store 12
    -- Copy elements
    b := b.localGet 3 |>.i32Load 0 |>.i32Const 1 |>.i32Eq
    b := b.if_
      |>.localGet 7 |>.i32Const 16 |>.i32Add
      |>.localGet 3 |>.i32Const 16 |>.i32Add
      |>.localGet 4 |>.i32Const 3 |>.i32Shl
      |>.memoryCopy
      |>.localGet 3 |>.call rt.deallocObj
    |>.else_
      |>.i32Const 0 |>.localSet 8
      |>.block_ |>.loop_
        |>.localGet 8 |>.localGet 4 |>.i32GeU |>.brIf 1
        |>.localGet 3 |>.localGet 8 |>.i32Const 3 |>.i32Shl |>.i32Add |>.i64Load 16 |>.localSet 9
        |>.localGet 9 |>.call rt.inc
        |>.localGet 7 |>.localGet 8 |>.i32Const 3 |>.i32Shl |>.i32Add |>.localGet 9 |>.i64Store 16
        |>.localGet 8 |>.i32Const 1 |>.i32Add |>.localSet 8
        |>.br 0
      |>.end_ |>.end_
      |>.localGet 0 |>.call rt.dec
    |>.end_
    b := b.localGet 7
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i32, .i32], results := #[.i32] }
      #[.i32, .i32, .i32, .i32, .i32, .i32, .i64] b
    return .ok (m', sh, reg', fidx)

  | "__count_utf8_chars" =>
    -- `(ptr : i32, byteLen : i32) -> charCount : i32` (counts bytes where `(b & 0xC0) != 0x80`)
    -- Locals: `0:ptr, 1:len` | `2:i, 3:cnt`
    let b := Buf.empty
      |>.i32Const 0 |>.localSet 2
      |>.i32Const 0 |>.localSet 3
      |>.block_ |>.loop_
        |>.localGet 2 |>.localGet 1 |>.i32GeU |>.brIf 1
        |>.localGet 0 |>.localGet 2 |>.i32Add |>.i32Load8U 0
        |>.i32Const 0xC0 |>.i32And |>.i32Const 0x80 |>.i32Ne
        |>.localGet 3 |>.i32Add |>.localSet 3
        |>.localGet 2 |>.i32Const 1 |>.i32Add |>.localSet 2
        |>.br 0
      |>.end_ |>.end_
      |>.localGet 3
    let (m', reg', fidx) := regFn m reg cname { params := #[.i32, .i32], results := #[.i32] } #[.i32, .i32] b
    return .ok (m', sh, reg', fidx)

  | "__i64_to_int" =>
    -- `(s : i64) -> tobj : i64` (small `int32` scalar if `s` in `[-2147483648, 2147483647]`, else `imps.i64ToIntBig(s)`)
    let b := Buf.empty
      |>.localGet 0 |>.i64Const 0xFFFFFFFF80000000 |>.i64GeS
      |>.if_ (.val .i64)
        |>.localGet 0 |>.i64Const 0x000000007FFFFFFF |>.i64LeS
        |>.if_ (.val .i64)
          |>.localGet 0 |>.i64Const 0xFFFFFFFF |>.i64And |>.i64Const 1 |>.i64Shl |>.i64Const 1 |>.i64Or
        |>.else_
          |>.localGet 0 |>.call rt.imports.i64ToIntBig
        |>.end_
      |>.else_
        |>.localGet 0 |>.call rt.imports.i64ToIntBig
      |>.end_
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64], results := #[.i64] } #[] b
    return .ok (m', sh, reg', fidx)

  /- #### Float NaN / Inf & UInt/USize Division & Hash -/
  | "lean_float_isnan" =>
    let b := Buf.empty |>.localGet 0 |>.localGet 0 |>.f64Ne
    let (m', reg', fidx) := regFn m reg cname { params := #[.f64], results := #[.i32] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_uint8_div" | "lean_uint16_div" | "lean_uint32_div" =>
    let b := Buf.empty |>.localGet 1 |>.i32Eqz
      |>.if_ (.val .i32) |>.i32Const 0 |>.else_ |>.localGet 0 |>.localGet 1 |>.i32DivU |>.end_
    let (m', reg', fidx) := regFn m reg cname { params := #[.i32, .i32], results := #[.i32] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_uint8_mod" | "lean_uint16_mod" | "lean_uint32_mod" =>
    let b := Buf.empty |>.localGet 1 |>.i32Eqz
      |>.if_ (.val .i32) |>.localGet 0 |>.else_ |>.localGet 0 |>.localGet 1 |>.i32RemU |>.end_
    let (m', reg', fidx) := regFn m reg cname { params := #[.i32, .i32], results := #[.i32] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_uint64_div" | "lean_usize_div" =>
    let b := Buf.empty |>.localGet 1 |>.i64Eqz
      |>.if_ (.val .i64) |>.i64Const 0 |>.else_ |>.localGet 0 |>.localGet 1 |>.i64DivU |>.end_
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i64] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_uint64_mod" | "lean_usize_mod" =>
    let b := Buf.empty |>.localGet 1 |>.i64Eqz
      |>.if_ (.val .i64) |>.localGet 0 |>.else_ |>.localGet 0 |>.localGet 1 |>.i64RemU |>.end_
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i64] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_uint64_mix_hash" =>
    -- `m = 0xc6a4a7935bd1e995; k *= m; k ^= k >> 47; k ^= m; return (h ^ k) * m`
    let mc : UInt64 := 0xC6A4A7935BD1E995
    let b := Buf.empty
      |>.localGet 1 |>.i64Const mc |>.i64Mul |>.localTee 1 |>.localGet 1
      |>.i64Const 47 |>.i64ShrU |>.i64Xor
      |>.i64Const mc |>.i64Xor
      |>.localGet 0 |>.i64Xor
      |>.i64Const mc |>.i64Mul
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i64] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_uint64_to_nat" | "lean_usize_to_nat" =>
    let b := Buf.empty
      |>.localGet 0 |>.i64Const 0x8000000000000000 |>.i64LtU
      |>.if_ (.val .i64)
        |>.localGet 0 |>.i64Const 1 |>.i64Shl |>.i64Const 1 |>.i64Or
      |>.else_
        |>.localGet 0 |>.call rt.imports.u64ToNatBig
      |>.end_
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64], results := #[.i64] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_uint8_of_nat" | "lean_uint8_of_nat_mk" =>
    let owned := cname.endsWith "_mk"
    let mut b := Buf.empty
      |>.localGet 0 |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne
      |>.if_ (.val .i32)
        |>.localGet 0 |>.i64Const 1 |>.i64ShrU |>.i32WrapI64 |>.i32Const 0xFF |>.i32And
      |>.else_
        |>.localGet 0 |>.call rt.imports.bignumToU64 |>.i32WrapI64 |>.i32Const 0xFF |>.i32And
      |>.end_
    if owned then
      b := b.localSet 1 |>.localGet 0 |>.call rt.dec |>.localGet 1
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64], results := #[.i32] } (if owned then #[.i32] else #[]) b
    return .ok (m', sh, reg', fidx)

  | "lean_uint16_of_nat" | "lean_uint16_of_nat_mk" =>
    let owned := cname.endsWith "_mk"
    let mut b := Buf.empty
      |>.localGet 0 |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne
      |>.if_ (.val .i32)
        |>.localGet 0 |>.i64Const 1 |>.i64ShrU |>.i32WrapI64 |>.i32Const 0xFFFF |>.i32And
      |>.else_
        |>.localGet 0 |>.call rt.imports.bignumToU64 |>.i32WrapI64 |>.i32Const 0xFFFF |>.i32And
      |>.end_
    if owned then
      b := b.localSet 1 |>.localGet 0 |>.call rt.dec |>.localGet 1
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64], results := #[.i32] } (if owned then #[.i32] else #[]) b
    return .ok (m', sh, reg', fidx)

  | "lean_uint32_of_nat" | "lean_uint32_of_nat_mk" =>
    let owned := cname.endsWith "_mk"
    let mut b := Buf.empty
      |>.localGet 0 |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne
      |>.if_ (.val .i32)
        |>.localGet 0 |>.i64Const 1 |>.i64ShrU |>.i32WrapI64
      |>.else_
        |>.localGet 0 |>.call rt.imports.bignumToU64 |>.i32WrapI64
      |>.end_
    if owned then
      b := b.localSet 1 |>.localGet 0 |>.call rt.dec |>.localGet 1
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64], results := #[.i32] } (if owned then #[.i32] else #[]) b
    return .ok (m', sh, reg', fidx)

  | "lean_uint64_of_nat" | "lean_uint64_of_nat_mk" | "lean_usize_of_nat" | "lean_usize_of_nat_mk" =>
    let owned := cname.endsWith "_mk"
    let mut b := Buf.empty
      |>.localGet 0 |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne
      |>.if_ (.val .i64)
        |>.localGet 0 |>.i64Const 1 |>.i64ShrU
      |>.else_
        |>.localGet 0 |>.call rt.imports.bignumToU64
      |>.end_
    if owned then
      b := b.localSet 1 |>.localGet 0 |>.call rt.dec |>.localGet 1
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64], results := #[.i64] } (if owned then #[.i64] else #[]) b
    return .ok (m', sh, reg', fidx)

  | "lean_float_of_nat" =>
    let b := Buf.empty
      |>.localGet 0 |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne
      |>.if_ (.val .f64)
        |>.localGet 0 |>.i64Const 1 |>.i64ShrU |>.f64ConvertI64U
      |>.else_
        |>.localGet 0 |>.call rt.imports.bignumToF64
      |>.end_
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64], results := #[.f64] } #[] b
    return .ok (m', sh, reg', fidx)

  /- #### ST.Ref & Thunk -/
  | "lean_st_mk_ref" =>
    let b := Buf.empty
      |>.i32Const 16 |>.call rt.alloc |>.localTee 1
      |>.i32Const 1 |>.i32Store 0
      |>.localGet 1 |>.i32Const 16 |>.i32Store16 4
      |>.localGet 1 |>.i32Const 0 |>.i32Store8 6
      |>.localGet 1 |>.i32Const tagRef.toUInt32 |>.i32Store8 7
      |>.localGet 1 |>.localGet 0 |>.i64Store 8
      |>.localGet 1 |>.i64ExtendI32U
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64], results := #[.i64] } #[.i32] b
    return .ok (m', sh, reg', fidx)

  | "lean_st_ref_get" =>
    let b := Buf.empty
      |>.localGet 0 |>.i32WrapI64 |>.i64Load 8 |>.localTee 1
      |>.call rt.inc
      |>.localGet 1
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64], results := #[.i64] } #[.i64] b
    return .ok (m', sh, reg', fidx)

  | "lean_st_ref_take" =>
    let b := Buf.empty
      |>.localGet 0 |>.i32WrapI64 |>.localTee 1 |>.i64Load 8 |>.localSet 2
      |>.localGet 1 |>.i64Const 1 |>.i64Store 8
      |>.localGet 2
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64], results := #[.i64] } #[.i32, .i64] b
    return .ok (m', sh, reg', fidx)

  | "lean_st_ref_put" =>
    let b := Buf.empty
      |>.localGet 0 |>.i32WrapI64 |>.localTee 2 |>.i64Load 8 |>.call rt.dec
      |>.localGet 2 |>.localGet 1 |>.i64Store 8
      |>.i64Const 1
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i64] } #[.i32] b
    return .ok (m', sh, reg', fidx)

  | "lean_st_ref_swap" =>
    let b := Buf.empty
      |>.localGet 0 |>.i32WrapI64 |>.localTee 2 |>.i64Load 8 |>.localSet 3
      |>.localGet 2 |>.localGet 1 |>.i64Store 8
      |>.localGet 3
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i64] } #[.i32, .i64] b
    return .ok (m', sh, reg', fidx)

  | "lean_mk_thunk" =>
    let b := Buf.empty
      |>.i32Const 24 |>.call rt.alloc |>.localTee 1
      |>.i32Const 1 |>.i32Store 0
      |>.localGet 1 |>.i32Const 24 |>.i32Store16 4
      |>.localGet 1 |>.i32Const 0 |>.i32Store8 6
      |>.localGet 1 |>.i32Const tagThunk.toUInt32 |>.i32Store8 7
      |>.localGet 1 |>.i64Const 0 |>.i64Store 8
      |>.localGet 1 |>.localGet 0 |>.i64Store 16
      |>.localGet 1 |>.i64ExtendI32U
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64], results := #[.i64] } #[.i32] b
    return .ok (m', sh, reg', fidx)

  | "lean_thunk_get_own" =>
    let b := Buf.empty
      |>.localGet 0 |>.i32WrapI64 |>.localTee 1
      |>.i64Load 8 |>.localTee 2 |>.i64Eqz
      |>.if_
        |>.localGet 1 |>.i64Load 16 |>.localSet 3
        |>.localGet 1 |>.i64Const 0 |>.i64Store 16
        |>.localGet 3 |>.i64Const 1 |>.call rt.applyFns[0]! |>.localSet 2
        |>.localGet 1 |>.i32Load 0 |>.i32Eqz
        |>.if_ |>.localGet 2 |>.call rt.markPersistent |>.end_
        |>.localGet 1 |>.localGet 2 |>.i64Store 8
      |>.end_
      |>.localGet 2 |>.call rt.inc
      |>.localGet 2
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64], results := #[.i64] } #[.i32, .i64, .i64] b
    return .ok (m', sh, reg', fidx)

  /- #### Array Operations -/
  | "lean_mk_empty_array_with_capacity" =>
    let b := Buf.empty
      |>.localGet 0 |>.i64Const 1 |>.i64ShrU |>.i32WrapI64 |>.localTee 1
      |>.i32Const 3 |>.i32Shl |>.i32Const 16 |>.i32Add |>.localTee 2
      |>.call rt.alloc |>.localTee 3
      |>.i32Const 1 |>.i32Store 0
      |>.localGet 3 |>.localGet 2 |>.i32Store16 4
      |>.localGet 3 |>.i32Const 0 |>.i32Store8 6
      |>.localGet 3 |>.i32Const tagArray.toUInt32 |>.i32Store8 7
      |>.localGet 3 |>.i32Const 0 |>.i32Store 8
      |>.localGet 3 |>.localGet 1 |>.i32Store 12
      |>.localGet 3 |>.i64ExtendI32U
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64], results := #[.i64] } #[.i32, .i32, .i32] b
    return .ok (m', sh, reg', fidx)

  | "lean_mk_array" =>
    -- `(nObj : tobj, v : tobj) -> obj` (both owned!)
    let b := Buf.empty
      |>.localGet 0 |>.i64Const 1 |>.i64ShrU |>.i32WrapI64 |>.localSet 2
      |>.localGet 0 |>.call rt.dec
      |>.localGet 2 |>.i32Const 3 |>.i32Shl |>.i32Const 16 |>.i32Add |>.localTee 3
      |>.call rt.alloc |>.localTee 4
      |>.i32Const 1 |>.i32Store 0
      |>.localGet 4 |>.localGet 3 |>.i32Store16 4
      |>.localGet 4 |>.i32Const 0 |>.i32Store8 6
      |>.localGet 4 |>.i32Const tagArray.toUInt32 |>.i32Store8 7
      |>.localGet 4 |>.localGet 2 |>.i32Store 8
      |>.localGet 4 |>.localGet 2 |>.i32Store 12
      |>.localGet 2 |>.i32Eqz
      |>.if_
        |>.localGet 1 |>.call rt.dec
      |>.else_
        |>.localGet 2 |>.i32Const 1 |>.i32GtU
        |>.if_ |>.localGet 1 |>.localGet 2 |>.i32Const 1 |>.i32Sub |>.call rt.incN |>.end_
        |>.i32Const 0 |>.localSet 5
        |>.block_ |>.loop_
          |>.localGet 5 |>.localGet 2 |>.i32GeU |>.brIf 1
          |>.localGet 4 |>.localGet 5 |>.i32Const 3 |>.i32Shl |>.i32Add |>.localGet 1 |>.i64Store 16
          |>.localGet 5 |>.i32Const 1 |>.i32Add |>.localSet 5
          |>.br 0
        |>.end_ |>.end_
      |>.end_
      |>.localGet 4 |>.i64ExtendI32U
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i64] } #[.i32, .i32, .i32, .i32] b
    return .ok (m', sh, reg', fidx)

  | "lean_array_fget" =>
    let b := Buf.empty
      |>.localGet 0 |>.i32WrapI64
      |>.localGet 1 |>.i64Const 1 |>.i64ShrU |>.i32WrapI64 |>.i32Const 3 |>.i32Shl |>.i32Add
      |>.i64Load 16 |>.localTee 2
      |>.call rt.inc |>.localGet 2
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i64] } #[.i64] b
    return .ok (m', sh, reg', fidx)

  | "lean_array_uget" =>
    let b := Buf.empty
      |>.localGet 0 |>.i32WrapI64
      |>.localGet 1 |>.i32WrapI64 |>.i32Const 3 |>.i32Shl |>.i32Add
      |>.i64Load 16 |>.localTee 2
      |>.call rt.inc |>.localGet 2
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i64] } #[.i64] b
    return .ok (m', sh, reg', fidx)

  | "lean_array_get_borrowed" | "lean_array_get" =>
    -- `(defVal : @&tobj, a : @&obj, i : @&tobj) -> tobj`
    let doInc := cname == "lean_array_get"
    let mut b := Buf.empty
      |>.localGet 0 |>.localSet 3
      |>.localGet 2 |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne
      |>.if_
        |>.localGet 2 |>.i64Const 1 |>.i64ShrU
        |>.localGet 1 |>.i32WrapI64 |>.i64Load32U 8 |>.i64LtU
        |>.if_
          |>.localGet 1 |>.i32WrapI64
          |>.localGet 2 |>.i64Const 1 |>.i64ShrU |>.i32WrapI64 |>.i32Const 3 |>.i32Shl |>.i32Add
          |>.i64Load 16 |>.localSet 3
        |>.end_
      |>.end_
    if doInc then b := b.localGet 3 |>.call rt.inc
    b := b.localGet 3
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64, .i64], results := #[.i64] } #[.i64] b
    return .ok (m', sh, reg', fidx)

  | "lean_array_push" =>
    let (m1, sh1, reg1, ensureFn) := getHelper m sh reg "__ensure_excl_array"; m := m1; sh := sh1; reg := reg1
    let b := Buf.empty
      |>.localGet 0 |>.i32WrapI64 |>.i32Load 8 |>.localSet 2
      |>.localGet 0 |>.localGet 2 |>.i32Const 1 |>.i32Add |>.i32Const 1 |>.call ensureFn |>.localTee 3
      |>.localGet 2 |>.i32Const 3 |>.i32Shl |>.i32Add |>.localGet 1 |>.i64Store 16
      |>.localGet 3 |>.localGet 2 |>.i32Const 1 |>.i32Add |>.i32Store 8
      |>.localGet 3 |>.i64ExtendI32U
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i64] } #[.i32, .i32] b
    return .ok (m', sh, reg', fidx)

  | "lean_array_pop" =>
    let (m1, sh1, reg1, ensureFn) := getHelper m sh reg "__ensure_excl_array"; m := m1; sh := sh1; reg := reg1
    let b := Buf.empty
      |>.localGet 0 |>.i32WrapI64 |>.i32Load 8 |>.localTee 1 |>.i32Eqz
      |>.if_ |>.localGet 0 |>.return_ |>.end_
      |>.localGet 0 |>.localGet 1 |>.i32Const 0 |>.call ensureFn |>.localSet 2
      |>.localGet 1 |>.i32Const 1 |>.i32Sub |>.localSet 1
      |>.localGet 2 |>.localGet 1 |>.i32Const 3 |>.i32Shl |>.i32Add |>.i64Load 16 |>.call rt.dec
      |>.localGet 2 |>.localGet 1 |>.i32Store 8
      |>.localGet 2 |>.i64ExtendI32U
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64], results := #[.i64] } #[.i32, .i32] b
    return .ok (m', sh, reg', fidx)

  | "lean_array_fset" | "lean_array_uset" =>
    let (m1, sh1, reg1, ensureFn) := getHelper m sh reg "__ensure_excl_array"; m := m1; sh := sh1; reg := reg1
    let isF := cname == "lean_array_fset"
    let mut b := Buf.empty
      |>.localGet 0 |>.localGet 0 |>.i32WrapI64 |>.i32Load 8 |>.i32Const 0 |>.call ensureFn |>.localSet 3
    if isF then
      b := b.localGet 1 |>.i64Const 1 |>.i64ShrU |>.i32WrapI64 |>.i32Const 3 |>.i32Shl
    else
      b := b.localGet 1 |>.i32WrapI64 |>.i32Const 3 |>.i32Shl
    b := b.localGet 3 |>.i32Add |>.localTee 4
      |>.i64Load 16 |>.call rt.dec
      |>.localGet 4 |>.localGet 2 |>.i64Store 16
      |>.localGet 3 |>.i64ExtendI32U
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64, .i64], results := #[.i64] } #[.i32, .i32] b
    return .ok (m', sh, reg', fidx)

  | "lean_array_set" =>
    let (m1, sh1, reg1, fsetFn) := getHelper m sh reg "lean_array_fset"; m := m1; sh := sh1; reg := reg1
    let b := Buf.empty
      |>.localGet 1 |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne
      |>.if_
        |>.localGet 1 |>.i64Const 1 |>.i64ShrU
        |>.localGet 0 |>.i32WrapI64 |>.i64Load32U 8 |>.i64LtU
        |>.if_
          |>.localGet 0 |>.localGet 1 |>.localGet 2 |>.returnCall fsetFn
        |>.end_
      |>.end_
      |>.localGet 2 |>.call rt.dec
      |>.localGet 0
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64, .i64], results := #[.i64] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_array_fswap" =>
    let (m1, sh1, reg1, ensureFn) := getHelper m sh reg "__ensure_excl_array"; m := m1; sh := sh1; reg := reg1
    let b := Buf.empty
      |>.localGet 0 |>.localGet 0 |>.i32WrapI64 |>.i32Load 8 |>.i32Const 0 |>.call ensureFn |>.localSet 3
      |>.localGet 3 |>.localGet 1 |>.i64Const 1 |>.i64ShrU |>.i32WrapI64 |>.i32Const 3 |>.i32Shl |>.i32Add |>.localTee 4
      |>.i64Load 16 |>.localSet 6
      |>.localGet 3 |>.localGet 2 |>.i64Const 1 |>.i64ShrU |>.i32WrapI64 |>.i32Const 3 |>.i32Shl |>.i32Add |>.localTee 5
      |>.i64Load 16 |>.localSet 7
      |>.localGet 4 |>.localGet 7 |>.i64Store 16
      |>.localGet 5 |>.localGet 6 |>.i64Store 16
      |>.localGet 3 |>.i64ExtendI32U
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64, .i64], results := #[.i64] } #[.i32, .i32, .i32, .i64, .i64] b
    return .ok (m', sh, reg', fidx)

  | "lean_array_mk" =>
    -- `(lst : tobj) -> obj` (consumes `lst`)
    -- Locals: `0:lst(i64)` | `1:cur(i64), 2:n(i32), 3:szBytes(i32), 4:arrP(i32), 5:i(i32), 6:hd(i64)`
    let b := Buf.empty
      |>.localGet 0 |>.localSet 1
      |>.i32Const 0 |>.localSet 2
      |>.block_ |>.loop_
        |>.localGet 1 |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne |>.brIf 1
        |>.localGet 2 |>.i32Const 1 |>.i32Add |>.localSet 2
        |>.localGet 1 |>.i32WrapI64 |>.i64Load 16 |>.localSet 1
        |>.br 0
      |>.end_ |>.end_
      |>.localGet 2 |>.i32Const 3 |>.i32Shl |>.i32Const 16 |>.i32Add |>.localTee 3
      |>.call rt.alloc |>.localTee 4
      |>.i32Const 1 |>.i32Store 0
      |>.localGet 4 |>.localGet 3 |>.i32Store16 4
      |>.localGet 4 |>.i32Const 0 |>.i32Store8 6
      |>.localGet 4 |>.i32Const tagArray.toUInt32 |>.i32Store8 7
      |>.localGet 4 |>.localGet 2 |>.i32Store 8
      |>.localGet 4 |>.localGet 2 |>.i32Store 12
      |>.localGet 0 |>.localSet 1
      |>.i32Const 0 |>.localSet 5
      |>.block_ |>.loop_
        |>.localGet 5 |>.localGet 2 |>.i32GeU |>.brIf 1
        |>.localGet 1 |>.i32WrapI64 |>.i64Load 8 |>.localSet 6
        |>.localGet 6 |>.call rt.inc
        |>.localGet 4 |>.localGet 5 |>.i32Const 3 |>.i32Shl |>.i32Add |>.localGet 6 |>.i64Store 16
        |>.localGet 1 |>.i32WrapI64 |>.i64Load 16 |>.localSet 1
        |>.localGet 5 |>.i32Const 1 |>.i32Add |>.localSet 5
        |>.br 0
      |>.end_ |>.end_
      |>.localGet 0 |>.call rt.dec
      |>.localGet 4 |>.i64ExtendI32U
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64], results := #[.i64] } #[.i64, .i32, .i32, .i32, .i32, .i64] b
    return .ok (m', sh, reg', fidx)

  | "lean_array_to_list" =>
    -- `(arr : obj) -> tobj` (consumes `arr`)
    -- Locals: `0:arr(i64)` | `1:p(i32), 2:i(i32), 3:acc(i64), 4:elem(i64), 5:consP(i32)`
    let b := Buf.empty
      |>.localGet 0 |>.i32WrapI64 |>.localTee 1 |>.i32Load 8 |>.localSet 2
      |>.i64Const 1 |>.localSet 3  -- nil = box(0) = 1
      |>.block_ |>.loop_
        |>.localGet 2 |>.i32Eqz |>.brIf 1
        |>.localGet 2 |>.i32Const 1 |>.i32Sub |>.localSet 2
        |>.localGet 1 |>.localGet 2 |>.i32Const 3 |>.i32Shl |>.i32Add |>.i64Load 16 |>.localSet 4
        |>.localGet 4 |>.call rt.inc
        |>.i32Const 1 |>.i32Const 2 |>.i32Const 16 |>.call rt.allocCtor |>.localTee 5
        |>.localGet 4 |>.i64Store 8
        |>.localGet 5 |>.localGet 3 |>.i64Store 16
        |>.localGet 5 |>.i64ExtendI32U |>.localSet 3
        |>.br 0
      |>.end_ |>.end_
      |>.localGet 0 |>.call rt.dec
      |>.localGet 3
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64], results := #[.i64] } #[.i32, .i32, .i64, .i64, .i32] b
    return .ok (m', sh, reg', fidx)

  /- #### ByteArray Operations -/
  | "lean_mk_empty_byte_array" =>
    let b := Buf.empty
      |>.localGet 0 |>.i64Const 1 |>.i64ShrU |>.i32WrapI64 |>.localTee 1
      |>.i32Const 16 |>.i32Add |>.call rt.alloc |>.localTee 2
      |>.i32Const 1 |>.i32Store 0
      |>.localGet 2 |>.i32Const 0 |>.i32Store16 4
      |>.localGet 2 |>.i32Const 0 |>.i32Store8 6
      |>.localGet 2 |>.i32Const tagByteArray.toUInt32 |>.i32Store8 7
      |>.localGet 2 |>.i32Const 0 |>.i32Store 8
      |>.localGet 2 |>.localGet 1 |>.i32Store 12
      |>.localGet 2 |>.i64ExtendI32U
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64], results := #[.i64] } #[.i32, .i32] b
    return .ok (m', sh, reg', fidx)

  | "lean_byte_array_get" =>
    let b := Buf.empty
      |>.localGet 1 |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne
      |>.if_
        |>.localGet 1 |>.i64Const 1 |>.i64ShrU
        |>.localGet 0 |>.i32WrapI64 |>.i64Load32U 8 |>.i64LtU
        |>.if_
          |>.localGet 0 |>.i32WrapI64
          |>.localGet 1 |>.i64Const 1 |>.i64ShrU |>.i32WrapI64 |>.i32Add
          |>.i32Load8U 16 |>.return_
        |>.end_
      |>.end_
      |>.i32Const 0
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i32] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_byte_array_push" =>
    -- `(ba : obj, byte : u8) -> obj`
    -- Locals: `0:ba(i64), 1:byte(i32)` | `2:p, 3:sz, 4:cap, 5:newCap, 6:newP`
    let b := Buf.empty
      |>.localGet 0 |>.i32WrapI64 |>.localTee 2
      |>.i32Load 8 |>.localSet 3
      |>.localGet 2 |>.i32Load 12 |>.localSet 4
      |>.localGet 2 |>.i32Load 0 |>.i32Const 1 |>.i32Eq
      |>.if_
        |>.localGet 3 |>.localGet 4 |>.i32LtU
        |>.if_
          |>.localGet 2 |>.localGet 3 |>.i32Add |>.localGet 1 |>.i32Store8 16
          |>.localGet 2 |>.localGet 3 |>.i32Const 1 |>.i32Add |>.i32Store 8
          |>.localGet 0 |>.return_
        |>.end_
      |>.end_
      -- Allocate grown buffer: `newCap = max(8, max(sz + 1, cap * 2))`
      |>.localGet 4 |>.i32Const 1 |>.i32Shl |>.localTee 5
      |>.i32Const 8 |>.i32LtU |>.if_ |>.i32Const 8 |>.localSet 5 |>.end_
      |>.localGet 3 |>.i32Const 1 |>.i32Add |>.localGet 5 |>.i32GtU
      |>.if_ |>.localGet 3 |>.i32Const 1 |>.i32Add |>.localSet 5 |>.end_
      |>.localGet 5 |>.i32Const 16 |>.i32Add |>.call rt.alloc |>.localTee 6
      |>.i32Const 1 |>.i32Store 0
      |>.localGet 6 |>.i32Const 0 |>.i32Store16 4
      |>.localGet 6 |>.i32Const 0 |>.i32Store8 6
      |>.localGet 6 |>.i32Const tagByteArray.toUInt32 |>.i32Store8 7
      |>.localGet 6 |>.localGet 3 |>.i32Const 1 |>.i32Add |>.i32Store 8
      |>.localGet 6 |>.localGet 5 |>.i32Store 12
      |>.localGet 6 |>.i32Const 16 |>.i32Add |>.localGet 2 |>.i32Const 16 |>.i32Add |>.localGet 3 |>.memoryCopy
      |>.localGet 6 |>.localGet 3 |>.i32Add |>.localGet 1 |>.i32Store8 16
      |>.localGet 0 |>.call rt.dec
      |>.localGet 6 |>.i64ExtendI32U
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i32], results := #[.i64] } #[.i32, .i32, .i32, .i32, .i32] b
    return .ok (m', sh, reg', fidx)

  | "lean_byte_array_set" =>
    -- `(ba : obj, i : @&tobj, byte : u8) -> obj`
    -- Locals: `0:ba(i64), 1:i(i64), 2:byte(i32)` | `3:p, 4:sz, 5:idx, 6:newP`
    let b := Buf.empty
      |>.localGet 1 |>.i64Const 1 |>.i64And |>.i64Eqz |>.if_ |>.localGet 0 |>.return_ |>.end_
      |>.localGet 0 |>.i32WrapI64 |>.localTee 3 |>.i32Load 8 |>.localSet 4
      |>.localGet 1 |>.i64Const 1 |>.i64ShrU |>.localGet 4 |>.i64ExtendI32U |>.i64GeU
      |>.if_ |>.localGet 0 |>.return_ |>.end_
      |>.localGet 1 |>.i64Const 1 |>.i64ShrU |>.i32WrapI64 |>.localSet 5
      |>.localGet 3 |>.i32Load 0 |>.i32Const 1 |>.i32Eq
      |>.if_
        |>.localGet 3 |>.localGet 5 |>.i32Add |>.localGet 2 |>.i32Store8 16
        |>.localGet 0 |>.return_
      |>.end_
      |>.localGet 4 |>.call rt.mkByteArray |>.i32WrapI64 |>.localTee 6
      |>.i32Const 16 |>.i32Add |>.localGet 3 |>.i32Const 16 |>.i32Add |>.localGet 4 |>.memoryCopy
      |>.localGet 6 |>.localGet 5 |>.i32Add |>.localGet 2 |>.i32Store8 16
      |>.localGet 0 |>.call rt.dec
      |>.localGet 6 |>.i64ExtendI32U
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64, .i32], results := #[.i64] } #[.i32, .i32, .i32, .i32] b
    return .ok (m', sh, reg', fidx)

  | "lean_byte_array_mk" =>
    -- `(arr : obj) -> obj` (consumes `Array UInt8`)
    -- Locals: `0:arr(i64)` | `1:ap, 2:sz, 3:bp, 4:i`
    let b := Buf.empty
      |>.localGet 0 |>.i32WrapI64 |>.localTee 1 |>.i32Load 8 |>.localTee 2
      |>.call rt.mkByteArray |>.i32WrapI64 |>.localSet 3
      |>.i32Const 0 |>.localSet 4
      |>.block_ |>.loop_
        |>.localGet 4 |>.localGet 2 |>.i32GeU |>.brIf 1
        |>.localGet 3 |>.localGet 4 |>.i32Add
        |>.localGet 1 |>.localGet 4 |>.i32Const 3 |>.i32Shl |>.i32Add |>.i64Load 16
        |>.i64Const 1 |>.i64ShrU |>.i32WrapI64
        |>.i32Store8 16
        |>.localGet 4 |>.i32Const 1 |>.i32Add |>.localSet 4
        |>.br 0
      |>.end_ |>.end_
      |>.localGet 0 |>.call rt.dec
      |>.localGet 3 |>.i64ExtendI32U
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64], results := #[.i64] } #[.i32, .i32, .i32, .i32] b
    return .ok (m', sh, reg', fidx)

  | "lean_byte_array_copy_slice" =>
    -- `(src : @&obj, srcOff : tobj, dst : obj, dstOff : tobj, len : tobj, exact : u8) -> obj`
    -- Locals: `0:src, 1:srcOff, 2:dst, 3:dstOff, 4:len, 5:exact(i32)`
    --         `6:sp, 7:ssz, 8:so, 9:dp, 10:dsz, 11:doff, 12:n, 13:newSz, 14:newCap, 15:newP`
    let b := Buf.empty
      |>.localGet 0 |>.i32WrapI64 |>.localTee 6 |>.i32Load 8 |>.localSet 7
      |>.localGet 1 |>.i64Const 1 |>.i64And |>.i64Eqz
      |>.if_ (.val .i32) |>.localGet 7
      |>.else_
        |>.localGet 1 |>.i64Const 1 |>.i64ShrU |>.localGet 7 |>.i64ExtendI32U |>.i64GtU
        |>.if_ (.val .i32) |>.localGet 7 |>.else_ |>.localGet 1 |>.i64Const 1 |>.i64ShrU |>.i32WrapI64 |>.end_
      |>.end_ |>.localSet 8
      |>.localGet 1 |>.call rt.dec
      -- Clamp `n = min(len, ssz - so)`
      |>.localGet 7 |>.localGet 8 |>.i32Sub |>.localSet 12
      |>.localGet 4 |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne
      |>.if_
        |>.localGet 4 |>.i64Const 1 |>.i64ShrU |>.localGet 12 |>.i64ExtendI32U |>.i64LtU
        |>.if_ |>.localGet 4 |>.i64Const 1 |>.i64ShrU |>.i32WrapI64 |>.localSet 12 |>.end_
      |>.end_
      |>.localGet 4 |>.call rt.dec
      -- Clamp `doff = min(dstOff, dsz)`
      |>.localGet 2 |>.i32WrapI64 |>.localTee 9 |>.i32Load 8 |>.localSet 10
      |>.localGet 3 |>.i64Const 1 |>.i64And |>.i64Eqz
      |>.if_ (.val .i32) |>.localGet 10
      |>.else_
        |>.localGet 3 |>.i64Const 1 |>.i64ShrU |>.localGet 10 |>.i64ExtendI32U |>.i64GtU
        |>.if_ (.val .i32) |>.localGet 10 |>.else_ |>.localGet 3 |>.i64Const 1 |>.i64ShrU |>.i32WrapI64 |>.end_
      |>.end_ |>.localSet 11
      |>.localGet 3 |>.call rt.dec
      -- `newSz = max(dsz, doff + n)`
      |>.localGet 11 |>.localGet 12 |>.i32Add |>.localTee 13
      |>.localGet 10 |>.i32LtU |>.if_ |>.localGet 10 |>.localSet 13 |>.end_
      -- Fast in-place path if `rc(dst) == 1 && newSz <=u cap(dst)`
      |>.localGet 9 |>.i32Load 0 |>.i32Const 1 |>.i32Eq
      |>.if_
        |>.localGet 13 |>.localGet 9 |>.i32Load 12 |>.i32LeU
        |>.if_
          |>.localGet 9 |>.i32Const 16 |>.i32Add |>.localGet 11 |>.i32Add
          |>.localGet 6 |>.i32Const 16 |>.i32Add |>.localGet 8 |>.i32Add
          |>.localGet 12 |>.memoryCopy
          |>.localGet 9 |>.localGet 13 |>.i32Store 8
          |>.localGet 2 |>.return_
        |>.end_
      |>.end_
      -- Allocate fresh `newCap = (exact != 0) ? newSz : max(newSz, cap * 2)`
      |>.localGet 13 |>.localSet 14
      |>.localGet 5 |>.i32Eqz
      |>.if_
        |>.localGet 9 |>.i32Load 12 |>.i32Const 1 |>.i32Shl
        |>.localGet 14 |>.i32GtU
        |>.if_ |>.localGet 9 |>.i32Load 12 |>.i32Const 1 |>.i32Shl |>.localSet 14 |>.end_
      |>.end_
      |>.localGet 14 |>.i32Const 16 |>.i32Add |>.call rt.alloc |>.localTee 15
      |>.i32Const 1 |>.i32Store 0
      |>.localGet 15 |>.i32Const 0 |>.i32Store16 4
      |>.localGet 15 |>.i32Const 0 |>.i32Store8 6
      |>.localGet 15 |>.i32Const tagByteArray.toUInt32 |>.i32Store8 7
      |>.localGet 15 |>.localGet 13 |>.i32Store 8
      |>.localGet 15 |>.localGet 14 |>.i32Store 12
      -- Copy existing `dst[0..dsz]` then overwrite `[doff .. doff+n]` from `src` (safe even when `src == dst`!)
      |>.localGet 15 |>.i32Const 16 |>.i32Add |>.localGet 9 |>.i32Const 16 |>.i32Add |>.localGet 10 |>.memoryCopy
      |>.localGet 15 |>.i32Const 16 |>.i32Add |>.localGet 11 |>.i32Add
      |>.localGet 6 |>.i32Const 16 |>.i32Add |>.localGet 8 |>.i32Add
      |>.localGet 12 |>.memoryCopy
      |>.localGet 2 |>.call rt.dec
      |>.localGet 15 |>.i64ExtendI32U
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64, .i64, .i64, .i64, .i32], results := #[.i64] }
      (Array.replicate 10 .i32) b
    return .ok (m', sh, reg', fidx)

  | "lean_sarray_dec_eq" =>
    -- `(a : @&obj, b : @&obj) -> u8`
    let b := Buf.empty
      |>.localGet 0 |>.localGet 1 |>.i64Eq |>.if_ |>.i32Const 1 |>.return_ |>.end_
      |>.localGet 0 |>.i32WrapI64 |>.localTee 2 |>.i32Load 8 |>.localSet 4
      |>.localGet 1 |>.i32WrapI64 |>.localTee 3 |>.i32Load 8 |>.localGet 4 |>.i32Ne
      |>.if_ |>.i32Const 0 |>.return_ |>.end_
      |>.i32Const 0 |>.localSet 5
      |>.block_ |>.loop_
        |>.localGet 5 |>.localGet 4 |>.i32GeU |>.brIf 1
        |>.localGet 2 |>.localGet 5 |>.i32Add |>.i32Load8U 16
        |>.localGet 3 |>.localGet 5 |>.i32Add |>.i32Load8U 16 |>.i32Ne
        |>.if_ |>.i32Const 0 |>.return_ |>.end_
        |>.localGet 5 |>.i32Const 1 |>.i32Add |>.localSet 5
        |>.br 0
      |>.end_ |>.end_
      |>.i32Const 1
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i32] } #[.i32, .i32, .i32, .i32] b
    return .ok (m', sh, reg', fidx)

  | "lean_string_validate_utf8" =>
    -- RFC 3629 UTF-8 validator over `ByteArray` (`ptr + 16`, `size` at `ptr + 8`)
    -- Locals: `0:ba(i64)` | `1:base, 2:sz, 3:i, 4:b0, 5:b1, 6:b2, 7:b3`
    let b := Buf.empty
      |>.localGet 0 |>.i32WrapI64 |>.localTee 1 |>.i32Load 8 |>.localSet 2
      |>.localGet 1 |>.i32Const 16 |>.i32Add |>.localSet 1
      |>.i32Const 0 |>.localSet 3
      |>.block_ |>.loop_
        |>.localGet 3 |>.localGet 2 |>.i32GeU |>.brIf 1
        |>.localGet 1 |>.localGet 3 |>.i32Add |>.i32Load8U 0 |>.localTee 4
        |>.i32Const 0x80 |>.i32LtU
        |>.if_
          |>.localGet 3 |>.i32Const 1 |>.i32Add |>.localSet 3
        |>.else_
          -- 2-byte: `0xC2 .. 0xDF`
          |>.localGet 4 |>.i32Const 0xC2 |>.i32GeU
          |>.if_
            |>.localGet 4 |>.i32Const 0xDF |>.i32LeU
            |>.if_
              |>.localGet 3 |>.i32Const 1 |>.i32Add |>.localGet 2 |>.i32GeU |>.if_ |>.i32Const 0 |>.return_ |>.end_
              |>.localGet 1 |>.localGet 3 |>.i32Add |>.i32Load8U 1 |>.i32Const 0xC0 |>.i32And |>.i32Const 0x80 |>.i32Ne
              |>.if_ |>.i32Const 0 |>.return_ |>.end_
              |>.localGet 3 |>.i32Const 2 |>.i32Add |>.localSet 3
            |>.else_
              -- 3-byte: `0xE0 .. 0xEF`
              |>.localGet 4 |>.i32Const 0xEF |>.i32LeU
              |>.if_
                |>.localGet 3 |>.i32Const 2 |>.i32Add |>.localGet 2 |>.i32GeU |>.if_ |>.i32Const 0 |>.return_ |>.end_
                |>.localGet 1 |>.localGet 3 |>.i32Add |>.i32Load8U 1 |>.localSet 5
                |>.localGet 1 |>.localGet 3 |>.i32Add |>.i32Load8U 2 |>.localSet 6
                |>.localGet 5 |>.i32Const 0xC0 |>.i32And |>.i32Const 0x80 |>.i32Ne |>.if_ |>.i32Const 0 |>.return_ |>.end_
                |>.localGet 6 |>.i32Const 0xC0 |>.i32And |>.i32Const 0x80 |>.i32Ne |>.if_ |>.i32Const 0 |>.return_ |>.end_
                -- Reject overlong `E0 80..9F` and surrogates `ED A0..BF`
                |>.localGet 4 |>.i32Const 0xE0 |>.i32Eq |>.if_
                  |>.localGet 5 |>.i32Const 0xA0 |>.i32LtU |>.if_ |>.i32Const 0 |>.return_ |>.end_
                |>.end_
                |>.localGet 4 |>.i32Const 0xED |>.i32Eq |>.if_
                  |>.localGet 5 |>.i32Const 0xA0 |>.i32GeU |>.if_ |>.i32Const 0 |>.return_ |>.end_
                |>.end_
                |>.localGet 3 |>.i32Const 3 |>.i32Add |>.localSet 3
              |>.else_
                -- 4-byte: `0xF0 .. 0xF4`
                |>.localGet 4 |>.i32Const 0xF4 |>.i32GtU |>.if_ |>.i32Const 0 |>.return_ |>.end_
                |>.localGet 3 |>.i32Const 3 |>.i32Add |>.localGet 2 |>.i32GeU |>.if_ |>.i32Const 0 |>.return_ |>.end_
                |>.localGet 1 |>.localGet 3 |>.i32Add |>.i32Load8U 1 |>.localSet 5
                |>.localGet 1 |>.localGet 3 |>.i32Add |>.i32Load8U 2 |>.localSet 6
                |>.localGet 1 |>.localGet 3 |>.i32Add |>.i32Load8U 3 |>.localSet 7
                |>.localGet 5 |>.i32Const 0xC0 |>.i32And |>.i32Const 0x80 |>.i32Ne |>.if_ |>.i32Const 0 |>.return_ |>.end_
                |>.localGet 6 |>.i32Const 0xC0 |>.i32And |>.i32Const 0x80 |>.i32Ne |>.if_ |>.i32Const 0 |>.return_ |>.end_
                |>.localGet 7 |>.i32Const 0xC0 |>.i32And |>.i32Const 0x80 |>.i32Ne |>.if_ |>.i32Const 0 |>.return_ |>.end_
                -- Reject overlong `F0 80..8F` and `> U+10FFFF` `F4 90..BF`
                |>.localGet 4 |>.i32Const 0xF0 |>.i32Eq |>.if_
                  |>.localGet 5 |>.i32Const 0x90 |>.i32LtU |>.if_ |>.i32Const 0 |>.return_ |>.end_
                |>.end_
                |>.localGet 4 |>.i32Const 0xF4 |>.i32Eq |>.if_
                  |>.localGet 5 |>.i32Const 0x90 |>.i32GeU |>.if_ |>.i32Const 0 |>.return_ |>.end_
                |>.end_
                |>.localGet 3 |>.i32Const 4 |>.i32Add |>.localSet 3
              |>.end_
            |>.end_
          |>.else_
            |>.i32Const 0 |>.return_
          |>.end_
        |>.end_
        |>.br 0
      |>.end_ |>.end_
      |>.i32Const 1
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64], results := #[.i32] } #[.i32, .i32, .i32, .i32, .i32, .i32, .i32] b
    return .ok (m', sh, reg', fidx)

  /- #### String Operations -/
  | "lean_string_dec_eq" =>
    let b := Buf.empty
      |>.localGet 0 |>.localGet 1 |>.i64Eq |>.if_ |>.i32Const 1 |>.return_ |>.end_
      |>.localGet 0 |>.i32WrapI64 |>.localTee 2 |>.i32Load 8 |>.localSet 4
      |>.localGet 1 |>.i32WrapI64 |>.localTee 3 |>.i32Load 8 |>.localGet 4 |>.i32Ne
      |>.if_ |>.i32Const 0 |>.return_ |>.end_
      |>.i32Const 0 |>.localSet 5
      |>.block_ |>.loop_
        |>.localGet 5 |>.localGet 4 |>.i32GeU |>.brIf 1
        |>.localGet 2 |>.localGet 5 |>.i32Add |>.i32Load8U 24
        |>.localGet 3 |>.localGet 5 |>.i32Add |>.i32Load8U 24 |>.i32Ne
        |>.if_ |>.i32Const 0 |>.return_ |>.end_
        |>.localGet 5 |>.i32Const 1 |>.i32Add |>.localSet 5
        |>.br 0
      |>.end_ |>.end_
      |>.i32Const 1
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i32] } #[.i32, .i32, .i32, .i32] b
    return .ok (m', sh, reg', fidx)

  | "lean_string_dec_lt" =>
    -- Lexicographic unsigned byte comparison
    let b := Buf.empty
      |>.localGet 0 |>.localGet 1 |>.i64Eq |>.if_ |>.i32Const 0 |>.return_ |>.end_
      |>.localGet 0 |>.i32WrapI64 |>.localTee 2 |>.i32Load 8 |>.localSet 4
      |>.localGet 1 |>.i32WrapI64 |>.localTee 3 |>.i32Load 8 |>.localSet 5
      |>.localGet 4 |>.localGet 5 |>.i32LtU
      |>.if_ (.val .i32) |>.localGet 4 |>.else_ |>.localGet 5 |>.end_ |>.localSet 6  -- minLen
      |>.i32Const 0 |>.localSet 7
      |>.block_ |>.loop_
        |>.localGet 7 |>.localGet 6 |>.i32GeU |>.brIf 1
        |>.localGet 2 |>.localGet 7 |>.i32Add |>.i32Load8U 24 |>.localSet 8
        |>.localGet 3 |>.localGet 7 |>.i32Add |>.i32Load8U 24 |>.localSet 9
        |>.localGet 8 |>.localGet 9 |>.i32Ne
        |>.if_ |>.localGet 8 |>.localGet 9 |>.i32LtU |>.return_ |>.end_
        |>.localGet 7 |>.i32Const 1 |>.i32Add |>.localSet 7
        |>.br 0
      |>.end_ |>.end_
      |>.localGet 4 |>.localGet 5 |>.i32LtU
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i32] }
      (Array.replicate 8 .i32) b
    return .ok (m', sh, reg', fidx)

  | "lean_string_compare" =>
    -- `(s1 : @&obj, s2 : @&obj) -> u8` (`0 = lt`, `1 = eq`, `2 = gt`)
    let b := Buf.empty
      |>.localGet 0 |>.localGet 1 |>.i64Eq |>.if_ |>.i32Const 1 |>.return_ |>.end_
      |>.localGet 0 |>.i32WrapI64 |>.localTee 2 |>.i32Load 8 |>.localSet 4
      |>.localGet 1 |>.i32WrapI64 |>.localTee 3 |>.i32Load 8 |>.localSet 5
      |>.localGet 4 |>.localGet 5 |>.i32LtU
      |>.if_ (.val .i32) |>.localGet 4 |>.else_ |>.localGet 5 |>.end_ |>.localSet 6
      |>.i32Const 0 |>.localSet 7
      |>.block_ |>.loop_
        |>.localGet 7 |>.localGet 6 |>.i32GeU |>.brIf 1
        |>.localGet 2 |>.localGet 7 |>.i32Add |>.i32Load8U 24 |>.localSet 8
        |>.localGet 3 |>.localGet 7 |>.i32Add |>.i32Load8U 24 |>.localSet 9
        |>.localGet 8 |>.localGet 9 |>.i32Ne
        |>.if_
          |>.localGet 8 |>.localGet 9 |>.i32LtU
          |>.if_ (.val .i32) |>.i32Const 0 |>.else_ |>.i32Const 2 |>.end_
          |>.return_
        |>.end_
        |>.localGet 7 |>.i32Const 1 |>.i32Add |>.localSet 7
        |>.br 0
      |>.end_ |>.end_
      |>.localGet 4 |>.localGet 5 |>.i32Eq
      |>.if_ (.val .i32) |>.i32Const 1
      |>.else_
        |>.localGet 4 |>.localGet 5 |>.i32LtU
        |>.if_ (.val .i32) |>.i32Const 0 |>.else_ |>.i32Const 2 |>.end_
      |>.end_
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i32] }
      (Array.replicate 8 .i32) b
    return .ok (m', sh, reg', fidx)

  | "lean_string_to_utf8" =>
    -- `(s : @&obj) -> obj` (`ByteArray` copy of `s`'s UTF-8 bytes)
    let b := Buf.empty
      |>.localGet 0 |>.i32WrapI64 |>.localTee 1 |>.i32Load 8 |>.localTee 2
      |>.call rt.mkByteArray |>.localTee 3 |>.i32WrapI64
      |>.i32Const 16 |>.i32Add
      |>.localGet 1 |>.i32Const 24 |>.i32Add
      |>.localGet 2 |>.memoryCopy
      |>.localGet 3
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64], results := #[.i64] } #[.i32, .i32, .i64] b
    return .ok (m', sh, reg', fidx)

  | "lean_string_memcmp" =>
    -- `(s1 : @&obj, s2 : @&obj, lstart : @&tobj, rstart : @&tobj, len : @&tobj) -> u8` (1 = equal!)
    let b := Buf.empty
      |>.localGet 0 |>.i32WrapI64 |>.i32Const 24 |>.i32Add
      |>.localGet 2 |>.i64Const 1 |>.i64ShrU |>.i32WrapI64 |>.i32Add |>.localSet 5
      |>.localGet 1 |>.i32WrapI64 |>.i32Const 24 |>.i32Add
      |>.localGet 3 |>.i64Const 1 |>.i64ShrU |>.i32WrapI64 |>.i32Add |>.localSet 6
      |>.localGet 4 |>.i64Const 1 |>.i64ShrU |>.i32WrapI64 |>.localSet 7
      |>.i32Const 0 |>.localSet 8
      |>.block_ |>.loop_
        |>.localGet 8 |>.localGet 7 |>.i32GeU |>.brIf 1
        |>.localGet 5 |>.localGet 8 |>.i32Add |>.i32Load8U 0
        |>.localGet 6 |>.localGet 8 |>.i32Add |>.i32Load8U 0 |>.i32Ne
        |>.if_ |>.i32Const 0 |>.return_ |>.end_
        |>.localGet 8 |>.i32Const 1 |>.i32Add |>.localSet 8
        |>.br 0
      |>.end_ |>.end_
      |>.i32Const 1
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64, .i64, .i64, .i64], results := #[.i32] }
      #[.i32, .i32, .i32, .i32] b
    return .ok (m', sh, reg', fidx)

  | "lean_string_hash" =>
    -- Exact Lean 4 MurmurHash64A (seed = 11, m = 0xc6a4a7935bd1e995, r = 47)
    -- Locals: `0:s(i64)` | `1:ptr(i32), 2:len(i32), 3:n8(i32), 4:i(i32), 5:h(i64), 6:k(i64)`
    let mc : UInt64 := 0xC6A4A7935BD1E995
    let b := Buf.empty
      |>.localGet 0 |>.i32WrapI64 |>.localTee 1 |>.i32Load 8 |>.localSet 2
      |>.localGet 1 |>.i32Const 24 |>.i32Add |>.localSet 1
      -- h = 11 ^ (len * m)
      |>.localGet 2 |>.i64ExtendI32U |>.i64Const mc |>.i64Mul |>.i64Const 11 |>.i64Xor |>.localSet 5
      -- n8 = len & -8
      |>.localGet 2 |>.i32Const 0xFFFFFFF8 |>.i32And |>.localSet 3
      |>.i32Const 0 |>.localSet 4
      |>.block_ |>.loop_
        |>.localGet 4 |>.localGet 3 |>.i32GeU |>.brIf 1
        -- unaligned `i64.load (align=0)` reads 8 little-endian bytes cleanly in Wasm!
        |>.localGet 1 |>.localGet 4 |>.i32Add |>.i64Load 0 0
        |>.i64Const mc |>.i64Mul |>.localTee 6 |>.localGet 6
        |>.i64Const 47 |>.i64ShrU |>.i64Xor |>.i64Const mc |>.i64Mul
        |>.localGet 5 |>.i64Xor |>.i64Const mc |>.i64Mul |>.localSet 5
        |>.localGet 4 |>.i32Const 8 |>.i32Add |>.localSet 4
        |>.br 0
      |>.end_ |>.end_
      -- Tail bytes `n8 .. len - 1`
      |>.localGet 2 |>.localGet 3 |>.i32GtU
      |>.if_
        |>.i64Const 0 |>.localSet 6
        |>.localGet 3 |>.localSet 4
        |>.block_ |>.loop_
          |>.localGet 4 |>.localGet 2 |>.i32GeU |>.brIf 1
          |>.localGet 1 |>.localGet 4 |>.i32Add |>.i32Load8U 0 |>.i64ExtendI32U
          |>.localGet 4 |>.localGet 3 |>.i32Sub |>.i32Const 3 |>.i32Shl |>.i64ExtendI32U |>.i64Shl
          |>.localGet 6 |>.i64Xor |>.localSet 6
          |>.localGet 4 |>.i32Const 1 |>.i32Add |>.localSet 4
          |>.br 0
        |>.end_ |>.end_
        |>.localGet 5 |>.localGet 6 |>.i64Xor |>.i64Const mc |>.i64Mul |>.localSet 5
      |>.end_
      -- Final mix: `h ^= h >> 47; h *= m; h ^= h >> 47`
      |>.localGet 5 |>.localGet 5 |>.i64Const 47 |>.i64ShrU |>.i64Xor |>.i64Const mc |>.i64Mul |>.localTee 5 |>.localGet 5
      |>.i64Const 47 |>.i64ShrU |>.i64Xor
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64], results := #[.i64] } #[.i32, .i32, .i32, .i32, .i64, .i64] b
    return .ok (m', sh, reg', fidx)

  | "lean_string_get_byte_fast" =>
    let b := Buf.empty
      |>.localGet 0 |>.i32WrapI64
      |>.localGet 1 |>.i64Const 1 |>.i64ShrU |>.i32WrapI64 |>.i32Add
      |>.i32Load8U 24 |>.localSet 2
      |>.localGet 1 |>.call rt.dec
      |>.localGet 2
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i32] } #[.i32] b
    return .ok (m', sh, reg', fidx)

  | "lean_string_utf8_at_end" =>
    let b := Buf.empty
      |>.localGet 1 |>.i64Const 1 |>.i64And |>.i64Eqz |>.if_ |>.i32Const 1 |>.return_ |>.end_
      |>.localGet 1 |>.i64Const 1 |>.i64ShrU
      |>.localGet 0 |>.i32WrapI64 |>.i64Load32U 8 |>.i64GeU
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i32] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_string_utf8_get" | "lean_string_utf8_get_fast" =>
    -- Decode UTF-8 scalar value at byte offset `i`; returns `'A'` (65) if out-of-bounds or continuation byte.
    -- Locals: `0:s(i64), 1:i(i64)` | `2:p, 3:sz, 4:idx, 5:c`
    let b := Buf.empty
      |>.localGet 1 |>.i64Const 1 |>.i64And |>.i64Eqz |>.if_ |>.i32Const 65 |>.return_ |>.end_
      |>.localGet 0 |>.i32WrapI64 |>.localTee 2 |>.i32Load 8 |>.localSet 3
      |>.localGet 1 |>.i64Const 1 |>.i64ShrU |>.localGet 3 |>.i64ExtendI32U |>.i64GeU
      |>.if_ |>.i32Const 65 |>.return_ |>.end_
      |>.localGet 1 |>.i64Const 1 |>.i64ShrU |>.i32WrapI64 |>.localSet 4
      |>.localGet 2 |>.localGet 4 |>.i32Add |>.i32Load8U 24 |>.localTee 5
      |>.i32Const 0x80 |>.i32LtU |>.if_ |>.localGet 5 |>.return_ |>.end_
      |>.localGet 5 |>.i32Const 0xC0 |>.i32And |>.i32Const 0x80 |>.i32Eq
      |>.if_ |>.i32Const 65 |>.return_ |>.end_
      |>.localGet 5 |>.i32Const 0xE0 |>.i32LtU
      |>.if_
        |>.localGet 4 |>.i32Const 1 |>.i32Add |>.localGet 3 |>.i32GeU |>.if_ |>.i32Const 65 |>.return_ |>.end_
        |>.localGet 5 |>.i32Const 0x1F |>.i32And |>.i32Const 6 |>.i32Shl
        |>.localGet 2 |>.localGet 4 |>.i32Add |>.i32Load8U 25 |>.i32Const 0x3F |>.i32And |>.i32Or |>.return_
      |>.end_
      |>.localGet 5 |>.i32Const 0xF0 |>.i32LtU
      |>.if_
        |>.localGet 4 |>.i32Const 2 |>.i32Add |>.localGet 3 |>.i32GeU |>.if_ |>.i32Const 65 |>.return_ |>.end_
        |>.localGet 5 |>.i32Const 0x0F |>.i32And |>.i32Const 12 |>.i32Shl
        |>.localGet 2 |>.localGet 4 |>.i32Add |>.i32Load8U 25 |>.i32Const 0x3F |>.i32And |>.i32Const 6 |>.i32Shl |>.i32Or
        |>.localGet 2 |>.localGet 4 |>.i32Add |>.i32Load8U 26 |>.i32Const 0x3F |>.i32And |>.i32Or |>.return_
      |>.end_
      |>.localGet 4 |>.i32Const 3 |>.i32Add |>.localGet 3 |>.i32GeU |>.if_ |>.i32Const 65 |>.return_ |>.end_
      |>.localGet 5 |>.i32Const 0x07 |>.i32And |>.i32Const 18 |>.i32Shl
      |>.localGet 2 |>.localGet 4 |>.i32Add |>.i32Load8U 25 |>.i32Const 0x3F |>.i32And |>.i32Const 12 |>.i32Shl |>.i32Or
      |>.localGet 2 |>.localGet 4 |>.i32Add |>.i32Load8U 26 |>.i32Const 0x3F |>.i32And |>.i32Const 6 |>.i32Shl |>.i32Or
      |>.localGet 2 |>.localGet 4 |>.i32Add |>.i32Load8U 27 |>.i32Const 0x3F |>.i32And |>.i32Or
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i32] } #[.i32, .i32, .i32, .i32] b
    return .ok (m', sh, reg', fidx)

  | "lean_string_utf8_next" | "lean_string_utf8_next_fast" =>
    -- Advance byte offset `i` by UTF-8 char width (`1` if out-of-bounds or continuation byte).
    -- Locals: `0:s(i64), 1:i(i64)` | `2:p, 3:sz, 4:idx(i64), 5:c, 6:step`
    let b := Buf.empty
      |>.localGet 1 |>.i64Const 1 |>.i64And |>.i64Eqz
      |>.if_ |>.i32Const 0 |>.localGet 1 |>.i64Const 3 |>.call rt.imports.bignumBinop |>.return_ |>.end_
      |>.localGet 1 |>.i64Const 1 |>.i64ShrU |>.localSet 4
      |>.localGet 0 |>.i32WrapI64 |>.localTee 2 |>.i32Load 8 |>.localSet 3
      |>.i32Const 1 |>.localSet 6
      |>.localGet 4 |>.localGet 3 |>.i64ExtendI32U |>.i64LtU
      |>.if_
        |>.localGet 2 |>.localGet 4 |>.i32WrapI64 |>.i32Add |>.i32Load8U 24 |>.localTee 5
        |>.i32Const 0x80 |>.i32GeU
        |>.if_
          |>.localGet 5 |>.i32Const 0xE0 |>.i32LtU
          |>.if_
            |>.localGet 5 |>.i32Const 0xC0 |>.i32GeU |>.if_ |>.i32Const 2 |>.localSet 6 |>.end_
          |>.else_
            |>.localGet 5 |>.i32Const 0xF0 |>.i32LtU
            |>.if_ |>.i32Const 3 |>.localSet 6 |>.else_ |>.i32Const 4 |>.localSet 6 |>.end_
          |>.end_
          -- Clamp if `idx + step > sz`: Lean falls back to `idx + 1` if truncated!
          |>.localGet 4 |>.localGet 6 |>.i64ExtendI32U |>.i64Add |>.localGet 3 |>.i64ExtendI32U |>.i64GtU
          |>.if_ |>.i32Const 1 |>.localSet 6 |>.end_
        |>.end_
      |>.end_
      |>.localGet 4 |>.localGet 6 |>.i64ExtendI32U |>.i64Add
      |>.i64Const 1 |>.i64Shl |>.i64Const 1 |>.i64Or
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i64] } #[.i32, .i32, .i64, .i32, .i32] b
    return .ok (m', sh, reg', fidx)

  | "lean_string_utf8_extract" | "lean_string_utf8_extract_fast" =>
    -- `(s : @&obj, b : @&tobj, e : @&tobj) -> obj`
    let (m1, sh1, reg1, cntFn) := getHelper m sh reg "__count_utf8_chars"; m := m1; sh := sh1; reg := reg1
    let (sh2, emptyStr) := sh.internString ""; sh := sh2
    -- Locals: `0:s, 1:b, 2:e` | `3:p, 4:sz, 5:bi, 6:ei, 7:blen, 8:clen, 9:newP`
    let b := Buf.empty
      |>.localGet 1 |>.i64Const 1 |>.i64And |>.i64Eqz |>.if_ |>.i64Const emptyStr |>.return_ |>.end_
      |>.localGet 0 |>.i32WrapI64 |>.localTee 3 |>.i32Load 8 |>.localSet 4
      |>.localGet 1 |>.i64Const 1 |>.i64ShrU |>.localGet 4 |>.i64ExtendI32U |>.i64GeU
      |>.if_ |>.i64Const emptyStr |>.return_ |>.end_
      |>.localGet 1 |>.i64Const 1 |>.i64ShrU |>.i32WrapI64 |>.localSet 5
      --Clamp `ei` to `sz`
      |>.localGet 2 |>.i64Const 1 |>.i64And |>.i64Eqz
      |>.if_ (.val .i32) |>.localGet 4
      |>.else_
        |>.localGet 2 |>.i64Const 1 |>.i64ShrU |>.localGet 4 |>.i64ExtendI32U |>.i64GtU
        |>.if_ (.val .i32) |>.localGet 4 |>.else_ |>.localGet 2 |>.i64Const 1 |>.i64ShrU |>.i32WrapI64 |>.end_
      |>.end_ |>.localSet 6
      |>.localGet 5 |>.localGet 6 |>.i32GeU |>.if_ |>.i64Const emptyStr |>.return_ |>.end_
      -- Check UTF-8 code-point boundaries at `bi` and (if `ei < sz`) `ei`!
      |>.localGet 3 |>.localGet 5 |>.i32Add |>.i32Load8U 24 |>.i32Const 0xC0 |>.i32And |>.i32Const 0x80 |>.i32Eq
      |>.if_ |>.i64Const emptyStr |>.return_ |>.end_
      |>.localGet 6 |>.localGet 4 |>.i32LtU
      |>.if_
        |>.localGet 3 |>.localGet 6 |>.i32Add |>.i32Load8U 24 |>.i32Const 0xC0 |>.i32And |>.i32Const 0x80 |>.i32Eq
        |>.if_ |>.i64Const emptyStr |>.return_ |>.end_
      |>.end_
      -- Fast full-string reuse if `bi == 0 && ei == sz`!
      |>.localGet 5 |>.i32Eqz
      |>.if_
        |>.localGet 6 |>.localGet 4 |>.i32Eq
        |>.if_ |>.localGet 0 |>.call rt.inc |>.localGet 0 |>.return_ |>.end_
      |>.end_
      |>.localGet 6 |>.localGet 5 |>.i32Sub |>.localSet 7
      |>.localGet 3 |>.i32Const 24 |>.i32Add |>.localGet 5 |>.i32Add |>.localGet 7 |>.call cntFn |>.localSet 8
      |>.localGet 7 |>.localGet 8 |>.call rt.mkString |>.localTee 0 |>.i32WrapI64 |>.localSet 9
      |>.localGet 9 |>.i32Const 24 |>.i32Add
      |>.localGet 3 |>.i32Const 24 |>.i32Add |>.localGet 5 |>.i32Add
      |>.localGet 7 |>.memoryCopy
      |>.localGet 0
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64, .i64], results := #[.i64] }
      #[.i32, .i32, .i32, .i32, .i32, .i32, .i32] b
    return .ok (m', sh, reg', fidx)

  | "lean_string_append" =>
    -- `(s1 : obj, s2 : @&obj) -> obj` (consumes `s1`, borrows `s2`; O(N) amortized growth on exclusive `s1`!)
    -- Locals: `0:s1(i64), 1:s2(i64)` | `2:p1, 3:b1, 4:c1, 5:p2, 6:b2, 7:c2, 8:newB, 9:newCap, 10:newP`
    let b := Buf.empty
      |>.localGet 1 |>.i32WrapI64 |>.localTee 5 |>.i32Load 8 |>.localTee 6 |>.i32Eqz
      |>.if_ |>.localGet 0 |>.return_ |>.end_
      |>.localGet 0 |>.i32WrapI64 |>.localTee 2 |>.i32Load 8 |>.localTee 3 |>.i32Eqz
      |>.if_ |>.localGet 0 |>.call rt.dec |>.localGet 1 |>.call rt.inc |>.localGet 1 |>.return_ |>.end_
      |>.localGet 2 |>.i32Load 16 |>.localSet 4
      |>.localGet 5 |>.i32Load 16 |>.localSet 7
      |>.localGet 3 |>.localGet 6 |>.i32Add |>.localSet 8
      -- In-place append if `rc(s1) == 1 && newB + 1 <=u cap(s1)`!
      |>.localGet 2 |>.i32Load 0 |>.i32Const 1 |>.i32Eq
      |>.if_
        |>.localGet 8 |>.i32Const 1 |>.i32Add |>.localGet 2 |>.i32Load 12 |>.i32LeU
        |>.if_
          |>.localGet 2 |>.i32Const 24 |>.i32Add |>.localGet 3 |>.i32Add
          |>.localGet 5 |>.i32Const 24 |>.i32Add
          |>.localGet 6 |>.memoryCopy
          |>.localGet 2 |>.localGet 8 |>.i32Add |>.i32Const 0 |>.i32Store8 24
          |>.localGet 2 |>.localGet 8 |>.i32Store 8
          |>.localGet 2 |>.localGet 4 |>.localGet 7 |>.i32Add |>.i32Store 16
          |>.localGet 0 |>.return_
        |>.end_
      |>.end_
      -- Allocate with doubled capacity if `rc(s1) == 1` so builders run in O(N) time!
      |>.localGet 8 |>.i32Const 1 |>.i32Add |>.localSet 9
      |>.localGet 2 |>.i32Load 0 |>.i32Const 1 |>.i32Eq
      |>.if_
        |>.localGet 2 |>.i32Load 12 |>.i32Const 1 |>.i32Shl |>.localGet 9 |>.i32GtU
        |>.if_ |>.localGet 2 |>.i32Load 12 |>.i32Const 1 |>.i32Shl |>.localSet 9 |>.end_
      |>.end_
      |>.localGet 9 |>.i32Const 24 |>.i32Add |>.call rt.alloc |>.localTee 10
      |>.i32Const 1 |>.i32Store 0
      |>.localGet 10 |>.i32Const 0 |>.i32Store16 4
      |>.localGet 10 |>.i32Const 0 |>.i32Store8 6
      |>.localGet 10 |>.i32Const tagString.toUInt32 |>.i32Store8 7
      |>.localGet 10 |>.localGet 8 |>.i32Store 8
      |>.localGet 10 |>.localGet 9 |>.i32Store 12
      |>.localGet 10 |>.localGet 4 |>.localGet 7 |>.i32Add |>.i32Store 16
      |>.localGet 10 |>.i32Const 0 |>.i32Store 20
      |>.localGet 10 |>.i32Const 24 |>.i32Add |>.localGet 2 |>.i32Const 24 |>.i32Add |>.localGet 3 |>.memoryCopy
      |>.localGet 10 |>.i32Const 24 |>.i32Add |>.localGet 3 |>.i32Add |>.localGet 5 |>.i32Const 24 |>.i32Add |>.localGet 6 |>.memoryCopy
      |>.localGet 10 |>.localGet 8 |>.i32Add |>.i32Const 0 |>.i32Store8 24
      |>.localGet 0 |>.call rt.dec
      |>.localGet 10 |>.i64ExtendI32U
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i64] }
      (Array.replicate 9 .i32) b
    return .ok (m', sh, reg', fidx)

  | "lean_string_push" =>
    -- `(s : obj, ch : u32) -> obj` (consumes `s`; O(N) amortized growth on exclusive `s`!)
    -- Locals: `0:s(i64), 1:ch(i32)` | `2:p, 3:bLen, 4:cLen, 5:w, 6:newB, 7:newCap, 8:dst`
    let b := Buf.empty
      -- Compute UTF-8 byte width `w` of `ch` (`1..4`)
      |>.localGet 1 |>.i32Const 0x80 |>.i32LtU |>.if_ (.val .i32) |>.i32Const 1
      |>.else_
        |>.localGet 1 |>.i32Const 0x800 |>.i32LtU |>.if_ (.val .i32) |>.i32Const 2
        |>.else_
          |>.localGet 1 |>.i32Const 0x10000 |>.i32LtU |>.if_ (.val .i32) |>.i32Const 3 |>.else_ |>.i32Const 4 |>.end_
        |>.end_
      |>.end_ |>.localSet 5
      |>.localGet 0 |>.i32WrapI64 |>.localTee 2 |>.i32Load 8 |>.localSet 3
      |>.localGet 2 |>.i32Load 16 |>.localSet 4
      |>.localGet 3 |>.localGet 5 |>.i32Add |>.localSet 6
      -- Check in-place on exclusive `s`
      |>.localGet 2 |>.i32Load 0 |>.i32Const 1 |>.i32Eq
      |>.if_
        |>.localGet 6 |>.i32Const 1 |>.i32Add |>.localGet 2 |>.i32Load 12 |>.i32LeU
        |>.if_
          |>.localGet 2 |>.localSet 8
        |>.else_
          |>.i32Const 0 |>.localSet 8
        |>.end_
      |>.else_
        |>.i32Const 0 |>.localSet 8
      |>.end_
      |>.localGet 8 |>.i32Eqz
      |>.if_
        |>.localGet 6 |>.i32Const 1 |>.i32Add |>.localSet 7
        |>.localGet 2 |>.i32Load 0 |>.i32Const 1 |>.i32Eq
        |>.if_
          |>.localGet 2 |>.i32Load 12 |>.i32Const 1 |>.i32Shl |>.localTee 8
          |>.i32Const 16 |>.i32LtU |>.if_ |>.i32Const 16 |>.localSet 8 |>.end_
          |>.localGet 8 |>.localGet 7 |>.i32GtU |>.if_ |>.localGet 8 |>.localSet 7 |>.end_
        |>.end_
        |>.localGet 7 |>.i32Const 24 |>.i32Add |>.call rt.alloc |>.localTee 8
        |>.i32Const 1 |>.i32Store 0
        |>.localGet 8 |>.i32Const 0 |>.i32Store16 4
        |>.localGet 8 |>.i32Const 0 |>.i32Store8 6
        |>.localGet 8 |>.i32Const tagString.toUInt32 |>.i32Store8 7
        |>.localGet 8 |>.localGet 7 |>.i32Store 12
        |>.localGet 8 |>.i32Const 0 |>.i32Store 20
        |>.localGet 8 |>.i32Const 24 |>.i32Add |>.localGet 2 |>.i32Const 24 |>.i32Add |>.localGet 3 |>.memoryCopy
        |>.localGet 0 |>.call rt.dec
      |>.end_
      |>.localGet 8 |>.localGet 6 |>.i32Store 8
      |>.localGet 8 |>.localGet 4 |>.i32Const 1 |>.i32Add |>.i32Store 16
      -- Encode UTF-8 bytes of `ch` at `dst + 24 + bLen`
      |>.localGet 5 |>.i32Const 1 |>.i32Eq
      |>.if_
        |>.localGet 8 |>.localGet 3 |>.i32Add |>.localGet 1 |>.i32Store8 24
      |>.else_
        |>.localGet 5 |>.i32Const 2 |>.i32Eq
        |>.if_
          |>.localGet 8 |>.localGet 3 |>.i32Add |>.localGet 1 |>.i32Const 6 |>.i32ShrU |>.i32Const 0xC0 |>.i32Or |>.i32Store8 24
          |>.localGet 8 |>.localGet 3 |>.i32Add |>.localGet 1 |>.i32Const 0x3F |>.i32And |>.i32Const 0x80 |>.i32Or |>.i32Store8 25
        |>.else_
          |>.localGet 5 |>.i32Const 3 |>.i32Eq
          |>.if_
            |>.localGet 8 |>.localGet 3 |>.i32Add |>.localGet 1 |>.i32Const 12 |>.i32ShrU |>.i32Const 0xE0 |>.i32Or |>.i32Store8 24
            |>.localGet 8 |>.localGet 3 |>.i32Add |>.localGet 1 |>.i32Const 6 |>.i32ShrU |>.i32Const 0x3F |>.i32And |>.i32Const 0x80 |>.i32Or |>.i32Store8 25
            |>.localGet 8 |>.localGet 3 |>.i32Add |>.localGet 1 |>.i32Const 0x3F |>.i32And |>.i32Const 0x80 |>.i32Or |>.i32Store8 26
          |>.else_
            |>.localGet 8 |>.localGet 3 |>.i32Add |>.localGet 1 |>.i32Const 18 |>.i32ShrU |>.i32Const 0xF0 |>.i32Or |>.i32Store8 24
            |>.localGet 8 |>.localGet 3 |>.i32Add |>.localGet 1 |>.i32Const 12 |>.i32ShrU |>.i32Const 0x3F |>.i32And |>.i32Const 0x80 |>.i32Or |>.i32Store8 25
            |>.localGet 8 |>.localGet 3 |>.i32Add |>.localGet 1 |>.i32Const 6 |>.i32ShrU |>.i32Const 0x3F |>.i32And |>.i32Const 0x80 |>.i32Or |>.i32Store8 26
            |>.localGet 8 |>.localGet 3 |>.i32Add |>.localGet 1 |>.i32Const 0x3F |>.i32And |>.i32Const 0x80 |>.i32Or |>.i32Store8 27
          |>.end_
        |>.end_
      |>.end_
      |>.localGet 8 |>.localGet 6 |>.i32Add |>.i32Const 0 |>.i32Store8 24
      |>.localGet 8 |>.i64ExtendI32U
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i32], results := #[.i64] }
      (Array.replicate 7 .i32) b
    return .ok (m', sh, reg', fidx)

  | "lean_string_utf8_set" =>
    -- `(s : obj, i : @&tobj, ch : u32) -> obj`: `extract(s, 0, i) ++ push("", ch) ++ extract(s, next(s, i), end)`
    let (m1, sh1, reg1, extFn)  := getHelper m sh reg "lean_string_utf8_extract"; m := m1; sh := sh1; reg := reg1
    let (m2, sh2, reg2, nextFn) := getHelper m sh reg "lean_string_utf8_next";    m := m2; sh := sh2; reg := reg2
    let (m3, sh3, reg3, pushFn) := getHelper m sh reg "lean_string_push";         m := m3; sh := sh3; reg := reg3
    let (m4, sh4, reg4, appFn)  := getHelper m sh reg "lean_string_append";       m := m4; sh := sh4; reg := reg4
    -- Locals: `0:s(i64), 1:i(i64), 2:ch(i32)` | `3:endPos(i64), 4:nxt(i64), 5:pre(i64), 6:suf(i64)`
    let b := Buf.empty
      |>.localGet 1 |>.i64Const 1 |>.i64And |>.i64Eqz |>.if_ |>.localGet 0 |>.return_ |>.end_
      |>.localGet 0 |>.i32WrapI64 |>.i64Load32U 8 |>.i64Const 1 |>.i64Shl |>.i64Const 1 |>.i64Or |>.localSet 3
      |>.localGet 1 |>.localGet 3 |>.i64GeU |>.if_ |>.localGet 0 |>.return_ |>.end_
      -- Check valid boundary at `i`
      |>.localGet 0 |>.i32WrapI64 |>.localGet 1 |>.i64Const 1 |>.i64ShrU |>.i32WrapI64 |>.i32Add |>.i32Load8U 24
      |>.i32Const 0xC0 |>.i32And |>.i32Const 0x80 |>.i32Eq
      |>.if_ |>.localGet 0 |>.return_ |>.end_
      |>.localGet 0 |>.localGet 1 |>.call nextFn |>.localSet 4
      |>.localGet 0 |>.i64Const 1 |>.localGet 1 |>.call extFn |>.localSet 5
      |>.localGet 0 |>.localGet 4 |>.localGet 3 |>.call extFn |>.localSet 6
      |>.localGet 0 |>.call rt.dec
      |>.localGet 5 |>.localGet 2 |>.call pushFn
      |>.localGet 6 |>.call appFn |>.localSet 5
      |>.localGet 6 |>.call rt.dec
      |>.localGet 5
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64, .i32], results := #[.i64] }
      #[.i64, .i64, .i64, .i64] b
    return .ok (m', sh, reg', fidx)

  | "lean_string_mk" =>
    -- `(cs : tobj) -> obj` (`String.ofList`, consumes `cs`)
    let (m1, sh1, reg1, pushFn) := getHelper m sh reg "lean_string_push"; m := m1; sh := sh1; reg := reg1
    let (sh2, emptyStr) := sh.internString ""; sh := sh2
    -- Locals: `0:cs(i64)` | `1:cur(i64), 2:acc(i64)`
    let b := Buf.empty
      |>.i64Const emptyStr |>.localSet 2
      |>.localGet 0 |>.localSet 1
      |>.block_ |>.loop_
        |>.localGet 1 |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne |>.brIf 1
        |>.localGet 2
        |>.localGet 1 |>.i32WrapI64 |>.i64Load 8 |>.i64Const 1 |>.i64ShrU |>.i32WrapI64
        |>.call pushFn |>.localSet 2
        |>.localGet 1 |>.i32WrapI64 |>.i64Load 16 |>.localSet 1
        |>.br 0
      |>.end_ |>.end_
      |>.localGet 0 |>.call rt.dec
      |>.localGet 2
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64], results := #[.i64] } #[.i64, .i64] b
    return .ok (m', sh, reg', fidx)

  | "lean_string_data" =>
    -- `(s : obj) -> tobj` (`String.toList`, consumes `s`)
    -- Build forward into a temporary array or reverse in-place! Building reversed `List` while scanning forward
    -- and reversing in-place (`m_rc == 1`!) is O(N) time and O(1) stack!
    let (m1, sh1, reg1, getFn)  := getHelper m sh reg "lean_string_utf8_get";  m := m1; sh := sh1; reg := reg1
    let (m2, sh2, reg2, nextFn) := getHelper m sh reg "lean_string_utf8_next"; m := m2; sh := sh2; reg := reg2
    -- Locals: `0:s(i64)` | `1:endPos(i64), 2:pos(i64), 3:rev(i64), 4:acc(i64), 5:p(i32), 6:nxt(i64)`
    let b := Buf.empty
      |>.localGet 0 |>.i32WrapI64 |>.i64Load32U 8 |>.i64Const 1 |>.i64Shl |>.i64Const 1 |>.i64Or |>.localSet 1
      |>.i64Const 1 |>.localSet 2  -- pos = box(0) = 1
      |>.i64Const 1 |>.localSet 3  -- rev = nil
      |>.block_ |>.loop_
        |>.localGet 2 |>.localGet 1 |>.i64GeU |>.brIf 1
        |>.localGet 0 |>.localGet 2 |>.call getFn |>.i64ExtendI32U |>.i64Const 1 |>.i64Shl |>.i64Const 1 |>.i64Or
        |>.localGet 3 |>.call rt.mkCons |>.localSet 3
        |>.localGet 0 |>.localGet 2 |>.call nextFn |>.localSet 2
        |>.br 0
      |>.end_ |>.end_
      |>.localGet 0 |>.call rt.dec
      -- Reverse `rev` in-place (every cons cell was just allocated with `m_rc == 1`!)
      |>.i64Const 1 |>.localSet 4
      |>.block_ |>.loop_
        |>.localGet 3 |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne |>.brIf 1
        |>.localGet 3 |>.i32WrapI64 |>.localTee 5 |>.i64Load 16 |>.localSet 6
        |>.localGet 5 |>.localGet 4 |>.i64Store 16
        |>.localGet 3 |>.localSet 4
        |>.localGet 6 |>.localSet 3
        |>.br 0
      |>.end_ |>.end_
      |>.localGet 4
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64], results := #[.i64] }
      #[.i64, .i64, .i64, .i64, .i32, .i64] b
    return .ok (m', sh, reg', fidx)

  | "lean_string_from_utf8_unchecked" =>
    -- `(ba : obj) -> obj` (consumes `ByteArray`)
    let (m1, sh1, reg1, cntFn) := getHelper m sh reg "__count_utf8_chars"; m := m1; sh := sh1; reg := reg1
    -- Locals: `0:ba(i64)` | `1:bp, 2:sz, 3:clen, 4:res(i64)`
    let b := Buf.empty
      |>.localGet 0 |>.i32WrapI64 |>.localTee 1 |>.i32Load 8 |>.localSet 2
      |>.localGet 1 |>.i32Const 16 |>.i32Add |>.localGet 2 |>.call cntFn |>.localSet 3
      |>.localGet 2 |>.localGet 3 |>.call rt.mkString |>.localTee 4 |>.i32WrapI64
      |>.i32Const 24 |>.i32Add |>.localGet 1 |>.i32Const 16 |>.i32Add |>.localGet 2 |>.memoryCopy
      |>.localGet 0 |>.call rt.dec
      |>.localGet 4
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64], results := #[.i64] } #[.i32, .i32, .i32, .i64] b
    return .ok (m', sh, reg', fidx)

  | "lean_string_of_usize" =>
    -- `(u : usize) -> obj` (formats unsigned 64-bit integer in decimal!)
    -- Scratch buffer of 24 bytes at `sp = alloc(24)`? Even simpler: allocate string of max 20 bytes via `mkString(len, len)`
    -- after counting digits!
    -- Locals: `0:u(i64)` | `1:tmp(i64), 2:len(i32), 3:res(i64), 4:p(i32), 5:idx(i32)`
    let b := Buf.empty
      |>.localGet 0 |>.i64Eqz
      |>.if_
        |>.i32Const 1 |>.i32Const 1 |>.call rt.mkString |>.localTee 3 |>.i32WrapI64
        |>.i32Const 48 |>.i32Store8 24
        |>.localGet 3 |>.return_
      |>.end_
      |>.localGet 0 |>.localSet 1
      |>.i32Const 0 |>.localSet 2
      |>.block_ |>.loop_
        |>.localGet 1 |>.i64Eqz |>.brIf 1
        |>.localGet 2 |>.i32Const 1 |>.i32Add |>.localSet 2
        |>.localGet 1 |>.i64Const 10 |>.i64DivU |>.localSet 1
        |>.br 0
      |>.end_ |>.end_
      |>.localGet 2 |>.localGet 2 |>.call rt.mkString |>.localTee 3 |>.i32WrapI64 |>.localSet 4
      |>.localGet 2 |>.localSet 5
      |>.localGet 0 |>.localSet 1
      |>.block_ |>.loop_
        |>.localGet 5 |>.i32Eqz |>.brIf 1
        |>.localGet 5 |>.i32Const 1 |>.i32Sub |>.localSet 5
        |>.localGet 4 |>.localGet 5 |>.i32Add
        |>.localGet 1 |>.i64Const 10 |>.i64RemU |>.i32WrapI64 |>.i32Const 48 |>.i32Add
        |>.i32Store8 24
        |>.localGet 1 |>.i64Const 10 |>.i64DivU |>.localSet 1
        |>.br 0
      |>.end_ |>.end_
      |>.localGet 3
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64], results := #[.i64] } #[.i64, .i32, .i64, .i32, .i32] b
    return .ok (m', sh, reg', fidx)

  /- #### Nat Operations (63-bit Inline Fast Paths + Host `BigInt` Slow Paths) -/
  | "lean_nat_add" =>
    let b := Buf.empty
      |>.localGet 0 |>.localGet 1 |>.i64And |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne
      |>.if_
        |>.localGet 0 |>.i64Const 1 |>.i64ShrU |>.localTee 2
        |>.localGet 1 |>.i64Const 1 |>.i64ShrU |>.i64Add |>.localTee 3
        |>.i64Const 0x8000000000000000 |>.i64LtU
        |>.if_
          |>.localGet 3 |>.localGet 2 |>.i64GeU
          |>.if_
            |>.localGet 3 |>.i64Const 1 |>.i64Shl |>.i64Const 1 |>.i64Or |>.return_
          |>.end_
        |>.end_
      |>.end_
      |>.i32Const 0 |>.localGet 0 |>.localGet 1 |>.call rt.imports.bignumBinop
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i64] } #[.i64, .i64] b
    return .ok (m', sh, reg', fidx)

  | "lean_nat_sub" =>
    let b := Buf.empty
      |>.localGet 0 |>.localGet 1 |>.i64And |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne
      |>.if_
        |>.localGet 0 |>.localGet 1 |>.i64LeU |>.if_ |>.i64Const 1 |>.return_ |>.end_
        |>.localGet 0 |>.localGet 1 |>.i64Sub |>.i64Const 1 |>.i64Or |>.return_
      |>.end_
      |>.i32Const 1 |>.localGet 0 |>.localGet 1 |>.call rt.imports.bignumBinop
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i64] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_nat_mul" =>
    let b := Buf.empty
      |>.localGet 0 |>.localGet 1 |>.i64And |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne
      |>.if_
        |>.localGet 0 |>.i64Const 1 |>.i64ShrU |>.localSet 2
        |>.localGet 1 |>.i64Const 1 |>.i64ShrU |>.localSet 3
        |>.localGet 2 |>.localGet 3 |>.i64Or |>.i64Const 0x100000000 |>.i64LtU
        |>.if_
          |>.localGet 2 |>.localGet 3 |>.i64Mul |>.localTee 4
          |>.i64Const 0x8000000000000000 |>.i64LtU
          |>.if_
            |>.localGet 4 |>.i64Const 1 |>.i64Shl |>.i64Const 1 |>.i64Or |>.return_
          |>.end_
        |>.end_
      |>.end_
      |>.i32Const 2 |>.localGet 0 |>.localGet 1 |>.call rt.imports.bignumBinop
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i64] } #[.i64, .i64, .i64] b
    return .ok (m', sh, reg', fidx)

  | "lean_nat_div" | "lean_nat_div_exact" =>
    let b := Buf.empty
      |>.localGet 0 |>.localGet 1 |>.i64And |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne
      |>.if_
        |>.localGet 1 |>.i64Const 1 |>.i64Eq |>.if_ |>.i64Const 1 |>.return_ |>.end_
        |>.localGet 0 |>.i64Const 1 |>.i64ShrU
        |>.localGet 1 |>.i64Const 1 |>.i64ShrU |>.i64DivU
        |>.i64Const 1 |>.i64Shl |>.i64Const 1 |>.i64Or |>.return_
      |>.end_
      |>.i32Const 3 |>.localGet 0 |>.localGet 1 |>.call rt.imports.bignumBinop
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i64] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_nat_mod" =>
    let b := Buf.empty
      |>.localGet 0 |>.localGet 1 |>.i64And |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne
      |>.if_
        |>.localGet 1 |>.i64Const 1 |>.i64Eq |>.if_ |>.localGet 0 |>.return_ |>.end_
        |>.localGet 0 |>.i64Const 1 |>.i64ShrU
        |>.localGet 1 |>.i64Const 1 |>.i64ShrU |>.i64RemU
        |>.i64Const 1 |>.i64Shl |>.i64Const 1 |>.i64Or |>.return_
      |>.end_
      |>.i32Const 4 |>.localGet 0 |>.localGet 1 |>.call rt.imports.bignumBinop
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i64] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_nat_pow"    =>
    let b := Buf.empty |>.i32Const 5 |>.localGet 0 |>.localGet 1 |>.call rt.imports.bignumBinop
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i64] } #[] b
    return .ok (m', sh, reg', fidx)
  | "lean_nat_gcd"    =>
    let b := Buf.empty |>.i32Const 6 |>.localGet 0 |>.localGet 1 |>.call rt.imports.bignumBinop
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i64] } #[] b
    return .ok (m', sh, reg', fidx)
  | "lean_nat_land"   =>
    let b := Buf.empty
      |>.localGet 0 |>.localGet 1 |>.i64And |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne
      |>.if_ |>.localGet 0 |>.localGet 1 |>.i64And |>.return_ |>.end_
      |>.i32Const 7 |>.localGet 0 |>.localGet 1 |>.call rt.imports.bignumBinop
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i64] } #[] b
    return .ok (m', sh, reg', fidx)
  | "lean_nat_lor"    =>
    let b := Buf.empty
      |>.localGet 0 |>.localGet 1 |>.i64And |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne
      |>.if_ |>.localGet 0 |>.localGet 1 |>.i64Or |>.return_ |>.end_
      |>.i32Const 8 |>.localGet 0 |>.localGet 1 |>.call rt.imports.bignumBinop
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i64] } #[] b
    return .ok (m', sh, reg', fidx)
  | "lean_nat_lxor"   =>
    let b := Buf.empty
      |>.localGet 0 |>.localGet 1 |>.i64And |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne
      |>.if_ |>.localGet 0 |>.localGet 1 |>.i64Xor |>.i64Const 1 |>.i64Or |>.return_ |>.end_
      |>.i32Const 9 |>.localGet 0 |>.localGet 1 |>.call rt.imports.bignumBinop
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i64] } #[] b
    return .ok (m', sh, reg', fidx)
  | "lean_nat_shiftl" =>
    let b := Buf.empty |>.i32Const 10 |>.localGet 0 |>.localGet 1 |>.call rt.imports.bignumBinop
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i64] } #[] b
    return .ok (m', sh, reg', fidx)
  | "lean_nat_shiftr" =>
    let b := Buf.empty
      |>.localGet 0 |>.localGet 1 |>.i64And |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne
      |>.if_
        |>.localGet 1 |>.i64Const 1 |>.i64ShrU |>.localTee 2 |>.i64Const 63 |>.i64GeU
        |>.if_ |>.i64Const 1 |>.return_ |>.end_
        |>.localGet 0 |>.i64Const 1 |>.i64ShrU |>.localGet 2 |>.i64ShrU
        |>.i64Const 1 |>.i64Shl |>.i64Const 1 |>.i64Or |>.return_
      |>.end_
      |>.i32Const 11 |>.localGet 0 |>.localGet 1 |>.call rt.imports.bignumBinop
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i64] } #[.i64] b
    return .ok (m', sh, reg', fidx)
  | "lean_nat_log2" =>
    let b := Buf.empty
      |>.localGet 0 |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne
      |>.if_
        |>.localGet 0 |>.i64Const 1 |>.i64ShrU |>.localTee 1 |>.i64Const 1 |>.i64LeU
        |>.if_ |>.i64Const 1 |>.return_ |>.end_
        |>.i64Const 63 |>.localGet 1 |>.i64Clz |>.i64Sub |>.i64Const 1 |>.i64Shl |>.i64Const 1 |>.i64Or |>.return_
      |>.end_
      |>.i32Const 0 |>.localGet 0 |>.call rt.imports.bignumUnop
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64], results := #[.i64] } #[.i64] b
    return .ok (m', sh, reg', fidx)

  | "lean_nat_dec_eq" =>
    let b := Buf.empty
      |>.localGet 0 |>.localGet 1 |>.i64And |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne
      |>.if_ |>.localGet 0 |>.localGet 1 |>.i64Eq |>.return_ |>.end_
      |>.localGet 0 |>.localGet 1 |>.i64Xor |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne
      |>.if_ |>.i32Const 0 |>.return_ |>.end_
      |>.i32Const 0 |>.localGet 0 |>.localGet 1 |>.call rt.imports.bignumCmp
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i32] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_nat_dec_le" =>
    let b := Buf.empty
      |>.localGet 0 |>.localGet 1 |>.i64And |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne
      |>.if_ |>.localGet 0 |>.localGet 1 |>.i64LeU |>.return_ |>.end_
      |>.localGet 0 |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne |>.if_ |>.i32Const 1 |>.return_ |>.end_
      |>.localGet 1 |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne |>.if_ |>.i32Const 0 |>.return_ |>.end_
      |>.i32Const 1 |>.localGet 0 |>.localGet 1 |>.call rt.imports.bignumCmp
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i32] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_nat_dec_lt" =>
    let b := Buf.empty
      |>.localGet 0 |>.localGet 1 |>.i64And |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne
      |>.if_ |>.localGet 0 |>.localGet 1 |>.i64LtU |>.return_ |>.end_
      |>.localGet 0 |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne |>.if_ |>.i32Const 1 |>.return_ |>.end_
      |>.localGet 1 |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne |>.if_ |>.i32Const 0 |>.return_ |>.end_
      |>.i32Const 2 |>.localGet 0 |>.localGet 1 |>.call rt.imports.bignumCmp
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i32] } #[] b
    return .ok (m', sh, reg', fidx)

  /- #### Int Operations (`int32` Scalar Fast Paths + Host `BigInt` Slow Paths) -/
  | "lean_nat_to_int" =>
    -- `(a : tobj) -> tobj` (CONSUMES `a`! If `a` is heap `mpz >= 2^63`, it is already a valid positive `Int` `mpz`!)
    let b := Buf.empty
      |>.localGet 0 |>.i64Const 1 |>.i64And |>.i64Eqz
      |>.if_ |>.localGet 0 |>.return_ |>.end_
      |>.localGet 0 |>.i64Const 1 |>.i64ShrU |>.i64Const 0x7FFFFFFF |>.i64LeU
      |>.if_ |>.localGet 0 |>.return_ |>.end_
      |>.localGet 0 |>.i64Const 1 |>.i64ShrU |>.call rt.imports.i64ToIntBig
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64], results := #[.i64] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_int_neg_succ_of_nat" =>
    -- `(a : tobj) -> tobj` (CONSUMES `a`! Computes `-(a + 1)`)
    let (m1, sh1, reg1, i2i) := getHelper m sh reg "__i64_to_int"; m := m1; sh := sh1; reg := reg1
    let b := Buf.empty
      |>.localGet 0 |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne
      |>.if_
        -- `a` is scalar `< 2^63`, so `a + 1 <= 2^63`, and `-(a + 1)` fits in signed `i64` (`>= -2^63`)!
        |>.i64Const 0 |>.localGet 0 |>.i64Const 1 |>.i64ShrU |>.i64Const 1 |>.i64Add |>.i64Sub
        |>.returnCall i2i
      |>.end_
      |>.i32Const 4 |>.localGet 0 |>.call rt.imports.bignumUnop |>.localSet 1
      |>.localGet 0 |>.call rt.dec
      |>.localGet 1
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64], results := #[.i64] } #[.i64] b
    return .ok (m', sh, reg', fidx)

  | "lean_int_neg" =>
    let (m1, sh1, reg1, i2i) := getHelper m sh reg "__i64_to_int"; m := m1; sh := sh1; reg := reg1
    let b := Buf.empty
      |>.localGet 0 |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne
      |>.if_
        |>.i64Const 0
        |>.localGet 0 |>.i64Const 1 |>.i64ShrU |>.i32WrapI64 |>.i64ExtendI32S
        |>.i64Sub |>.returnCall i2i
      |>.end_
      |>.i32Const 1 |>.localGet 0 |>.call rt.imports.bignumUnop
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64], results := #[.i64] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_nat_abs" =>
    let b := Buf.empty
      |>.localGet 0 |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne
      |>.if_
        |>.localGet 0 |>.i64Const 1 |>.i64ShrU |>.i32WrapI64 |>.i64ExtendI32S |>.localTee 1
        |>.i64Const 0 |>.i64LtS
        |>.if_ (.val .i64) |>.i64Const 0 |>.localGet 1 |>.i64Sub |>.else_ |>.localGet 1 |>.end_
        |>.i64Const 1 |>.i64Shl |>.i64Const 1 |>.i64Or |>.return_
      |>.end_
      |>.i32Const 2 |>.localGet 0 |>.call rt.imports.bignumUnop
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64], results := #[.i64] } #[.i64] b
    return .ok (m', sh, reg', fidx)

  | "lean_int_add" | "lean_int_sub" | "lean_int_mul" =>
    let (m1, sh1, reg1, i2i) := getHelper m sh reg "__i64_to_int"; m := m1; sh := sh1; reg := reg1
    let (opCode, wasmOp) := match cname with
      | "lean_int_add" => (12, Buf.i64Add)
      | "lean_int_sub" => (13, Buf.i64Sub)
      | _              => (14, Buf.i64Mul)
    let mut b := Buf.empty
      |>.localGet 0 |>.localGet 1 |>.i64And |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne
      |>.if_
        |>.localGet 0 |>.i64Const 1 |>.i64ShrU |>.i32WrapI64 |>.i64ExtendI32S
        |>.localGet 1 |>.i64Const 1 |>.i64ShrU |>.i32WrapI64 |>.i64ExtendI32S
    b := wasmOp b |>.returnCall i2i
    b := b.end_
      |>.i32ConstNat opCode |>.localGet 0 |>.localGet 1 |>.call rt.imports.bignumBinop
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i64] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_int_ediv" =>
    let (m1, sh1, reg1, i2i) := getHelper m sh reg "__i64_to_int"; m := m1; sh := sh1; reg := reg1
    -- Euclidean division on `int32` scalars promoted to `i64` (cannot overflow `i64` even at `INT32_MIN / -1`!):
    -- Locals: `0:a, 1:b` | `2:n(i64), 3:d(i64), 4:q(i64), 5:r(i64)`
    let b := Buf.empty
      |>.localGet 0 |>.localGet 1 |>.i64And |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne
      |>.if_
        |>.localGet 1 |>.i64Const 1 |>.i64Eq |>.if_ |>.i64Const 1 |>.return_ |>.end_
        |>.localGet 0 |>.i64Const 1 |>.i64ShrU |>.i32WrapI64 |>.i64ExtendI32S |>.localSet 2
        |>.localGet 1 |>.i64Const 1 |>.i64ShrU |>.i32WrapI64 |>.i64ExtendI32S |>.localSet 3
        |>.localGet 2 |>.localGet 3 |>.i64DivS |>.localSet 4
        |>.localGet 2 |>.localGet 3 |>.i64RemS |>.localTee 5 |>.i64Const 0 |>.i64LtS
        |>.if_
          |>.localGet 3 |>.i64Const 0 |>.i64GtS
          |>.if_ (.val .i64) |>.localGet 4 |>.i64Const 1 |>.i64Sub
          |>.else_ |>.localGet 4 |>.i64Const 1 |>.i64Add |>.end_
          |>.localSet 4
        |>.end_
        |>.localGet 4 |>.returnCall i2i
      |>.end_
      |>.i32Const 15 |>.localGet 0 |>.localGet 1 |>.call rt.imports.bignumBinop
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i64] } #[.i64, .i64, .i64, .i64] b
    return .ok (m', sh, reg', fidx)

  | "lean_int_emod" =>
    let (m1, sh1, reg1, i2i) := getHelper m sh reg "__i64_to_int"; m := m1; sh := sh1; reg := reg1
    let b := Buf.empty
      |>.localGet 0 |>.localGet 1 |>.i64And |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne
      |>.if_
        |>.localGet 1 |>.i64Const 1 |>.i64Eq |>.if_ |>.localGet 0 |>.return_ |>.end_
        |>.localGet 0 |>.i64Const 1 |>.i64ShrU |>.i32WrapI64 |>.i64ExtendI32S |>.localSet 2
        |>.localGet 1 |>.i64Const 1 |>.i64ShrU |>.i32WrapI64 |>.i64ExtendI32S |>.localSet 3
        |>.localGet 2 |>.localGet 3 |>.i64RemS |>.localTee 4 |>.i64Const 0 |>.i64LtS
        |>.if_
          |>.localGet 3 |>.i64Const 0 |>.i64GtS
          |>.if_ (.val .i64) |>.localGet 4 |>.localGet 3 |>.i64Add
          |>.else_ |>.localGet 4 |>.localGet 3 |>.i64Sub |>.end_
          |>.localSet 4
        |>.end_
        |>.localGet 4 |>.returnCall i2i
      |>.end_
      |>.i32Const 16 |>.localGet 0 |>.localGet 1 |>.call rt.imports.bignumBinop
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i64] } #[.i64, .i64, .i64] b
    return .ok (m', sh, reg', fidx)

  | "lean_int_div" | "lean_int_div_exact" =>
    let (m1, sh1, reg1, i2i) := getHelper m sh reg "__i64_to_int"; m := m1; sh := sh1; reg := reg1
    let b := Buf.empty
      |>.localGet 0 |>.localGet 1 |>.i64And |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne
      |>.if_
        |>.localGet 1 |>.i64Const 1 |>.i64Eq |>.if_ |>.i64Const 1 |>.return_ |>.end_
        |>.localGet 0 |>.i64Const 1 |>.i64ShrU |>.i32WrapI64 |>.i64ExtendI32S
        |>.localGet 1 |>.i64Const 1 |>.i64ShrU |>.i32WrapI64 |>.i64ExtendI32S
        |>.i64DivS |>.returnCall i2i
      |>.end_
      |>.i32Const 17 |>.localGet 0 |>.localGet 1 |>.call rt.imports.bignumBinop
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i64] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_int_dec_eq" =>
    let b := Buf.empty
      |>.localGet 0 |>.localGet 1 |>.i64And |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne
      |>.if_ |>.localGet 0 |>.localGet 1 |>.i64Eq |>.return_ |>.end_
      |>.localGet 0 |>.localGet 1 |>.i64Xor |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne
      |>.if_ |>.i32Const 0 |>.return_ |>.end_
      |>.i32Const 3 |>.localGet 0 |>.localGet 1 |>.call rt.imports.bignumCmp
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i32] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_int_dec_le" | "lean_int_dec_lt" =>
    let isLe := cname == "lean_int_dec_le"
    let mut b := Buf.empty
      |>.localGet 0 |>.localGet 1 |>.i64And |>.i64Const 1 |>.i64And |>.i64Const 0 |>.i64Ne
      |>.if_
        |>.localGet 0 |>.i64Const 1 |>.i64ShrU |>.i32WrapI64
        |>.localGet 1 |>.i64Const 1 |>.i64ShrU |>.i32WrapI64
    b := (if isLe then b.i32LeS else b.i32LtS) |>.return_ |>.end_
      |>.i32ConstNat (if isLe then 4 else 5) |>.localGet 0 |>.localGet 1 |>.call rt.imports.bignumCmp
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i32] } #[] b
    return .ok (m', sh, reg', fidx)

  /- #### IO, Filesystem & Diagnostics -/
  | "lean_dbg_trace" =>
    let b := Buf.empty
      |>.localGet 0 |>.i32WrapI64 |>.i32Const 24 |>.i32Add
      |>.localGet 0 |>.i32WrapI64 |>.i32Load 8
      |>.call rt.imports.sysDbgWrite
      |>.localGet 0 |>.call rt.dec
      |>.localGet 1 |>.i64Const 1 |>.returnCall rt.applyFns[0]!
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i64] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_panic_fn_borrowed" =>
    let b := Buf.empty
      |>.localGet 1 |>.i32WrapI64 |>.i32Const 24 |>.i32Add
      |>.localGet 1 |>.i32WrapI64 |>.i32Load 8
      |>.call rt.imports.sysDbgWrite
      |>.localGet 1 |>.call rt.dec
      |>.localGet 0 |>.call rt.inc
      |>.localGet 0
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i64] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_compacted_region_read" =>
    let (sh2, errStr) := sh.internString "no snapshots in this build"; sh := sh2
    let b := Buf.empty |>.i64Const errStr |>.call rt.ioUserErr
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i64] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_compacted_region_save" =>
    let (sh2, errStr) := sh.internString "no snapshots in this build"; sh := sh2
    let b := Buf.empty |>.localGet 4 |>.call rt.dec |>.i64Const errStr |>.call rt.ioUserErr
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64, .i64, .i64, .i64, .i32], results := #[.i64] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_io_app_path" =>
    let (sh2, appStr) := sh.internString "/ecma"; sh := sh2
    let b := Buf.empty |>.i64Const appStr |>.call rt.ioOk
    let (m', reg', fidx) := regFn m reg cname { params := #[], results := #[.i64] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_io_exit" =>
    let b := Buf.empty |>.localGet 0 |>.call rt.imports.sysExit |>.unreachable_
    let (m', reg', fidx) := regFn m reg cname { params := #[.i32], results := #[.i64] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_io_mono_ms_now" =>
    let b := Buf.empty |>.i32Const 0 |>.call rt.imports.sysTime
    let (m', reg', fidx) := regFn m reg cname { params := #[], results := #[.i64] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_io_mono_nanos_now" =>
    let b := Buf.empty |>.i32Const 1 |>.call rt.imports.sysTime
    let (m', reg', fidx) := regFn m reg cname { params := #[], results := #[.i64] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_io_get_random_bytes" =>
    let b := Buf.empty |>.localGet 0 |>.call rt.imports.sysRandBytes
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64], results := #[.i64] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_io_getenv" =>
    let b := Buf.empty
      |>.localGet 0 |>.i32WrapI64 |>.i32Const 24 |>.i32Add
      |>.localGet 0 |>.i32WrapI64 |>.i32Load 8
      |>.call rt.imports.sysGetenv
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64], results := #[.i64] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_io_prim_handle_mk" =>
    let b := Buf.empty
      |>.localGet 0 |>.i32WrapI64 |>.i32Const 24 |>.i32Add
      |>.localGet 0 |>.i32WrapI64 |>.i32Load 8
      |>.localGet 1
      |>.call rt.imports.fsOpen
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i32], results := #[.i64] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_io_prim_handle_is_tty" =>
    let b := Buf.empty |>.localGet 0 |>.i32WrapI64 |>.i32Load 8 |>.call rt.imports.fsIsTty
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64], results := #[.i32] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_io_prim_handle_flush" =>
    let b := Buf.empty |>.localGet 0 |>.i32WrapI64 |>.i32Load 8 |>.call rt.imports.fsFlush
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64], results := #[.i64] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_io_prim_handle_get_line" =>
    let b := Buf.empty |>.localGet 0 |>.i32WrapI64 |>.i32Load 8 |>.call rt.imports.fsGetLine
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64], results := #[.i64] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_io_prim_handle_read" =>
    let b := Buf.empty |>.localGet 0 |>.i32WrapI64 |>.i32Load 8 |>.localGet 1 |>.call rt.imports.fsRead
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i64] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_io_prim_handle_write" =>
    let b := Buf.empty
      |>.localGet 0 |>.i32WrapI64 |>.i32Load 8
      |>.localGet 1 |>.i32WrapI64 |>.i32Const 16 |>.i32Add
      |>.localGet 1 |>.i32WrapI64 |>.i32Load 8
      |>.call rt.imports.fsWrite
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i64] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_io_prim_handle_put_str" =>
    let b := Buf.empty
      |>.localGet 0 |>.i32WrapI64 |>.i32Load 8
      |>.localGet 1 |>.i32WrapI64 |>.i32Const 24 |>.i32Add
      |>.localGet 1 |>.i32WrapI64 |>.i32Load 8
      |>.call rt.imports.fsWrite
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i64] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_io_metadata" =>
    let b := Buf.empty
      |>.localGet 0 |>.i32WrapI64 |>.i32Const 24 |>.i32Add
      |>.localGet 0 |>.i32WrapI64 |>.i32Load 8
      |>.call rt.imports.fsMetadata
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64], results := #[.i64] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_io_read_dir" =>
    let b := Buf.empty
      |>.localGet 0
      |>.localGet 0 |>.i32WrapI64 |>.i32Const 24 |>.i32Add
      |>.localGet 0 |>.i32WrapI64 |>.i32Load 8
      |>.call rt.imports.fsReadDir
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64], results := #[.i64] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_io_create_dir" =>
    let b := Buf.empty
      |>.i32Const 0
      |>.localGet 0 |>.i32WrapI64 |>.i32Const 24 |>.i32Add
      |>.localGet 0 |>.i32WrapI64 |>.i32Load 8
      |>.i32Const 0 |>.i32Const 0
      |>.call rt.imports.fsDirOp
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64], results := #[.i64] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_io_remove_file" =>
    let b := Buf.empty
      |>.i32Const 1
      |>.localGet 0 |>.i32WrapI64 |>.i32Const 24 |>.i32Add
      |>.localGet 0 |>.i32WrapI64 |>.i32Load 8
      |>.i32Const 0 |>.i32Const 0
      |>.call rt.imports.fsDirOp
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64], results := #[.i64] } #[] b
    return .ok (m', sh, reg', fidx)

  | "lean_io_rename" =>
    let b := Buf.empty
      |>.i32Const 2
      |>.localGet 0 |>.i32WrapI64 |>.i32Const 24 |>.i32Add
      |>.localGet 0 |>.i32WrapI64 |>.i32Load 8
      |>.localGet 1 |>.i32WrapI64 |>.i32Const 24 |>.i32Add
      |>.localGet 1 |>.i32WrapI64 |>.i32Load 8
      |>.call rt.imports.fsDirOp
    let (m', reg', fidx) := regFn m reg cname { params := #[.i64, .i64], results := #[.i64] } #[] b
    return .ok (m', sh, reg', fidx)

  | _ =>
    return .error s!"wasm-emit: unsupported extern `{cname}`"

end Tools.WasmEmit
