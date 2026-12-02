module

public import Std.Data.TreeMap
public import Std.Sync.Mutex
public import Tools.Test262Runner.Posix
public import Tools.Test262Runner.Core

@[expose] public section

namespace Tools.Test262Runner.Results

open Frontmatter (trimEndWs)

def hexChar (n : Nat) : Char :=
  let d := n % 16
  if d < 10 then Char.ofNat ('0'.toNat + d) else Char.ofNat ('a'.toNat + (d - 10))

def toHex16 (h : UInt64) : String := Id.run do
  let mut chars : Array Char := Array.mkEmpty 16
  for i in [0:16] do
    let shift := ((15 - i) * 4).toUInt64
    chars := chars.push (hexChar ((h >>> shift) &&& 0xf).toNat)
  return String.ofList chars.toList

def toHex8 (w : UInt32) : String := Id.run do
  let mut chars : Array Char := Array.mkEmpty 8
  for i in [0:8] do
    let shift := ((7 - i) * 4).toUInt32
    chars := chars.push (hexChar ((w >>> shift) &&& 0xf).toNat)
  return String.ofList chars.toList

-- Pure SHA-256 (FIPS 180-4)
def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

@[inline] def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

def sha256Bytes (msg : ByteArray) : String := Id.run do
  let bitLen : UInt64 := msg.size.toUInt64 * 8
  let mut padded := msg.push 0x80
  while padded.size % 64 != 56 do
    padded := padded.push 0x00
  for i in [0:8] do
    let shift := ((7 - i) * 8).toUInt64
    padded := padded.push ((bitLen >>> shift) &&& 0xff).toUInt8

  let mut h0 : UInt32 := 0x6a09e667
  let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372
  let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f
  let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab
  let mut h7 : UInt32 := 0x5be0cd19

  let numBlocks := padded.size / 64
  for blk in [0:numBlocks] do
    let base := blk * 64
    let mut w : Array UInt32 := Array.replicate 64 0
    for i in [0:16] do
      let j := base + i * 4
      let b0 := padded[j]!.toUInt32 <<< 24
      let b1 := padded[j + 1]!.toUInt32 <<< 16
      let b2 := padded[j + 2]!.toUInt32 <<< 8
      let b3 := padded[j + 3]!.toUInt32
      w := w.set! i (b0 ||| b1 ||| b2 ||| b3)
    for i in [16:64] do
      let s0 := rotr32 w[i - 15]! 7 ^^^ rotr32 w[i - 15]! 18 ^^^ (w[i - 15]! >>> 3)
      let s1 := rotr32 w[i - 2]! 17 ^^^ rotr32 w[i - 2]! 19 ^^^ (w[i - 2]! >>> 10)
      w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)

    let mut a := h0
    let mut b := h1
    let mut c := h2
    let mut d := h3
    let mut e := h4
    let mut f := h5
    let mut g := h6
    let mut h := h7

    for i in [0:64] do
      let s1 := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let temp1 := h + s1 + ch + sha256K[i]! + w[i]!
      let s0 := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let temp2 := s0 + maj
      h := g
      g := f
      f := e
      e := d + temp1
      d := c
      c := b
      b := a
      a := temp1 + temp2

    h0 := h0 + a
    h1 := h1 + b
    h2 := h2 + c
    h3 := h3 + d
    h4 := h4 + e
    h5 := h5 + f
    h6 := h6 + g
    h7 := h7 + h

  return toHex8 h0 ++ toHex8 h1 ++ toHex8 h2 ++ toHex8 h3 ++
         toHex8 h4 ++ toHex8 h5 ++ toHex8 h6 ++ toHex8 h7

def sha256 (s : String) : String :=
  sha256Bytes s.toUTF8

-- 64-bit FNV-1a (`results.rs`'s `build_id`)
def fnv1aInit : UInt64 := 0xcbf29ce484222325

@[inline] def fnv1aBytes (init : UInt64) (bs : ByteArray) : UInt64 := Id.run do
  let mut h := init
  for i in [0:bs.size] do
    h := (h ^^^ bs[i]!.toUInt64) * 0x0100000001b3
  return h

/-- The build a run's rows are of: an FNV-1a hash of the tools' bytes, then `config`. -/
def buildId (tools : Array System.FilePath) (config : String) : IO (Except String String) := do
  let mut h : UInt64 := fnv1aInit
  let chunkSize : USize := (1 <<< 20).toUSize
  for t in tools do
    let handle ← match ← (IO.FS.Handle.mk t .read |>.toBaseIO) with
      | .ok f => pure f
      | .error e => return .error s!"{t}: {e}"
    let mut reading := true
    while reading do
      match ← (handle.read chunkSize |>.toBaseIO) with
      | .error e => return .error s!"{t}: {e}"
      | .ok buf =>
        if buf.isEmpty then
          reading := false
        else
          h := fnv1aBytes h buf
  return .ok (trimEndWs s!"{toHex16 h} {config}")

/-- A test's row: `<test>\t<bucket>\t<ms>\t<detail>\t<cost>` (`-`: no time). -/
def resultRow (test : String) (o : Outcome) : String :=
  let fmtTime := fun (v : Option UInt64) => match v with | some m => toString m | none => "-"
  let detailClean := (o.detail.replace "\t" " ").replace "\n" " "
  s!"{test}\t{o.bucket.name}\t{fmtTime o.ms}\t{detailClean}\t{fmtTime o.costMs}\n"

def parseU64? (s : String) : Option UInt64 :=
  s.toNat?.map Nat.toUInt64

/-- The rows of a results file of build `id` (later rows win; a torn last line is dropped);
`none` when the file is of no build or another. -/
def parseResults (text : String) (id : String) : Option (Std.TreeMap String Outcome) := Id.run do
  -- `split_inclusive('\n').filter(|l| l.ends_with('\n')).map(trim_end_matches('\n'))`
  -- equals all segments before a `'\n'`, i.e., `(text.splitOn "\n").dropLast`.
  let complete := (text.splitOn "\n").dropLast.toArray
  if complete.isEmpty then
    return none
  if trimEndWs complete[0]! != s!"# build {id}" then
    return none
  let mut out : Std.TreeMap String Outcome := {}
  for i in [1:complete.size] do
    let line := complete[i]!
    if line.startsWith "#" then
      continue
    let f := (line.splitOn "\t").toArray
    let some rawBucket := f[1]?
      | continue
    let some bucket := Bucket.fromName rawBucket
      | continue
    let detail := f[3]?.getD ""
    let ms := f[2]?.bind parseU64?
    let costMs := f[4]?.bind parseU64?
    out := out.insert f[0]! { bucket, detail, ms, costMs }
  return some out

/-- The results file a run appends its rows to. -/
structure ResultsLog where
  path : System.FilePath
  id : String
  file : Std.Mutex IO.FS.Handle

namespace ResultsLog

def render (log : ResultsLog) (results : Std.TreeMap String Outcome) : String := Id.run do
  let mut s := s!"# build {log.id}\n"
  for (t, o) in results do
    s := s ++ resultRow t o
  return s

/-- Replace the file by `results`, one row per test, sorted. -/
def finish (log : ResultsLog) (results : Std.TreeMap String Outcome) : IO (Except String Unit) := do
  let tmp := log.path.withExtension "tmp"
  if let .error e ← (IO.FS.writeFile tmp (log.render results) |>.toBaseIO) then
    return .error s!"{tmp}: {e}"
  if let .error e ← (IO.FS.rename tmp log.path |>.toBaseIO) then
    return .error s!"{log.path}: {e}"
  match ← (IO.FS.Handle.mk log.path .append |>.toBaseIO) with
  | .error e => return .error s!"{log.path}: {e}"
  | .ok newHandle =>
    log.file.atomically do
      set newHandle
    return .ok ()

/-- Open `path` for build `id`: the rows it already has for that build (a resume),
rewritten without a torn last line; any other file's rows are dropped. -/
def openLog (path : System.FilePath) (id : String) : IO (Except String (ResultsLog × Std.TreeMap String Outcome)) := do
  let kept ← match ← (IO.FS.readFile path |>.toBaseIO) with
    | .ok text => pure ((parseResults text id).getD {})
    | .error _ => pure {}
  let handle ← match ← (IO.FS.Handle.mk path .append |>.toBaseIO) with
    | .ok h => pure h
    | .error e => return .error s!"{path}: {e}"
  let mu ← Std.Mutex.new handle
  let log : ResultsLog := { path, id, file := mu }
  match ← log.finish kept with
  | .error e => return .error e
  | .ok () => return .ok (log, kept)

def writeRaw (log : ResultsLog) (text : String) : IO (Except String Unit) := do
  log.file.atomically do
    let h ← get
    match ← ((do h.putStr text; h.flush) |>.toBaseIO) with
    | .ok () => return .ok ()
    | .error e => return .error s!"{log.path}: {e}"

/-- Append a completed test's row (one write, flushed); none once the run is stopping. -/
def append (log : ResultsLog) (test : String) (o : Outcome) : IO (Except String Unit) := do
  if ← Posix.stopping then
    return .ok ()
  log.writeRaw (resultRow test o)

end ResultsLog

end Tools.Test262Runner.Results
