/-
  Tools.WasmEmit.Main:
  Command-line driver for `wasm-emit`, compiling any built Lean module closure directly from `.olean`
  `Lean.IR.Decl`s to a standard `wasm32` `.wasm` binary + thin vanilla JS host `.mjs` module.

  Usage:
    wasm-emit [--root Debugger.Main] -o build/web/ecma-dbg-web.wasm [--mjs PATH | --no-mjs]
              [--search DIR]... [--initial-mb 64] [--max-mb 4096]
-/
import Lean
import Tools.WasmEmit.StaticHeap
import Tools.WasmEmit.EmitFn
import Tools.WasmEmit.JsHost

open Lean Tools.WasmEmit

private structure CliOpts where
  rootMod   : String := "Debugger.Main"
  outWasm   : Option System.FilePath := none
  outMjs    : Option System.FilePath := none
  emitMjs   : Bool := true
  searchDirs: Array System.FilePath := #[".lake/build/lib/lean"]
  initialMb : Nat := 64
  maxMb     : Nat := 4096

private def parseName (s : String) : Name :=
  (s.splitOn ".").foldl Name.str .anonymous

private partial def parseArgs (args : List String) (o : CliOpts) : Except String CliOpts := do
  match args with
  | [] =>
    if o.outWasm.isNone then
      throw "usage: wasm-emit [--root MODULE] -o OUT.wasm [--mjs OUT.mjs | --no-mjs] [--search DIR]... [--initial-mb N] [--max-mb N]"
    return o
  | "--root" :: m :: rest =>
    parseArgs rest { o with rootMod := m }
  | "-o" :: p :: rest | "--out" :: p :: rest =>
    parseArgs rest { o with outWasm := some ⟨p⟩ }
  | "--mjs" :: p :: rest =>
    parseArgs rest { o with outMjs := some ⟨p⟩, emitMjs := true }
  | "--no-mjs" :: rest =>
    parseArgs rest { o with emitMjs := false }
  | "--search" :: d :: rest =>
    parseArgs rest { o with searchDirs := o.searchDirs.push ⟨d⟩ }
  | "--initial-mb" :: n :: rest =>
    let some v := n.toNat? | throw s!"wasm-emit: invalid --initial-mb `{n}`"
    parseArgs rest { o with initialMb := v }
  | "--max-mb" :: n :: rest =>
    let some v := n.toNat? | throw s!"wasm-emit: invalid --max-mb `{n}`"
    parseArgs rest { o with maxMb := v }
  | "--help" :: _ | "-h" :: _ =>
    throw "usage: wasm-emit [--root MODULE] -o OUT.wasm [--mjs OUT.mjs | --no-mjs] [--search DIR]... [--initial-mb N] [--max-mb N]"
  | flag :: _ =>
    throw s!"wasm-emit: unknown argument `{flag}`"

unsafe def main (args : List String) : IO UInt32 := do
  let opts ← match parseArgs args {} with
    | .ok o => pure o
    | .error msg =>
      IO.eprintln msg
      return 2

  let outWasm := opts.outWasm.get!
  let t0 ← IO.monoMsNow

  enableInitializersExecution
  initSearchPath (← findSysroot) opts.searchDirs.toList
  let rootName := parseName opts.rootMod

  let env ← try
    importModules #[{ module := rootName, importAll := true }] {} (loadExts := true)
  catch e =>
    IO.eprintln s!"wasm-emit: failed to import `{opts.rootMod}`: {e}"
    return 1

  let prog ← match StaticHeap.collectAndBake env rootName with
    | .ok p => pure p
    | .error err =>
      IO.eprintln err
      return 1

  let minPages : UInt32 := UInt32.ofNat (opts.initialMb * 16)
  let maxPages : UInt32 := UInt32.ofNat (min 65536 (opts.maxMb * 16))

  let wasmBytes ← match compileProgram env prog minPages maxPages with
    | .ok bs => pure bs
    | .error err =>
      IO.eprintln err
      return 1

  if let some parent := outWasm.parent then
    IO.FS.createDirAll parent
  IO.FS.writeBinFile outWasm wasmBytes

  if opts.emitMjs then
    let mjsPath := opts.outMjs.getD (outWasm.withExtension "mjs")
    if let some parent := mjsPath.parent then
      IO.FS.createDirAll parent
    let wasmFileName := outWasm.fileName.getD "module.wasm"
    IO.FS.writeFile mjsPath (jsHostSource wasmFileName)

  let elapsed := (← IO.monoMsNow) - t0
  let baked := prog.staticHeap.constCache.fold (fun acc _ v => if v.isSome then acc + 1 else acc) 0
  IO.println s!"{outWasm}: {wasmBytes.size} B wasm ({baked} static consts, {prog.fdecls.size} fdecls) in {elapsed} ms"
  return 0
