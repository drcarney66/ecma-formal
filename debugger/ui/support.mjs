// What the debugger's WebAssembly build needs of a browser, checked before it is loaded. The build
// (`wasm-emit`, wasm32 + native JS BigInt) uses WebAssembly tail calls (`return_call` / `return_call_indirect`)
// and bulk memory operations (`memory.copy` / `memory.fill`); it runs in a module Worker, which reads the
// page's requests from a SharedArrayBuffer and waits on it with Atomics.wait, and a SharedArrayBuffer needs
// the page cross-origin isolated. It uses no WebAssembly threads, exceptions, or 64-bit memory. Each check
// is a small module WebAssembly.validate accepts only with that feature.

const WASM = [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];
// A function `() -> ()` whose body is `return_call 0; end` (Wasm tail-call opcode 0x12).
const TAIL_CALL = new Uint8Array([...WASM, 0x01, 0x04, 0x01, 0x60, 0x00, 0x00, 0x03, 0x02, 0x01, 0x00,
  0x0a, 0x06, 0x01, 0x04, 0x00, 0x12, 0x00, 0x0b]);
// A memory and a function whose body is `i32.const 0; i32.const 0; i32.const 0; memory.fill`.
const BULK = new Uint8Array([...WASM, 0x01, 0x04, 0x01, 0x60, 0x00, 0x00, 0x03, 0x02, 0x01, 0x00,
  0x05, 0x03, 0x01, 0x00, 0x01, 0x0a, 0x0d, 0x01, 0x0b, 0x00, 0x41, 0x00, 0x41, 0x00, 0x41, 0x00, 0xfc, 0x0b, 0x00, 0x0b]);

function validates(W, bytes) {
  try {
    return W.validate(bytes);
  } catch {
    return false;
  }
}

// What the WebAssembly build needs and `g` (the page's global object) lacks, as phrases; none: [].
// Cross-origin isolation is not among them: the page may still get it from coi-serviceworker.js.
export function missing(g = globalThis) {
  const out = [];
  if (typeof g.WebAssembly?.validate !== "function") return ["WebAssembly"];
  if (!validates(g.WebAssembly, TAIL_CALL)) out.push("WebAssembly tail calls");
  if (!validates(g.WebAssembly, BULK)) out.push("WebAssembly's bulk memory operations");
  if (typeof g.Worker !== "function") out.push("Web Workers");
  if (typeof g.SharedArrayBuffer !== "function" && !g.isSecureContext) out.push("a secure context (https or localhost)");
  if (typeof g.Atomics?.wait !== "function") out.push("Atomics.wait");
  return out;
}

// The browsers whose releases have all of it.
export const BROWSERS = "Chrome or Edge 112+, Firefox 121+, or Safari 16.4+";

// For the tests: the modules, to check that each one fails without its feature.
export const MODULES = { TAIL_CALL, BULK };
