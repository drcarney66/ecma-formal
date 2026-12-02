#!/usr/bin/env python3
"""A Lean program as a wasm32 module, emitted directly from Lake's `.olean` IR (`wasm-emit`).

    build_wasm.py [--name ecma-dbg-web] [--root Debugger.Main] [--exe ecma-dbg] [--out build/web]

It runs no Lean build: `lake build wasm-emit EXE` must have built `wasm-emit` and each module's `.olean`
(`.lake/build/lib/lean`) already, and the build stops if a module of ROOT's import closure is missing or
Lake's trace records another source than the one there now (`--stale-ok` goes on with a warning).
`wasm-emit` writes `OUT/NAME.wasm` and `OUT/NAME.mjs` (a self-contained ES module host for a browser or
node Worker in `tools/dbg/engine-worker.mjs`, or direct node CLI execution via `scripts/wasm_run.mjs`).
"""

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "lean"
IR = ROOT / ".lake/build/ir"
LIB = ROOT / ".lake/build/lib/lean"
BIN = ROOT / ".lake/build/bin"
IMPORT = re.compile(
    r"^(?:public\s+|private\s+)?import\s+(?:all\s+)?((?:Ecma|Engine|Debugger|Unicode|SpecTec|Tools)\.[\w.']+)",
    re.MULTILINE,
)


def closure(root: str) -> list[str]:
    """ROOT's import closure among this package's modules."""
    seen: set[str] = set()
    todo = [root]
    while todo:
        m = todo.pop()
        if m in seen:
            continue
        seen.add(m)
        todo += IMPORT.findall((SRC / (m.replace(".", "/") + ".lean")).read_text())
    return sorted(seen)


# Lake's hash of a text file (Lake's `Hash.ofText`: Lean's string hash, MurmurHash64A with seed 11, of the text
# with CRLF as LF, mixed into `Hash.nil`), which a module's .trace records for its source.
_M, _MASK = 0xC6A4A7935BD1E995, (1 << 64) - 1


def _murmur(b: bytes, seed: int = 11) -> int:
    h = (seed ^ (len(b) * _M)) & _MASK
    n = len(b) // 8 * 8
    for i in range(0, n, 8):
        k = (int.from_bytes(b[i : i + 8], "little") * _M) & _MASK
        k ^= k >> 47
        h = ((h ^ ((k * _M) & _MASK)) * _M) & _MASK
    if len(b) > n:
        for j, x in enumerate(b[n:]):
            h ^= x << (8 * j)
        h = (h * _M) & _MASK
    h ^= h >> 47
    h = (h * _M) & _MASK
    return h ^ (h >> 47)


def lake_text_hash(path: Path) -> str:
    k = (_murmur(path.read_bytes().replace(b"\r\n", b"\n")) * _M) & _MASK
    k = (k ^ (k >> 47)) ^ _M
    return f"{((1723 ^ k) * _M) & _MASK:016x}"


def stale_modules(mods: list[str]) -> list[str]:
    """The modules Lake has not built from their source as it is now: no `.olean` (`.lake/build/lib/lean`), or a
    trace (`M.trace`) whose source hash does not match the current source."""
    out = []
    for m in mods:
        rel = m.replace(".", "/")
        olean, src, trace = LIB / (rel + ".olean"), SRC / (rel + ".lean"), LIB / (rel + ".trace")
        try:
            t = json.loads(trace.read_text())
            hashes = {k: v for k, v in t["inputs"] if isinstance(k, str) and isinstance(v, str)}
            ok = hashes.get(str(src)) == lake_text_hash(src)
        except (OSError, KeyError, ValueError, TypeError):
            ok = False
        if not ok or not olean.exists():
            out.append(m)
    return out


def exe_current(exe: Path, root: str, extra: list[Path] = ()) -> bool:
    """Whether EXE exists, every module in ROOT's closure is built from its current source, and EXE is no older
    than its modules' `.olean`s (and any EXTRA inputs)."""
    if not exe.is_file():
        return False
    mods = closure(root)
    if stale_modules(mods):
        return False
    files = [LIB / (m.replace(".", "/") + ".olean") for m in mods] + [p for p in extra if p.exists()]
    return exe.stat().st_mtime >= max(p.stat().st_mtime for p in files)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--name", default="ecma-dbg-web")
    ap.add_argument("--root", default="Debugger.Main")
    ap.add_argument("--exe", default="ecma-dbg", help="the Lake target whose build produced the closure's .oleans")
    ap.add_argument("--stale-ok", action="store_true", help="build from .oleans of another source with a warning")
    ap.add_argument("--node", action="store_true", help="accepted for compatibility (the emitted .mjs runs in node too)")
    ap.add_argument("--out", type=Path, default=ROOT / "build/web")
    ap.add_argument("--jobs", type=int, default=1, help="accepted for compatibility (wasm-emit runs in ~1.5s)")
    a = ap.parse_args()

    emitter = BIN / "wasm-emit"
    if not emitter.is_file():
        sys.exit("build_wasm.py: no .lake/build/bin/wasm-emit: run `lake build wasm-emit` first")

    mods = closure(a.root)
    stale = stale_modules(mods)
    if stale:
        msg = (
            f"build_wasm.py: the Lean build's .olean is missing or of another source for {len(stale)} of "
            f"{len(mods)} modules ({', '.join(stale[:5])}{', ...' if len(stale) > 5 else ''}): "
            f"run `lake build {a.exe}` first"
        )
        if not a.stale_ok:
            sys.exit(msg)
        print(f"warning: {msg}; building from it anyway (--stale-ok)", file=sys.stderr)

    a.out.mkdir(parents=True, exist_ok=True)
    out_wasm = a.out / f"{a.name}.wasm"
    out_mjs = a.out / f"{a.name}.mjs"
    subprocess.run([str(emitter), "--root", a.root, "-o", str(out_wasm), "--mjs", str(out_mjs)], cwd=ROOT, check=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
