# Working in this repository

- Every tool comes from the flake's dev shell; run commands in a profile of it, never a plain
  `nix develop` and never a tool from outside it:
  `nix develop ~/.local/state/ecma-formal/devshell -c <command>` (headless browsers for browser tests:
  `~/.local/state/ecma-formal/devshell-wasm`, made from `.#wasm`). A missing tool is added to
  `flake.nix`, then the profile is made again (README.md).
- Lean builds with Lake (`lake build`, `lake build <exe>`).
- Every `Gen/` directory under `lean/` is generated (`lean/Ecma/Gen` and `lean/Ecma/Grammar/Gen`:
  `scripts/generate.py` via `lean/SpecTec` from `spec/spectec/`; `lean/Unicode/Gen`:
  `scripts/unicode_*.py`; `lean/Ecma/Unicode/Gen`: `scripts/ecma_unicode_properties.py`): regenerate
  (README.md), do not edit.
- Four core libraries: `Unicode`, `Ecma` (the specification, no concrete model), `Engine` (the one concrete
  model), `Debugger` — plus `SpecTec` (`lean/SpecTec`: `spectec` and `spectec-html`, no `Ecma` imports) and
  one-off tool executables under `lean/Tools/{SpecPrint,Typecheck,Test262Runner,WasmEmit}` (`ecma-print`,
  `ecma-typecheck`, `test262-runner`, `wasm-emit`). `Ecma` imports nothing from `Engine`, `Debugger`, `SpecTec`, or `Tools`.
