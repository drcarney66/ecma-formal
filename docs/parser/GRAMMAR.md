# ECMA-262's grammars as Lean data

The parser that reads this data: [README.md](README.md).

The six grammars of ECMA-262 (numeric string, lexical, syntactic with its supplemental grammars, RegExp, Annex B, and JSON) live in `spec/spectec/01..07-grammar-*.spectec` and are emitted into `Ecma.Grammar` (`lean/Ecma/Grammar/Gen/`, namespace `Grammar`) alongside `tests/parser/grammar_index.txt` by `lean/Tools/SpecTec` (`spectec emit`). Two automated bijections check them byte for byte:

1. **`spec.html` ↔ SpecTec (`scripts/html_bijection.py`, `lean/Tools/SpecTecHtml`):** `spectec-html check` renders every SpecTec grammar block and key block back into `<emu-grammar>` HTML (using `spec/html/grammar-meta.txt` for HTML attributes and rule overrides) and splices them into `spec.html` with zero byte diffs.
2. **SpecTec ↔ Lean (`ecma-print`, `lean/SpecPrint` + `spectec roundtrip`):** `Ecma.Grammar.PrintSpecTec` prints `lean/Ecma/Grammar/Gen/*` back into `01..07-grammar-*.spectec` and `ecma-print` compares them byte for byte, while `scripts/quick_check.py` checks that `spectec emit` reproduces `lean/Ecma/Grammar/Gen/*` and `tests/parser/grammar_index.txt` with sorted unique IDs.

## Regenerating

```sh
nix develop ~/.local/state/ecma-formal/devshell -c python3 scripts/generate.py
```

`scripts/generate.py` builds `.lake/build/bin/spectec` if needed and runs `spectec --spec-dir=spec/spectec emit --lean-dir=lean --grammar-index=tests/parser/grammar_index.txt`.

## Files

| Module | Content |
|---|---|
| `Core.lean` (by hand) | the notation as types: `Colons`, `Sign`/`Arg`, `CodePointName`, `Terminal`, `Sym`, `LookItem`, `Lookahead`, `Exclusion`, `Phrase`, `Item`, `Guard`, `Alt`, `Body`, `Rule`; `GrammarId`; `AnnexB`, `OverlayMode`, `OverlayCond`, `BlockKind`, `Block`; `GoalSrc`, `Goal`, `Cover`, `Semi`, `SemiSite` |
| `Derives.lean` (by hand) | §5.1's derivation relation `Grammar.Derives` over the grammar data |
| `Notation.lean` (by hand) | executable helpers over `Rule` and `Block` (`GL`, `applyArgs`, guards, overlays, `chainNt`, `unitNt`) |
| `StrictCode.lean` (by hand) | §11.2.2 strict-mode code over parse trees |
| `Print.lean` (by hand) | `Block.print`: the data in `spec.html`'s notation |
| `PrintSpecTec.lean` (by hand) | canonical SpecTec printers for `01..07-grammar-*.spectec` (matching `Tools.SpecTec.Print`) |
| `Gen/Symbols.lean` | `NT` and `Param` (in lexicographical order, matching `Ecma.Gen.nts` and `Ecma.Gen.params`), with `NT.names`, `Param.names` |
| `Gen/NumericString.lean`, `Gen/Lexical{1,2}.lean`, `Gen/Syntactic{1,2}.lean`, `Gen/RegExp.lean`, `Gen/AnnexB.lean`, `Gen/JSON.lean` | one `def` per grammar definition (`Gen.Syntactic.IfStatement : Rule`), sharded at 300 alternatives |
| `Gen/<Grammar>Prod.lean` | each grammar's `Production` inductive type: one constructor per written production |
| `Gen/Index.lean` | `Gen.<Grammar>.rules` (definitions in spec order), `Gen.grammars`, `Gen.blocks`, `Gen.goals`, `Gen.covers`, `Gen.semis`, and `Gen.prodIds` |

The grammars are split by colons and clause, as §5.1 has them: the **numeric string grammar** (`:::`), the **lexical grammar** (`::` outside §22.2.1), the **syntactic grammar** (`:`, with its supplemental grammars and `NativeFunction`), the **RegExp grammar** (`::` of §22.2.1, `sec-patterns`), **Annex B**'s overlays, and **JSON** (`:::` / `:` of §25.5).

## Production and symbol IDs

When `spectec emit` compiles `spec/spectec/`, an alternative with `k` optional symbols expands to `2^k` right-hand sides (§5.1.6) in mask order (absent before present, first optional symbol most significant; a `one of` terminal is one right-hand side). Every expanded production key (`"<Grammar> - <Lhs> <colons> <rhs>"`) is collected across all grammars and sorted lexicographically (`0..N-1`), so a Parse Node's `ProdId` is its alphabetical index in `Ecma.Gen.prods` (and `tests/parser/grammar_index.txt`), while `NtId` and `ParamId` are the alphabetical constructor indices of `NT` and `Param`. `Gen.prodIds` maps sequential grammar-order runs to their alphabetical `ProdId`s.

## Production keys in SDOs and Early Errors

An SDO row (`kind sdo` in `clauses/*.spectec`) or `early_error` rule (`08-early-errors.spectec`) names one or more grammar productions without `[ ]` annotations, with `X?` standing for both presences (§5.2.2). `Tools.SpecTec.Ids` resolves each key against the main grammar and any Annex B overlay redefining its left-hand side (so main-clause semantics extend to productions an Annex B overlay keeps, while keys inside an Annex B section resolve against that overlay first).

## The notation (§5.1.6) and its constructors

| SpecTec / `spec.html` | `Core.lean` |
|---|---|
| `X :`, `X ::`, `X :::` | `Rule.colons`: `.one`, `.two`, `.three` |
| `X[In, Yield] :` | `Rule.params` |
| `X :: one of` and its rows | `Body.oneOf rows` (each terminal is a production) |
| `` `if` ``, ``` ``` ``` (the backtick), `` `&grave;` `` | `Terminal.text` |
| `<LF>` (and the other names of Tables 34–35 `spec.html` uses) | `Terminal.cp .LF` |
| `Expression[+In, ~Yield, ?Await]` | `Sym.nt .Expression [⟨.plus, .In⟩, ⟨.tilde, .Yield⟩, ⟨.quest, .Await⟩]` |
| `X?` (opt) | `Item.sym s true` |
| `[+In]`, `[+Using, +Await]` before an alternative | `Alt.guard` (every condition must hold) |
| `[lookahead == s]`, `[lookahead != s]` | `Lookahead.eq`, `.ne` |
| `[lookahead ∈ { s, t }]`, `[lookahead ∉ { s, t }]` | `Lookahead.mem`, `.notMem` |
| `[lookahead ∉ DecimalDigit]` | `Lookahead.notMemNT` |
| `[no LineTerminator here]` (also inside a lookahead sequence) | `Item.noLT`, `LookItem.noLT` |
| `[empty]` | `Item.empty` |
| `X but not Y`, `X but not one of A or B` | `Item.butNot` |
| `[> but only if …]` | `Item.onlyIf` with a `Phrase` |
| `> any Unicode code point …` | `Item.phrase` with a `Phrase` |
| `#parencover` | `Alt.label` |
| supplemental grammar (`07-grammar-index.spectec`) | `BlockKind.supplemental C`, and a `Cover` |
| Annex B overlay (`05-grammar-annexb.spectec`, `07-grammar-index.spectec`) | `BlockKind.overlay section mode cond` (`extend` or `replace`; `notModule`, `nonStrict`, or `always`) |

## Grammar rule readings and prose semantics

Rules whose prose adds an alternative or lookahead restriction that `spec.html`'s `<emu-grammar>` block does not carry are written directly in `spec/spectec/04-grammar-regexp.spectec` (with `spec/html/grammar-meta.txt` recording the exact `spec.html` rule override for `spectec-html`): `IdentityEscape` includes the two `[~UnicodeMode]` join-control alternatives U+200C and U+200D, and `RegExpUnicodeEscapeSequence` carries the lookahead restriction on a lone `[+UnicodeMode] u HexLeadSurrogate` not followed by an escaped trail surrogate.

Prose-stated grammar semantics are formalized in `lean/Ecma/Grammar/Derives.lean`, `StrictCode.lean`, and `spec/spectec/prose/04-derives.spectec` (`Model.ParseLaws`, `Model.CoverLaws`, `Model.NodeLaws`, all proved of `Engine.Parse`):

- **Descriptive phrases and `[> but only if …]` conditions:** parameterized via `Alphabet.phrase` / `CodePrims.cond` (including `Ecma.Grammar.groupCond` for Annex B.1.2's stratified `CapturingGroupNumber ≤ CountLeftCapturingParensWithin`).
- **Lexical scanning, trivia, follow rules, and §12.10 ASI:** `Scans`, `NumericFollow`, virtual semicolons (`Gen.semis`: `doWhile`, `empty`, `forHeader`, `forHeaderIfDeclaration`, `insertable`), and Annex B.1.2 ordered commitment (`Ecma.Grammar.Committed`).
