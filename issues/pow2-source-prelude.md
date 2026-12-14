# Is pow2 in the source prelude?

- **Kind:** decision
- **Status:** open
- **Blocks:** checking the proof-slot examples as written
- **Rules:** `mod.prelude`, `ops.by.prop`, `logic.hole.linear.facts`

## Question

Should every source file be able to call `std::logical::pow2` without
an import? The fixed table in `mod.prelude` omits it. The Core prelude
defines it, and RFC 0036 uses it unqualified in source contracts.
The decided [explicit proof](../litmus-packages/proof-slots/explicit-proof.accept.json)
does the same.

## Options

- Add `pow2` to the fixed source prelude with the usual shadowing rules.
  This preserves the decided examples. It adds one ambient name that
  resolution and the Lean reference would both need to recognize.
- Keep the fixed table and authorize explicit imports in examples that
  use the name. This keeps the source prelude smaller and makes the
  logical library dependency visible.

Either choice leaves integer arithmetic, proof search and Core admission
unchanged. An implicit import specific to proof slots would make the same
expression resolve differently inside and outside a contract.

## Log

### 2026-12-14, PR #242

At c1692c76f, checking the 46 proof-slot source files individually with
`check --chapter13 --loose` reported P0100 for `pow2` first in 17 of 28
positive examples and five of 18 negatives. A temporary copy of
`explicit-proof.accept.json` with `use std::logical::pow2;` in its source
passed. The decided files and prelude are unchanged.
