# Is pow2 in the source prelude?

- **Kind:** decision
- **Status:** closed
- **Closed by:** owner decision 10 on 2026-12-15 for PR #242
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

At 8ef2f828, a separate package test exposed a prerequisite for measuring
this decision. All 46 proof-slot manifests put the source at `main.prvb`
without declaring that target. The [default roots](../spec/19-configuration-and-tests.md)
are under `src/`. Unchanged packages therefore stop at P0903 before
name resolution. Adding only the following to scratch manifests let
`check --chapter13 --threads 1 --json` reach the source.

```toml
[lib]
path = "main.prvb"
```

With that target, 11 of 28 positives passed. All 17 remaining positives
reported P0100 for `pow2`. With the explicit import as well, all 28
positives passed and all 18 negatives failed at the expected file. The
expected text occurred in the first diagnostic's message for 13 and in
its help for the other five. This experiment changes neither the default
target rules nor the decided fixtures. Whichever prelude the owner
chooses, the fixtures also need explicit targets or standard root paths.

### 2026-12-15, PR #242, owner review of the migration

Keep the prelude fixed and import pow2 explicitly in the examples.
See [decision 10](m1-owner-decisions.md).
