# Elaboration of plain programs

- **Kind:** task
- **Status:** closed
- **Closed by:** the pull request that added `compiler/crates/elab`

## Goal

M3 of [the compiler plan](../design/compiler.md): plain programs end to
end from source to the core, checked by the core checker.

## Required behavior

- The first slice's plain fragment translated by `elab.table`: `u32`,
  `bool`, structs and enums, functions with modes, methods, `let`,
  assignment, `if`, `match` by value, loops, `return`, arithmetic,
  comparisons, `assert`.
- What is not covered reported where it is written, never left out
  silently, so that no program is taken to be checked in the core with a
  part of it missing.
- `proverb elab [--core]`; the stage in the compile-time log.

## Out of scope

Ownership in the front end, contracts and proofs (M4, M5), and every type
and construct [ELABORATION.md](../compiler/crates/elab/ELABORATION.md)
lists as not covered.

## Verification

`cargo test -p proverb-elab`: packages whose core and verdict are
recorded, and every litmus program the front end accepts, recorded with
what elaboration and the core checker make of it. `cargo xtask check` runs
the examples of elaboration's pages through to the core.

## Log

### 2026-11-30, elaboration

`proverb-elab` and `proverb elab`. Four codes: P0300 for what is not
covered, P0301 for a rejection by the core checker, and P0302 and P0303
for `values.local`. Of the litmus programs the front end accepts, five are
covered whole: one accepted program the core accepts, and four rejected
ones, each rejected for its reason.
