# Type checking

- **Kind:** task
- **Status:** closed
- **Closed by:** the pull request that added `compiler/crates/types`

## Goal

The third stage of [the compiler plan](../design/compiler.md): the type of
each expression in the runtime code of each body, with the checks that
need types and not ownership or logic, diagnostics to
[the standard](../design/diagnostics.md), and `proverb check`.

## Required behavior

- Signatures read once, bodies checked against them alone; types inferred
  inside a body, never across declarations.
- Modes at call sites, mutability, borrows that are not values, places;
  fields and methods with their visibility; struct literals and patterns;
  operators and literals; loops; exhaustiveness at the top level; the
  classes `Copy` and `!Discard` against fields; method clashes.
- Every error with a code and a page; a mismatch says what made the
  expected type expected.
- Signatures read and bodies checked in parallel; the stage in the
  compile-time log and the gate.

## Out of scope

Methods of standard types, bounds of generic parameters, logical code,
ownership and moves, and `mod.method.outside`; see
[TYPES.md](../compiler/crates/types/TYPES.md).

## Verification

`cargo test -p proverb-types`, and `cargo xtask check`, which runs every
example on every diagnostics page through the parser, the resolver and the
type checker.

## Log

### 2026-11-30, type checking

`proverb-types` and `proverb check [--types]`. Twenty-one codes, P0200 to
P0220, each with a page. Of the litmus programs, one accepted program is
rejected, over [litmus-unmarked-borrow](litmus-unmarked-borrow.md); three
rejected ones are rejected here for the reason they are meant to be, and a
fourth over the same question. On
one thread it checks about three million lines a second of the litmus
programs, parsing and resolution not included.
