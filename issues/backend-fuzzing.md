# Backend fuzzing against the Lean model

- **Kind:** task
- **Status:** open

## What was lost

Until M1-220, `cargo xtask diff-run --fuzz 200` was the only check that ran
the C (sanitized), Cranelift and LLVM backends, at O0 and O3, on programs
nobody wrote by hand and compared each result with the Lean model's
interpreter. The programs came from `lean/Proverb/Fuzz.lean`: random
pre-chapter-13 Core programs with branches, loops, structs, holds, scopes and
element places, erased by the old erasure. Both the generator and the old
erasure are deleted with the old Core.

## What runs now

- `cargo xtask diff-run` erases the `litmus-chapter13` mains through Chapter
  13 and compares the three backends, at both optimization levels, with
  Lean's run.
- `cargo xtask lean-compare erase` compares Chapter 13 erasure itself with the
  Lean `Erase` model on every accepted program.

Both are in the CI model job. They cover only the hand-written programs of
`litmus-chapter13/` (902 when this was written). No random program reaches
erasure or a backend.

## What would close this

A generator of random Chapter 13 Core programs in the Lean model
(`lean/Proverb/CoreSpec/`), with the same intent as the old `Fuzz.lean`: it
should mostly produce programs the checker accepts, cover control flow,
aggregates, holds and element places, and record Lean's run of each accepted
`main`. `diff-run` would then take `--fuzz <n>` again, erase each generated
program through Chapter 13 and compare the backends with that run. CI would
run a fixed seed range, as it did with `--fuzz 200`.

## Log

### 2026-12-18, opened

Opened by M1-220, which deleted the pre-chapter-13 Core and its fuzzing. The
lead asked for the generator to follow the deletion series directly.

### 2026-12-18, first slice (M1-225)

`lean/Proverb/CoreSpec/Fuzz.lean` generates random chapter 13 programs, and
`cargo xtask diff-run --fuzz <n> [--seed <s>]` runs them as `diff-run` runs
the litmus mains; CI runs seeds 0 to 199. This slice covers primitive
operations on every integer width and signedness and on `bool` (wrapping,
overflowing, shifts, comparisons, conversions, negation, `not`), tuples,
branches and calls. Its first runs found two backend gaps, both fixed in
M1-225: no backend took a 128-bit shift count, and the C harness's `-Werror`
failed on constant comparisons (`x < x`). 300 programs agree across 1,800
backend runs. Still to come before this closes: loops, structs, enums,
`&mut` arguments and element places, and planted checker mistakes (programs
the checker must reject), which Nikhil asked for on 2026-12-18.

### 2026-12-18, planted mistakes (M1-226)

Each seed also yields a mutant with one planted mistake, the kind cycling
with the seed (`Fuzz.Mistake`). The model's checker must reject it under
the rule the mistake breaks, and the compiler's checker must give the same
error; `diff-run --fuzz` checks both.

| Mistake | Rule |
| --- | --- |
| A constant one past its type's range (not at 128 bits) | `core.check.literal` |
| A call argument of another width | `core.check.call` |
| A primitive shift declared with a signed count | `core.check.prim` |
| A local read before its first assignment | `core.check.copy` |
| A read of a name never declared | `core.ctx` |
| A call with one argument too many | `core.check.call` |
| A `return` of a value of another type | `core.check.return` |
| A `case` on `bool` with its `false` arm dropped | `core.check.case` |
| A `case` on `bool` with its `true` arm repeated | `core.check.case` |
| A tuple read at a field past its last | `core.syntax.places` |
| A struct's field read after the struct was moved (M1-227) | `core.check.unpack` |
| A struct declared before a loop, moved in its round (M1-227) | `core.check.move` |
| A local written in a loop's round, not listed, read after the loop (M1-227) | `core.check.copy` |
| One local lent by `&mut` twice to one call (M1-227) | `core.check.apart` |
| A local lent by `&` to a `&mut` parameter (M1-227) | `core.check.call` |
| A `break` out of a loop that is not there (M1-227) | `core.check.loop` |

Seeds 0 to 199: every mutant is rejected under its rule, and the compiler
agrees on all 200. Checking a program in the Lean model costs about 145 ms,
most of it the prelude, which is why each seed gets one mutant rather than
one of each kind.

### 2026-12-18, second slice (M1-227)

The generator now declares structs and an enum, and generates `&` and
`&mut` parameters, struct and enum values built, moved and passed, field
reads and writes (the struct opened for a write), `case` on an enum, scalars
written again, and loops of a few rounds nested up to two deep. A loop
lists every local its round may write at its head and its exit, and ends
the locals its round declared before each `continue` and `break`. Six more
planted mistakes come with it (the table above). Seeds 0 to 319: the model
accepts every program and rejects every mutant under its rule, the compiler
agrees on all 320 mutants, and 1,920 backend runs agree with Lean's run.
Seeds 320 to 1,319, run locally, agree the same way (1,000 mutants, 6,000
backend runs).
This closes once arrays and element places, holds, linear types and proved
operations are generated too.
