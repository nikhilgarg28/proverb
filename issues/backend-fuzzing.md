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
