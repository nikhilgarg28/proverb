# `linear` computes with numbers of any size

- **Kind:** task
- **Status:** closed
- **Closed by:** integers of any size in `linear`, in the model and the compiler, with the compiler computing in `i128` first
- **Rules:** `logic.hole.linear`

## Goal

`linear` reasons with constants and coefficients of any size, in the model
and in the compiler, with the same answer from both.

## What happened before

Both gave up, answering "not proved", when a constant or coefficient was
above 2^62 in size. The compiler computes in `i128`, and the bound kept
every product of two numbers, and every sum of two products, inside it. So
a true goal about the range of a `u64` was not proved:

```
fn need(x: u64) needs(@(x + 1 <= 18446744073709551615)) { }
fn f(x: u64) needs(@(x < 18446744073709551615)) { need(x); }
```

## Required behavior

- The model's procedure has no bound on numbers; its `Int` already has no
  limit.
- The compiler gives the same answer on every input. It may compute in a
  fixed width while that is exact.
- The cost of a problem whose numbers stay small does not grow by more
  than the gate allows.

## Out of scope

The limits on inequalities and case distinctions, and choices 1 to 3 of
[linear-procedure-scope](linear-procedure-scope.md).

## How it is verified

`cargo xtask diff-core` compares the two procedures on random questions
whose literals include 2^64 - 1, 2^127 - 1, 2^127 and 2^128 + 17. Unit
tests check that what `linear` proves is true at every small point, with
literals large enough that the compiler's arithmetic leaves `i128`, and
that its `i128` and unbounded computations agree wherever the first
finishes.

## Log

### 2026-12-05, owner request

Raised and done at the owner's request, after RFC 0014 noted the bound.
Three ways were measured by instructions over whole cold checks of the
packages in RFC 0014's spike. Integers of any size throughout: up to 13.6%
more. A number type held in `i128` until a value overflows: up to 13.0%
more, mostly from a coefficient no longer being a plain `i128`. Solving in
`i128` within the old bound and, only if a number leaves it, solving the
whole problem again with integers of any size: up to 1.2% more. The last
was kept.
