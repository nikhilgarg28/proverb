# One evaluator for constants and macros

- **Kind:** design
- **Status:** open
- **Blocks:** building macros (RFC 0006); functions callable in a constant

## Scope

Macros run ordinary Proverb when a program is compiled
([RFC 0006](../design/rfcs/0006-macros.md)). Functions callable in a
constant need the same thing and are undecided
([constant-functions](constant-functions.md),
[design/compile-time.md](../design/compile-time.md)). The owner's direction
is that the two share one evaluator. The specification for constant
functions is not ready, so the evaluator is built for macros first and
generalized later. This issue exists so that the two are not designed
apart.

## Questions it must answer

1. Which functions may run at compile time: how they are marked, and what
   they may not do (permissions, `&mut` to outside state, foreign and
   trusted calls, I/O).
2. What macros need that a constant may not: strings, lists, closures,
   local mutation, and the declaration and code values.
3. What it evaluates: checked core, or something earlier.
4. How evaluation is bounded, and what an abort during it reports.
5. Which of the three designs in compile-time.md the shared evaluator
   corresponds to, and what that settles for the logical reading of a
   constant function.
6. What is cached, and what the cache key is.

## Where

[design/compile-time.md](../design/compile-time.md);
[design/rfcs/0006-macros.md](../design/rfcs/0006-macros.md), decision M3.

## Log

### 2026-12-03, owner's direction

Raised with RFC 0006. The owner agreed that macro code is a marked subset
of ordinary functions, and said to assume the evaluator is shared with
constant functions: mark it in an issue, build an evaluator for the macro
use now, and generalize later.
