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

## Initial specification, for the first build

What the macro build implements. Only its sharing with constant
functions remains open (question 5 below).

**Input.** The evaluator runs checked core: a macro's ordinary code, and
every function it calls, is core-checked before it runs.

**Eligible functions.** No marking. A function may be called from macro
code when, transitively:

- its contract has no `needs` or `gives` entry other than `Panic`;
- it calls no `trusted` or foreign function and reads no mutable static;
- its types are integers, `bool`, `str`, `()`, tuples, arrays, `Option`,
  `Result`, structs, enums, closures and the types of the `macros`
  module. Nothing that takes an allocator.

Generic functions are eligible, evaluated at their instantiation, and
trait methods are resolved before evaluation. Logical code is erased.
`&` and `&mut` work on the evaluator's own values. A call of an ineligible
function is rejected where the macro is declared, naming the chain of
calls that reaches it.

**`str` in macro code.** Values of `str` are evaluator values. `+` on two
`str`s, giving a new one, is defined only in evaluated code; at run time
`str` has no `+`.

**Budget, per use of a macro.** Ten million evaluation steps (one per core
node evaluated), 256 MiB of evaluator values, and a call depth of 512.
Each can be raised for a package by a compiler option; the defaults are
fixed so that builds are reproducible. Exceeding any of them, or a
`panic`, rejects the use, reporting the macro, which limit was hit and the
chain of calls inside the macro.

**Determinism.** No clock, randomness, environment, file system (until a
tracked read is designed) or hash-dependent order. A result is a function
of the macro's checked form, the functions it called, its inputs, the
compiler version and the target, and is cached under those.

## Questions still open

1. How a function is marked as callable in a constant, if at all, and
   what a constant may not do that macro code may.
2. What a constant needs that macro code does not.
3. Whether the shared evaluator keeps evaluating checked core.
4. How the budget applies to a constant.
5. Which of the three designs in compile-time.md the shared evaluator
   corresponds to, and what that settles for the logical reading of a
   constant function.

## Where

[design/compile-time.md](../design/compile-time.md);
[design/rfcs/0006-macros.md](../design/rfcs/0006-macros.md), decision M3.

## Log

### 2026-12-03, owner's direction

Raised with RFC 0006. The owner agreed that macro code is a marked subset
of ordinary functions, and said to assume the evaluator is shared with
constant functions: mark it in an issue, build an evaluator for the macro
use now, and generalize later.

### 2026-12-03, initial specification

After a review found the evaluator's eligibility and budget unspecified,
an initial specification for the macro build was written above. Only the
sharing with constant functions stays open.
