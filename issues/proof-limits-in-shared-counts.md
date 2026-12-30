# Right proofs that are refused, found while proving `Arc`

- **Kind:** task
- **Status:** open
- **Blocks:** nothing
- **Rules:** none

## Task

Each of these is right and is refused. Std works around all of them, mostly
with a named lemma, and that is much of the length of `std/sync`.

1. Code that is generic in a type can't be used at one that holds a `Rec`, such
   as a stake. RFC 0159 lifts this. Until then a generic function that runs
   can't be generic over a `State` with such a stake, and `funext` over
   functions into `Option<Rec>` fails with P0907 when a `let` names it.
2. An `impl` generic over `R: SomeTrait + Copy` whose associated type has an
   `impl` that also asks for `Copy` fails with P0907.
3. A proof bound by `let` before a `match` can't be used in a closure inside an
   arm (P0312). A `let` that takes the name of a proof parameter makes later
   proofs fail with P0907, "a strategy that is no function".
4. `f(h)(c)`, where `f(h)` is a proof of an implication, needs a typed `let`
   for `f(h)` (P0300). So does a field or a proof read straight from the
   result of a call in an argument.
5. A generic parameter that is a function can't be applied in the contract of
   a function that runs.
6. `names!(..)` refuses a lemma about equal functions (P0907, "a name that
   gives nothing").
7. A logical `bool` can't be matched; `if d: decide!(c === true)` works.
8. `congr` accepts a proposition as its result in the search and is refused in
   the kernel.
9. `x === S { a: x.a, b: x.b }` is found by the search and refused by the
   kernel. A lemma with a `match` proves it.
10. Two values of `Snap<u8>` with equal numbers aren't known to be equal.
11. The Lean model of erased code doesn't tell `usize` from `u64`, so it differs
    on a pointer-sized place that is reached both ways.

## Log

### 2026-12-27, the build of milestone M4
Written with the build.
