# RFC 0068: Numerals as values of bounded integer types

- **Status:** draft
- **Issue:** issues/bounded-integer-numerals.md
- **Supersedes:** none

## Summary

The snapshot of a fixed-width integer is a bounded integer type: `Snap<u32>`
is `Nat32`, `Snap<i8>` is `Int8` (`types.logical.snapshot`). Today
`types.logical.snapshot.int` gives such a type only named functions, so a
numeral is never one of its values, and `before.x === 1` on a snapshot
`before` of a struct with a `u32` field is a type error. This RFC makes an
unsuffixed numeral, or its negation, a value of a bounded integer type
where one is expected, when its value is in the type's range. That is the
rule runtime literals already follow (`types.literal.range`). Nothing else
changes: bounded integer types still have no arithmetic or ordering
operators.

The owner chose this on 2026-12-12 (issue B1). Accepting the RFC
authorizes the revised `types.logical.snapshot.int` and its examples.
Nothing here has been run; the examples are paper examples until the build.

## Motivation

```
struct Point { x: u32, y: u32 }

fn bump(n: &mut u32) needs(@(n < 100)) gives(@(final!(n) === n + 1)) { n = n + 1; }

fn f(p: &mut Point) needs(@(p.x === 1)) gives(@(final!(p).x === 2)) {
    let before = snap!(p);
    bump(&mut p.x);
    prove!(before.x === 1);
}
```

This is `litmus/values-element/fact-about-old-version-kept.accept.prvb`. Its
question is whether a fact about an earlier version of a place still holds
after the place is changed through a borrow. `before.x` is a `Nat32`, and
`1` is a `Nat`, so under the current text the program is ill-typed. It
passes today only because the type checker leaves `snap!` in a run-time
body untyped, a gap the build closes. Without this RFC the program would
have to be written with `model!(p)` or with an explicit construction from
`1` and a proof that `1` is in range, even though the comparison is the
plainest one a user can write. The same holds in logical code:
`prove!(snap!(n) === 1)` for `n: u32` is rejected today.

## Design

```
logic fn top() -> Snap<u8> { 255 }       // accepted: 255 is in Nat8's range
logic fn low() -> Snap<i8> { -128 }      // accepted: the negation is checked as -128
logic fn over() -> Snap<u8> { 256 }      // rejected: P0207, 256 is not a value of Nat8
logic fn next(a: Snap<u8>) -> Snap<u8> { a + 1 }   // rejected: no `+` on Nat8

fn f(p: &mut Point) needs(@(p.x === 1)) {
    let before = snap!(p);
    prove!(before.x === 1);              // accepted: two Nat32 values
    prove!(before.x == 1);               // the same: `==` on a bounded integer is `===`
}
```

The revised rule adds one paragraph to `types.logical.snapshot.int`:

- An unsuffixed integer numeral, or its negation, written where a bounded
  integer type is expected, is a value of that type. "Expected" means the
  same as for runtime literals: the type of a declared result, of a
  parameter at a call, or of the other operand of `===` or `==`.
- Its value must be in the type's range, by `types.literal.range`: the
  source type checker reports a value outside it.
- Its meaning is the bounded value built from the numeral and the proof
  that it is in range. Elaboration supplies that proof by evaluating the
  numeral comparison; no proof is written and none is searched for.
- A numeral that nothing expects to be a bounded integer stays a `Nat` or
  `Int` (`types.logical`), as today.
- The numeral gives the type no operator. `a + 1` on a bounded integer `a`
  is still rejected, as `a + b` is.

A suffixed numeral such as `1u32` is not covered. In logical code it
keeps the type it has today.

## Rules

| Rule | Examples |
|---|---|
| `types.logical.snapshot.int` | `litmus/types-logical/snapshot-numeral.accept.prvb`, `litmus/types-logical/snapshot-numeral-range.reject.prvb`, `litmus/types-logical/snapshot-numeral-no-arithmetic.reject.prvb` |

`litmus/values-element/fact-about-old-version-kept.accept.prvb` (which cites
other rules) is not changed. Under the current text it is ill-typed; under
this RFC it is well-typed as written.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Bounded integer types gain numeral values where expected; no new operators, no change to `Nat`/`Int` numerals elsewhere |
| Contracts, logic and proofs | A numeral at a bounded type carries its range proof, made by evaluation; proof search is not involved |
| Ownership and permissions | None |
| Erasure and runtime behavior | None: bounded integer values are logical |
| Modules, compilation and caching | None |
| C interoperability | None |
| Diagnostics | An out-of-range numeral at a bounded type reports P0207, as for runtime literals |
| Trust model and Lean model | The Lean type reference gains the same typing; the kernel checks the constructed value as any term, so nothing new is trusted |

## Alternatives

- **Keep the current text.** Users write `model!(p)` and compare models, or
  build the bounded value with its range proof. This keeps bounded types
  minimal, at the cost of rejecting the most direct comparison a user can
  write about a snapshot. The owner preferred numerals.
- **Coerce the bounded value to `Nat` or `Int` instead.** `before.x === 1`
  would then mean `as_nat(before.x) === 1`. This needs an implicit
  conversion between types, which the language avoids elsewhere, and it
  would compare at a different type than the one the user wrote.
- **Also give bounded types comparison operators.** Not needed for the
  motivating programs; left for a later proposal (issue B2).

## Prior art

Rust types an unsuffixed literal by its expected integer type and rejects
out-of-range values; Proverb's runtime literals follow it, and this RFC
extends the same rule to the logical images of those types. Lean's
`Fin n` and `UInt32` accept numerals through `OfNat` instances, which
supply the range proof by evaluation; this is the same shape, with the
rule fixed by the language instead of an instance.

## Unresolved questions

None for the owner beyond accepting the RFC and confirming B2 (a).

Implementation sequence (build PRs, after acceptance):

1. Lean type reference: a numeral at an expected bounded integer type
   takes that type, with the range check of `types.literal.range`.
2. Rust type checker: the same, mirrored, with lean-compare at 0
   disagreements. `snap!` in a run-time body becomes typed.
3. Typed trees and elaboration: such a numeral lowers to the bounded value
   built from it and its range proof.
4. The examples above run; litmus marks and recordings are re-blessed.
