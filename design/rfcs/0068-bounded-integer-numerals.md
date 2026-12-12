# RFC 0068: Numerals as values of bounded integer types

- **Status:** proposed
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
operators. Proof search learns that a bounded value equals a numeral
exactly when its mathematical value does.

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
logic fn top() -> Snap<u8> { 255 }          // accepted: 255 is in Nat8's range
logic fn low() -> Snap<i8> { -128 }         // accepted: the negation is checked as -128
logic fn over() -> Snap<i8> { -129 }        // rejected: P0207, out of Int8's range
logic fn below() -> Snap<u8> { -1 }         // rejected: P0206, no `-` on an unsigned type
logic fn one<T>() -> Snap<T> { 1 }          // rejected: Snap<T> is not a bounded integer type

fn f(p: &Point) needs(@(p.x === 1)) {
    let before = snap!(p);
    prove!(1 === before.x);                 // accepted: inference makes `1` a Nat32
    prove!(snap!(p.x) === 1 + 1);           // rejected: `1 + 1` is a Nat, not a numeral
}
```

The revised `types.logical.snapshot.int` adds one paragraph:

- **Typing.** In logical code an unsuffixed numeral, or the negation of
  one, has a numeric type that inference fixes from its uses, as an
  unsuffixed runtime literal does (`types.primitive`). Any use as a
  bounded integer type gives it that type: a declared result, a parameter,
  a `let` annotation, a constructor argument, an arm of `if` or `match`, or
  either side of `===`, `==` or `!=`, in whichever order inference meets
  them. A numeral that nothing fixes stays a `Nat`, or an `Int` when
  negated, as today (`types.logical`).
- **Only numerals.** The numeral itself qualifies, through parentheses.
  `1 + 1` is a `Nat` sum, and bounded integer types still have no `+`, so
  `snap!(n) === 1 + 1` is a type mismatch. Bounded integer types gain no
  operator.
- **Range.** The value must be in the type's range, by
  `types.literal.range`. For `Snap<usize>` and `Snap<isize>` that is the
  selected target's width (`types.target.proofs`), so a build for several
  targets checks each. The negation of a numeral is not a value of an
  unsigned bounded type (P0206, as `-1` at `u8` is at run time). `-0` is
  `0`.
- **Not covered.** `Snap<T>` for a type parameter `T` is not a bounded
  integer type, and is not retried once `T` is known. Numeral patterns on a
  bounded value are not added. A suffixed numeral such as `1u32` keeps the
  type it has today.
- **Meaning.** The numeral's value is the bounded value made of the
  numeral and the proof that it is in range. The bound is a comparison of
  numerals, which elaboration proves by the kernel's evaluation of numeral
  comparisons, the trusted native numeral operations that `types.logical`
  already relies on. In Core a bounded integer is the pair of a `Nat` or
  `Int` and its range proof (`lean/Proverb/IntegerSnapshot.lean`).
- **Proving equalities.** `before.x === 1` holds exactly when the
  mathematical value of `before.x` is `1`. Proof search knows that as a
  built-in fact (`logic.hole`): it reduces an equality between a bounded
  value and a numeral to one between its mathematical value and the
  numeral, which the arithmetic procedure over `Nat` and `Int` then
  handles. That is what makes the motivating program provable from
  `needs(@(p.x === 1))`, whose `p.x` is the field's model, the same
  mathematical value. The fact follows from the pair's extensionality and
  proof irrelevance, so nothing new is trusted. In line with the owner's
  standing direction, this knowledge goes in search, not in elaboration.

## Rules

| Rule | Examples |
|---|---|
| `types.logical.snapshot.int` | `litmus/types-logical/snapshot-numeral-limits.accept.prvb`, `litmus/types-logical/snapshot-numeral-field.accept.prvb`, `litmus/types-logical/snapshot-numeral-inferred.accept.prvb`, `litmus/types-logical/snapshot-numeral-range.reject.prvb`, `litmus/types-logical/snapshot-numeral-sum.reject.prvb`, `litmus/types-logical/snapshot-numeral-unsigned-negation.reject.prvb`, `litmus/types-logical/snapshot-numeral-generic.reject.prvb` |

`types.literal.range`, `types.target.proofs` and `logic.eq.equiv` (on the
bounded integers `==` is `===`, `!=` its negation) are cited, not changed.
`litmus/values-element/fact-about-old-version-kept.accept.prvb` (which cites
other rules) is not changed. Under the current text it is ill-typed; under
this RFC it is well-typed and provable as written.
`diagnostics/P0207.md` gains the bounded-integer case.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Bounded integer types gain numeral values wherever inference fixes them; no new operators; numerals nothing fixes are `Nat`/`Int` as today |
| Contracts, logic and proofs | A numeral at a bounded type carries its range proof, made by evaluating a numeral comparison; proof search gains the fact that a bounded value equals a numeral exactly when its mathematical value does; `==` and `!=` follow `logic.eq.equiv` |
| Ownership and permissions | None |
| Erasure and runtime behavior | None: bounded integer values are logical |
| Modules, compilation and caching | A numeral at `Snap<usize>` or `Snap<isize>` is checked at each selected target's width (`types.target.proofs`) |
| C interoperability | None |
| Diagnostics | An out-of-range numeral at a bounded type reports P0207; a negated numeral at an unsigned one reports P0206; both as for runtime literals |
| Trust model and Lean model | The Lean type reference gains the same typing; the range proof uses the kernel's existing native numeral evaluation, and the search fact is proved from pair extensionality, so nothing new is trusted |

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

B2 (whether bounded integer types also gain comparison operators) is
open; the recommendation is no, and this RFC does not depend on it.
Otherwise only acceptance.

Implementation sequence (build PRs, after acceptance):

1. Lean type reference: a numeral at an expected bounded integer type
   takes that type, with the range check of `types.literal.range`.
2. Rust type checker: the same, mirrored, with lean-compare at 0
   disagreements. `snap!` in a run-time body becomes typed.
3. Typed trees and elaboration: such a numeral lowers to the bounded value
   built from it and its range proof.
4. Proof search: the built-in fact relating a bounded value's equality
   with a numeral to its mathematical value.
5. The examples above run; litmus marks and recordings are re-blessed.
