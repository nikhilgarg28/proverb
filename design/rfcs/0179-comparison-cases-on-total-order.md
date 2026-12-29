# RFC 0179: Comparison cases on TotalOrder

- **Status:** accepted
- **Issue:** issues/logical-order-cases.md
- **Supersedes:** none

## Summary

The [owner decision](../decisions/total-order-supplies-comparison-cases.md)
settles the placement left open in the [logical order signatures](../../spec/logical.md).
Every implementation of `TotalOrder` supplies the proof by cases for
its own order. This records the existing interface of `std::logical`.

## Motivation

Consider `(a, 9)` and `(b, 1)`. Suppose we have established `a ≤ b`.
If `b ≤ a`, the first components tie and 9 exceeds 1. Otherwise the
first component decides the comparison in the opposite direction.
Totality gives `a ≤ b` or `b ≤ a`. The first alternative alone leaves
both outcomes possible. Calling `le_decidable(b, a)` resolves the tie.

## Design

```proverb-loose
logic fn cases<T: TotalOrder>(a: T, b: T) -> @(T::le(a, b) || !T::le(a, b)) {
    T::le_decidable(a, b)
}
```

Every `TotalOrder` implementation must define the logic member
`le_decidable(a: Self, b: Self) -> @(Self::le(a, b) || !Self::le(a, b))`.
An omitted member or an invalid proof rejects the implementation. A
`T: TotalOrder` bound supplies that member without any further bound.
The proof concerns this order on the whole logical carrier. It is erased.

## Rules

The change to `gen.trait.laws` updates its TotalOrder example only.

| Rule | Examples |
|---|---|
| `gen.trait.laws` | `litmus-packages/logical-order/member.accept.json`, `litmus-packages/logical-order/member.reject.json` |
| `gen.std.logical` | `litmus-packages/logical-order/cases.accept.json`, `litmus-packages/logical-order/member.accept.json`, `litmus-packages/logical-order/member.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | The existing component bounds of `gen.std.tuple-impl` suffice. |
| Contracts, logic and proofs | The ordinary law checker verifies the disjunction for all input pairs. |
| Ownership and permissions | No new runtime operands or permissions. |
| Erasure and runtime behavior | A proof call produces no runtime value or branch. |
| Modules, compilation and caching | The existing std trait signature stays the same. |
| C interoperability | No change to layout or calling conventions. |
| Diagnostics | Omission uses the ordinary missing trait member diagnostic. |
| Trust model and Lean model | Require checked evidence for this relation. No additional axiom or general decision procedure. |

## Alternatives

A stronger trait for orders with comparison cases would add a bound to
tuple components and their model types. Leaving the proof out altogether
would leave the generic tie case without evidence. The owner chose to
retain the existing single bound.

## Prior art

[Lean's decidable propositions](https://lean-lang.org/doc/reference/latest/Type-Classes/Basic-Classes/#Decidable)
also support case analysis. The Proverb member returns a proof of a
disjunction specific to one relation. Its caller obtains no runtime test.

## Unresolved questions

None for this decision. The examples specify a generic caller and two
implementations differing only by the required proof. The package check
validates their syntax. Checking the production implementation against
the formal contract is separate work.
