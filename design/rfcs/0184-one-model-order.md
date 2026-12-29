# RFC 0184: Partial and total comparison share one model order

- **Status:** accepted
- **Issue:** issues/one-model-order.md
- **Supersedes:** none

## Summary

Use the logical partial order accepted in [RFC 0060](0060-floats.md)
independently of the remaining float work. Make Ord extend both Eq and
PartialOrd. Require correspondence for partial comparison and each
operator, and prove agreement once. The [owner decision](../decisions/one-model-order.md)
preserves written tuple proofs and existing proof search (D78).

## Motivation

An Id ordered by its numeric model could previously return None for
every partial comparison even while proving its total comparison correct.
An ordered map and a range test could disagree on the same two keys.
Generic callers should be able to rely on the following signature.

```proverb
use std::cmp::PartialOrd;

fn in_order<T: PartialOrd>(a: &T, b: &T) -> (r: bool) gives(@(r <==> a <= b)) {
    a <= b
}
```

## Design

[Chapter 7](../../spec/07-generics.md) gives all four outcomes.
PartialOrder extends PartialEquiv. It owns le, transitivity, antisymmetry
up to equivalence and both directions of le from equivalence. TotalOrder
inherits that relation, adds Equiv and retains totality and reflexivity. The existing library continues to
provide le_decidable on TotalOrder pending the [placement decision](../../issues/logical-order-cases.md). A relation may be nonreflexive where equality is nonreflexive.
Incomparability of two values does not imply either is incomparable to all
values. In particular an earlier decisive tuple field can bypass such a field.

Ord requires PartialOrd. The two paths to PartialEq supply the same
evidence. Proofs of the two result contracts for one pair select the same
row, since any two different rows contradict one of the two directions
of le. The total order excludes the fourth row. A generic lemma can
consume these facts without comparing again. No conditional method,
new dictionary search or implicit call is required.

Use a new logical model to express an opposite natural order. Keep
comparison by an arbitrary callback independent. The change requires
source migration for comparisons lacking contracts and for qualified
calls to members that moved to PartialOrder. Statements about equivalence
do not imply identity of representations.

## Rules

| Rule | Examples |
|---|---|
| `gen.std.logical` | `litmus-packages/order-contracts/tie-proof.accept.json`, `litmus-packages/order-contracts/one-way.reject.json` |
| `gen.std` | `litmus-packages/order-contracts/id.accept.json`, `litmus-packages/order-contracts/only-total.reject.json` |
| `gen.std.compare` | `litmus-packages/order-contracts/agreement.accept.json`, `litmus-packages/order-contracts/id.accept.json`, `litmus-packages/order-contracts/unordered.reject.json`, `litmus-packages/order-contracts/tie.reject.json`, `litmus-packages/order-contracts/reverse.reject.json` |
| `logic.eq.equiv` | `litmus-packages/order-contracts/generic.accept.json`, `litmus-packages/order-contracts/converse.reject.json` |

## Reworded rules

| Rule |
|---|
| `gen.trait.laws` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Same-type comparison. Both ordinary supertrait edges apply to every implementation. |
| Contracts, logic and proofs | Use the existing equivalence and one non-strict relation. Prove both outcomes of Boolean methods and all four partial cases. |
| Ownership and permissions | Both operands are shared loans. No Copy or Discard prerequisite is added. |
| Erasure and runtime behavior | Model relations and proofs erase. Retain short-circuit comparisons and the original evaluation count. |
| Modules, compilation and caching | Recheck affected signatures and dependent proofs. Reuse existing trait dictionaries and ordinary supertrait lookup. |
| C interoperability | No new external representation. |
| Diagnostics | Existing missing bound, signature mismatch and unproved result diagnostics apply. |
| Trust model and Lean model | Existing logic and trait checking suffice. No trusted comparator, special solver or new Core rule. |

## Alternatives

Two relations plus a guarded agreement proof add a proof to every total
implementation. Defining non-strict comparison by negating the converse
misclassifies incomparable pairs. Requiring reflexivity on every partial
order would rule out the IEEE model.

## Prior art

[Rust PartialOrd](https://doc.rust-lang.org/std/cmp/trait.PartialOrd.html)
and [Ord](https://doc.rust-lang.org/std/cmp/trait.Ord.html) require
agreement by convention. Proverb expresses the same-type obligation as
checked postconditions on models.

## Unresolved questions

No new question for these contracts. Implement logical evidence first, then migrate
each comparison and consumer. Exercise the package boundaries and check
the library for both pointer widths. General float support remains separate.
