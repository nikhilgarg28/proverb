# Which logical order bound supplies comparison cases?

- **Kind:** decision
- **Status:** closed
- **Closed by:** [owner decision](../design/decisions/total-order-supplies-comparison-cases.md) recorded in RFC 0179
- **Rules:** `gen.std.logical`, `gen.std.tuple-impl`

## Question

Should `TotalOrder` require a proof of `le(a, b) || !le(a, b)` for
each pair of inputs? The draft [tuple signatures](../spec/logical.md)
include the proof on the trait. The other option is a stronger bound
for components that must decide ties. That option needs corresponding
bounds on the models used by `Ord` for tuples.

Totality alone says that the first component compares in at least
one direction. When the first component compares forward and the
second compares strictly backward, deciding the order of the pair
requires knowing whether the first component also compares backward.
A checked proof by cases is sufficient. No assumption about arbitrary
propositions is needed.

## Log

The draft proves the cases for natural numbers, integers, booleans and
tuples of zero through twelve elements. It keeps both directions of
the equivalence law and adds no trusted functions.

### 2026-12-28, owner decision in the Lean grounding thread for PR #933

The owner chose to keep `le_decidable` on `TotalOrder`. Every implementation
supplies the proof and every caller with that bound can use it. A tuple
needs no additional bound to distinguish ties. The proof is erased.
[Decision](../design/decisions/total-order-supplies-comparison-cases.md)
and [RFC 0179](../design/rfcs/0179-comparison-cases-on-total-order.md).
