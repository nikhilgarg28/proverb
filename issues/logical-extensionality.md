# How should a hole identify a logical struct from its fields?

- **Kind:** decision
- **Status:** open
- **Blocks:** automatic equality of refinements
- **Rules:** `logic.hole.struct`, `logic.hole.fact`, `logic.hole.goal`

## Question

Should direct equalities of every data field suffice for `a === b`?
[RFC 0188](../design/rfcs/0188-logical-extensionality.md) recommends
one nonrecursive step with a 16-field ceiling on this automatic rule. Treating a `Prop` like its evidence would forget
data. Trying to derive field facts recursively would add search.
Keeping explicit substitution works today once logical proof fields
elaborate.

Should the rule include structures without proofs? The [accepted
RFC 0104 decision](../design/decisions/rfc-0104-accepted.md) has a
[plain pair rejection](../litmus-packages/proof-holes/record-by-its-fields.reject.json).
Requiring a stored proof preserves that case and covers the bounded
list. Including all structures gives a uniform rule but changes the
decided outcome. Keeping explicit substitution preserves both the
current boundary and the cost of automatic proof search.

## Log

### 2026-12-29

A bounded-list view needed an explicit transport over all possible
length certificates to establish injectivity.
