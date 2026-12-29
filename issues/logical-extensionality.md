# How should a hole identify a logical struct from its fields?

- **Kind:** decision
- **Status:** open
- **Blocks:** automatic equality of refinements
- **Rules:** `logic.hole.struct`, `logic.hole.fact`

## Question

Should direct equalities of every data field suffice for `a === b`?
[RFC 0185](../design/rfcs/0185-logical-extensionality.md) recommends
one nonrecursive step with a 16-field ceiling on this automatic rule. Treating a `Prop` like its evidence would forget
data. Trying to derive field facts recursively would add search.
Keeping explicit substitution works today once logical proof fields
elaborate.

## Log

### 2026-12-29

A bounded-list view needed an explicit transport over all possible
length certificates to establish injectivity.
