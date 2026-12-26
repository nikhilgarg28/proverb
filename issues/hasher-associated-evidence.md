# Use an associated type's declared trait bound in a generic method contract

- **Kind:** task
- **Status:** open
- **Blocks:** sharing a default implementation of BuildHasher::hash_one
- **Rules:** `core.check.evidence`, `core.check.generic-logic`

## Scope

In std/hash.prvb, remove the repeated `where Self::Output: Hasher` from
BuildHasher while retaining `type Output: Hasher`. The reference to
`finish_one<Self::Output>` in the guarantee should have the same evidence
as an executable call that requires Hasher on Self::Output.

Exercise a default body that calls
`hash_one<Self::Output, Self, T>(&self, value)` with the generic helper's
digest equation as the guarantee. Check both the declaration and calls
through concrete and generic builders. Use one consistent witness for
the projected type across the contract and body. Preserve Core's evidence
checks and the rejections of circular laws through associated types in
the gen-impl litmus cases. This task does not change impl search limits.

## Log

### 2026-12-26, PR #902

The associated declaration alone produced P0300 during logical elaboration.
The where clause alone lost the executable bound. With both, the two
explicit implementations check. A default body forwarding to the helper
failed to establish its guarantee. In the earlier BuildHasher<H> version
a call to the default method reached Core with incorrect receiver
evidence (P0907). Check that case separately when changing default methods.
