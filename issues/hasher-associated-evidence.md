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

### 2026-12-26, projected bounds and default calls

The contract now checks with just `type Output: Hasher`. For a simple
associated bound with logical members, the interface carries the same
witness as an explicit projected where clause. The implementation supplies
the witness selected when checking the associated type. Bounds with nested
associated types still need explicit bindings. The direct circular law
now reaches P0326. The supertrait example still stops at P0300.

Default calls pass the trait argument's evidence before the method
argument's evidence. A generic caller with `A: Value, T: Pick<A>` and a
concrete receiver both check. With only `T: Pick<u32>`, the solver can
still select an assumed bound on u32 that has no slot in the caller.

Keep this issue open for forwarding the digest proof. When the helper
is called at `H = Self::Output`, the known fact still mentions the free
`H::Hasher` dictionary. Lean's `evDict` and Rust's `ev_dict` handle
bound evidence on a parameter only. A projected receiver needs a checked
projection from the owning interface witness, with the same field as the
contract uses. Neither accepting an arbitrary witness nor skipping the
proof of the guarantee is sound. Retain the two checked bodies meanwhile.
