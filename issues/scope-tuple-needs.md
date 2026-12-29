# When does a tuple scope combine shared and mutable requests for the same permission?

- **Kind:** decision
- **Status:** closed
- **Closed by:** [owner decision](../design/decisions/tuple-scope-combines-known-needs.md) recorded in RFC 0185
- **Rules:** `ops.using.needs`, `gen.scope.tuple`, `gen.trait.perm.modes`, `perm.merged`

## Question

Suppose scope `A` needs `&J`, scope `B` needs `&mut J`, and neither
holds a permission across the body. A caller has one mutable `J`.
For `using (a, b)`, each component finds its arguments independently.
For `using t` with one place `t: (A, B)`, the tuple implements `Scope`.
What are its exact `Needs` and `NeedsMut` when the component types
are known, and what can a generic caller assume?

[RFC 0150](../spec/150-proposed-waiting-and-fibers.md) says to count
each permission once with `Merged`. Under [RFC 0049](../spec/49-proposed-drop-contracts.md)
the sides of one mutable `Merged` may use the same place. Two different
entries cannot share it if one borrows it mutably. The trait rule says
to put a known mixed request in `NeedsMut` alone. It also gives a
generic construction using a tuple for shared requests and `Merged`
for mutable requests. A generic implementation cannot in general tell
that a shared request of one component is also a mutable request of another.

## Options

1. Define the associated types by normalization of the component
   requirements, as for derived `Drop`. Omit from `Needs` parts covered
   by `NeedsMut`. Keep the tuple projection abstract while overlap is
   unknown. For the concrete pair above, `Needs = ()` and `NeedsMut = J`.
   One mutable `J` suffices. I recommend this because it preserves the
   mixed-mode rule when the types are known. The generic caller must
   carry the projection or prove the equality it needs.
2. Always give the generic structural types, a tuple for shared
   requirements and a right-nested `Merged` for mutable ones. This makes
   the equations available without knowing the parts. The concrete pair
   above needs two places. This would require clarifying the mixed-mode
   instruction and what counting once means in RFC 0150.

Both options keep [two associated types](../design/decisions/borrowed-permissions-are-stated-in-two-types.md)
and [one permission for two mutable sides](../design/decisions/two-parts-may-need-one-permission.md).
Neither changes the [separate tuple of Holds](../design/decisions/rfc-0150-accepted.md).
The same type must result for a concrete pair regardless of the route
by which the caller learned its types.

## Log

### 2026-12-28, checking scope permissions on PR #933

Lean checks the two candidate call shapes against the same permission
store. Keeping both entries fails. Keeping only the mutable request
succeeds. The two-place head also succeeds. Two mutable sides can reuse
one place, while two separate `Holds` slots cannot. The proof leaves
the choice of associated types open.

### 2026-12-28, owner decision

The owner chose option 1. Combine known overlap into `NeedsMut` alone.
When the overlap is unknown the tuple projection stays abstract.
[RFC 0183](../design/rfcs/0185-tuple-scope-needs.md) records the rule.

### 2026-12-29, RFC numbering

PR #920 also uses 0183. The record in this PR now has number 0185.
Only the number and links changed.
