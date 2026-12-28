# RFC 0183: Combining permissions for a tuple scope

- **Status:** accepted
- **Issue:** issues/scope-tuple-needs.md
- **Supersedes:** none

## Summary

The [owner decision](../decisions/tuple-scope-combines-known-needs.md)
clarifies [the tuple case of `ops.using.needs`](../../spec/150-proposed-waiting-and-fibers.md).
One mutable permission serves a component that reads it and one that
changes it. A generic projection whose overlap is unknown stays abstract.

## Motivation

A caller has one mutable journal. Scope `A` reads the journal at entry
and exit. Scope `B` updates it. In `using (a, b)` the two components
make separate calls. A function taking a single `S: Scope` can also
enter a tuple place. The built-in implementation for `S = (A, B)`
needs one mutable journal to make the same calls in sequence.

## Design

Use the part and side construction of
[`values.drop.derive`](../../spec/49-proposed-drop-contracts.md)
in component order. This uses the requirements declared by the scopes,
independently of whether the component types implement `Drop`.
A part of a mutable side also supplies the shared uses of that part.
Keep simultaneous parts together. Distinct mutable sides can share a
place as `perm.merged` permits. The `Holds` type remains the tuple of
the component types in order, including empty positions.

| Requirements of A and B | Tuple Needs | Tuple NeedsMut |
|---|---|---|
| A reads J and B changes J | `()` | `J` |
| A reads J and B changes K, known distinct | `J` | `K` |
| A reads J and B changes J and K together | `()` | `(J, K)` |
| A reads J and B's mutable parts could include J | The projection stays abstract | Apply the side rules to the extent the types determine them |

In the last row a generic body cannot assume that the shared projection
is `J` or that it is `()`. It can pass on the projected requirements.
Once the components determine the answer, reducing the projection
gives the same result as forming the concrete tuple directly.

## Rules

| Rule | Examples |
|---|---|
| `ops.using.needs` | `litmus-packages/tuple-scope-needs/one-mutable.accept.json`, `litmus-packages/tuple-scope-needs/shared-only.reject.json`, `litmus-packages/tuple-scope-needs/known-types.accept.json`, `litmus-packages/tuple-scope-needs/still-abstract.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Associated equalities use known parts. An unknown overlap leaves the affected projection opaque. |
| Contracts, logic and proofs | The tuple implementation borrows the journal shared for A and mutably for B, in separate calls. |
| Ownership and permissions | No lending the same mutable place to two positions that must be held simultaneously. |
| Erasure and runtime behavior | Existing argument and erasure rules apply to the combined types. |
| Modules, compilation and caching | A caller uses the declared component requirements. It needs no implementation bodies. |
| C interoperability | No change. |
| Diagnostics | A shared-only caller lacks the required mutable permission. An unsupported equality fails as an associated type constraint. |
| Trust model and Lean model | No new trust. The formalization can compare a projection resolved through known equalities to a direct concrete tuple. |

## Alternatives

Always exposing a tuple for shared parts and a `Merged` for mutable
parts would make generic projection easy. The concrete example would
then need a second journal because the shared entry and the mutable
entry could not use one place. Always assuming overlap would discard
a real requirement for two distinct permissions.

## Prior art

The derived destructor in RFC 0049 already combines requirements
for sequential calls while preserving simultaneous parts on a side.

## Unresolved questions

None for this decision. The chapter retains the independent lookup
rule for a head that lists several places.
