# RFC 0188: Equality of logical structures from their data

- **Status:** proposed
- **Issue:** issues/logical-extensionality.md
- **Supersedes:** none

## Summary

Extend the direct fact step of RFC 0104 for strict equality. Produce an
ordinary checked proof. Preserve the meaning of equality and the
existing proof irrelevance rules. This proposal concerns source proof
construction only.

## Motivation

```proverb-loose
#[derive(Logical)]
struct Positive { n: Nat, pos: @(0 < n) }

logic fn equal(a: Positive, b: Positive, h: @(a.n === b.n)) -> @(a === b) {
    _
}
```

The library author who packages a list with its length bound currently
has to quantify over proofs, transport that quantified claim using
`subst`, then apply it to the other certificate. The payload equation
already determines the entire proof. Adding an independently chosen tag
should force the author to account for that tag.

## Design

[The proposed rule](../../spec/188-proposed-logical-extensionality.md)
uses written field equations in the orientation of the goal. In a
`Window { lo, hi, valid: @(lo <= hi) }` both endpoints matter. Proving
the endpoints in the caller, even in reverse declaration order, suffices.
A reverse equation can be turned around with `sym`. A proof about a
second proof remains evidence. A predicate value is data.

Read the constructor telescope of the goal type once. Index candidate
facts by receiver and field ordinal. Reject a missing ordinal. For fixed
data `xs` form the proposition that reconstructing the left side from
`xs` and *any* well-typed certificates gives the left side. Reflexivity
and proof irrelevance discharge that proposition at the original data.
Transport along the equations and supply the right certificates.
Do not synthesize a proof that an unchecked set of fields is valid.

No reverse index of all structs, recursive goals, case splitting,
definition search or permutations of facts. Limit the step to 16 fields total, checked before constructing any
projections. This bounds the number of reconstruction states per goal and
the width of each state independently of user input. Scan facts once,
at most 16 exact comparisons per candidate. A larger struct can use
explicit substitution or a library theorem. The ceiling is a proposed
compile-time tradeoff, not a limit on struct declarations. A build must test wide structs and
negative cases, especially a missing last fact, before enabling it.

## Rules

| Rule | Examples |
|---|---|
| `logic.hole.struct` | `litmus/logical-ext/whole.accept.prvb`, `litmus/logical-ext/missing.reject.prvb`, `litmus/logical-ext/refined.accept.prvb`, `litmus/logical-ext/tag.reject.prvb`, `litmus/logical-ext/predicate.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | One nonrecursive logical struct instantiation. No change to trait selection. |
| Contracts, logic and proofs | Extends the fact step in RFC 0104. Keeps `===` distinct from user equality. |
| Ownership and permissions | No access to resources or runtime places. |
| Erasure and runtime behavior | Generated proofs erase. |
| Modules, compilation and caching | Depend on the field telescope. No private projections become public. |
| C interoperability | No ABI change. |
| Diagnostics | Existing P0312 on a failed hole. Report a missing field only if visible. |
| Trust model and Lean model | Existing structure eta, equality elimination and proof irrelevance. Core checks every generated term. |

## Interaction with the existing rejection

[RFC 0104](../decisions/rfc-0104-accepted.md) has a [decided
example](../../litmus-packages/proof-holes/record-by-its-fields.reject.json)
where `Pair` has two data fields and no proof. The hole fails even when
the caller supplies both field equations. Applying this proposal to
every logical structure would reverse that expectation.

The draft build exercises the case with at least one stored proof.
All five examples for `logic.hole.struct` carry one.
Keep the plain `Pair` rejection until the owner decides the broader
case. Extending the rule to plain records would require updating that
example and recording the change to `logic.hole.goal` on acceptance.

## Alternatives

A generated named lemma makes the cost explicit but needs a public
signature and naming policy for every struct. Written substitution
avoids compiler work but duplicates the same argument in every bounded
view. Recursive extensionality would make the cost depend on the shape
of nested values. The one-layer rule lets callers compose steps themselves.

## Prior art

[Lean structures](https://lean-lang.org/doc/reference/latest/Type-Declarations/Structures/)
support fieldwise extensionality theorems. This proposal consumes facts
already present and requires no general tactic invocation.

## Unresolved questions

[The decision issue](../../issues/logical-extensionality.md) asks whether
to admit this fact step. No reversal, transitive closure or recursive
search is requested. Verify the four examples, a value of type `Prop`
and a nested value with no whole-field equation. Measure failed and
successful goals. The examples are proposed outcomes.
