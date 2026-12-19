# RFC 0075: Exact equivalence on logical values

- **Status:** draft
- **Issue:** issues/exact-equivalence.md
- **Supersedes:** none

## Summary

Add `std::logical::ExactEquiv: Equiv`. A proof of `a == b` on an
`ExactEquiv` type also proves `a === b`. Keep existing operators and
the explicit model derives of `gen.derive.model.relations`.

## Motivation

A record may compare just its key. Matching keys do not justify replacing
one record with another in a proof about their names. A generic proof
about every field needs a stronger bound than reflexivity.

## Design

```
use std::logical::{PartialEquiv, Equiv, ExactEquiv};
#[derive(Logical, Copy, PartialEquiv, Equiv, ExactEquiv)]
struct Point { x: Nat, y: Nat }
```

Every type has a model. Sameness (`===`) is always available in logic.
Logical `==` requires a symmetric, transitive `PartialEquiv` relation.
`Equiv` adds reflexivity, so sameness already implies equivalence.
`ExactEquiv` requires the converse. Derive it only for structural
relations whose components are exact. No runtime method is added.

A caller converts a proof before rewriting. The existing `rewrite`
syntax still takes sameness or a biconditional (`logic.eq`).

```
logic fn exact<T: Logical + Copy + ExactEquiv>(
    a: T, b: T, h: @(a == b)
) -> @(a === b) { h }
```

The prototype checks structural derives and a restricted set of
handwritten relations by construction. General handwritten proofs
remain outside this implementation. A compiler must reject a law
it cannot establish, including an empty marker on a coarser relation.

## Rules

| Rule | Examples |
|---|---|
| `gen.std.exact-equiv` | `litmus/gen-std/exact-point.accept.prvb`, `litmus/gen-std/exact-key.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `PartialEq` requires `PartialEquiv` on the model and `Eq` requires `Equiv`. Neither implies exactness. |
| Contracts, logic and proofs | Substitution through `==` requires exactness or a separate proof of sameness. |
| Ownership and permissions | No copying or new permissions. |
| Erasure and runtime behavior | Proofs erase. Runtime comparison still calls `eq`. |
| Modules, compilation and caching | The bound is part of the public signature. Existing coherence applies. |
| C interoperability | No ABI change. |
| Diagnostics | Reject missing evidence or an unjustified exactness claim. |
| Trust model and Lean model | Check evidence before substitution. No axiom or new Core primitive. |

## Alternatives

Always falling back to sameness silently changes existing contracts when
an implementation is added. Requiring every `Equiv` to be exact excludes
key-based relations.

## Prior art

[Rust Eq](https://doc.rust-lang.org/std/cmp/trait.Eq.html) adds
reflexivity to partial equality. It gives no logical substitution rule.

## Unresolved questions

[Decision A1](../../issues/exact-equivalence.md) covers the new bound.
Test scalar and structural evidence, then check generic proof use and
rejection of a relation that ignores a field before adoption.
