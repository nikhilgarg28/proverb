# RFC 0177: Cloning a Copy value preserves its snapshot

- **Status:** accepted
- **Issue:** issues/clone-copy-contract.md
- **Supersedes:** none

## Summary

Every Clone preserves the model. A Copy clone additionally preserves
the snapshot. Express this with an implementation-defined relation on
snapshots and a required proof method under `where Self: Copy`, using
[RFC 0183](0183-guarded-methods.md). Keep the true default and the
existing rules for opening definitions.

## Motivation

A reading has a value and a tag. Its model retains only the value.
Rebuilding it with a fresh tag can preserve the model. On a Copy
reading, a caller may rely on retaining the original tag too.
The two results of one call let generic clients choose how much
evidence they need.

```proverb
use std::clone::Clone;

fn copy_clone<T: Clone + Copy>(x: &T) -> (r: T)
    gives(@(snap!(r) === snap!(x)))
{
    let y # (_same, link) = x.clone();
    let _exact: @(snap!(y) === snap!(x)) = T::copy_exact<{snap!(x)}, {snap!(y)}>(link);
    y
}
```

## Design

[Chapter 177](../../spec/177-proposed-clone-copy-snapshots.md)
gives the complete signature. A relation allows several valid
representations of one model, which is useful for an allocating clone.
Every implementation proves both model identity and its chosen
relation. A Copy implementation can choose snapshot identity and
return the relation proof itself in `copy_exact`. A relation admitting
two distinct snapshots cannot discharge that obligation.

The relation defaults to `true`. Under
[chapter 22](../../spec/22-logical-unfolding.md), an inherited body
stays opaque. The [owner chose](../decisions/clone-relation.md)
to repeat a trivial definition where needed. A non-Copy implementation
can then open its own body in its contract. Retain the true default
even while this repetition is needed. Revisit it when RFC 0063 lands.

A wrapper with an unresolved Copy condition still owes the law. The
method may use the evidence its condition supplies. This rule neither
invents a component bound nor promises a derive for every wrapper.

A generic client promising only model identity can return `x.clone()`
directly. For snapshot identity, the example binds the second proof
and applies the law. The shorter call `T::copy_exact(link)` works too.
[RFC 0088](0088-proof-argument-inference.md) lets the elaborator infer
the two snapshot arguments from `link`. Inferring those arguments is
separate from choosing to apply a law. This contract makes no promise
that returning `x.clone()` alone will establish snapshot identity.

On the library stack providing `std::clone::clone_from` (PR #949),
the helper forwards both facts. A caller under a bound uses the
declared relation. A direct call to a concrete member can instead see
an expanded proposition in its written signature (chapter 41).
Passing a law to a generic caller uses the checked adapter for that
signature. The `clone-from` case applies the law generically.

## Rules

| Rule | Examples |
|---|---|
| `gen.std` | `litmus-packages/clone-contract/model-alone.reject.json`, `litmus-packages/clone-contract/model.accept.json` |
| `gen.std.clone.copy` | `litmus-packages/clone-contract/clone-from.accept.json`, `litmus-packages/clone-contract/copy-bound.accept.json`, `litmus-packages/clone-contract/copy-explicit.accept.json`, `litmus-packages/clone-contract/missing-bound.reject.json`, `litmus-packages/clone-contract/move-only.accept.json`, `litmus-packages/clone-contract/tag.accept.json`, `litmus-packages/clone-contract/tag.reject.json`, `litmus-packages/clone-contract/value.reject.json`, `litmus-packages/clone-contract/inherited.reject.json`, `litmus-packages/clone-contract/law.reject.json`, `litmus-packages/clone-contract/omitted-guard.reject.json`, `litmus-packages/clone-contract/weak.reject.json` |

## Reworded rules

| Rule |
|---|
| `text.lit.trait` |

The informative owned-text paragraph following this rule uses the
[one allocator-generic string](../decisions/one-owned-string.md).
For example, a clone of owned text could preserve the bytes and use
a different buffer. The literal rule itself is unchanged. This example
does not require a `Clone` implementation for every allocator.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Ordinary Copy condition. Every override repeats it. No implicit Clone implementation or ExactClone trait. |
| Contracts, logic and proofs | Retain the first result. The second relates the same two snapshots used by the law. Update callers explicitly binding proof results. |
| Ownership and permissions | The guarantee concerns snapshots, independent of storage addresses and padding. Cloning a shared handle grants no new permission to read through it. |
| Erasure and runtime behavior | Both proofs erase. Each client clones once. |
| Modules, compilation and caching | This is a breaking signature change. Recheck all implementations, derived code and imported evidence, including omitted laws when Copy eligibility changes. |
| C interoperability | No new representation or calling convention. |
| Diagnostics | Existing errors cover a missing law, missing bound, unauthorized opening or failed proof. |
| Trust model and Lean model | Existing method and proof rules check the evidence. No built-in predicate, class certificate, axiom, or additional search step. |

## Alternatives

The [earlier draft](https://github.com/nikhilgarg28/proverb/tree/f121cdc9d)
proposed a built-in proposition for Copy membership. It required new
proof rules. Unconditional snapshot equality would rule out otherwise
valid changes of storage. A second cloning operation with a stronger
contract leaves the original operation unconstrained.

## Prior art

[Rust's Clone documentation](https://doc.rust-lang.org/std/clone/trait.Clone.html#how-can-i-implement-clone)
describes copying as the expected behavior of a Copy clone.
Proverb checks the relationship for each implementation.

## Unresolved questions

None for this contract. The ergonomics of opening inherited predicates
are tracked in [the default decision](../../issues/clone-inherited-predicate.md).
