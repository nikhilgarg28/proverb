# RFC 0178: Compiler-checked bounds in trait requirements

- **Status:** superseded
- **Superseded by:** RFC 0183
- **Issue:** issues/whenever-class-guards.md
- **Supersedes:** none

## Summary

Amend RFC 0173's exclusion of class tests. A guard can use the same
positive, receiver-only bounds as a type parameter. The compiler still
decides which types meet its built-in bounds. Preserve the owner's
[explicit use decision](../decisions/explicit-whenever-use.md).

## Motivation

```proverb
trait Cloning {}
trait CopyClone: Cloning whenever Self: Copy {}
fn twice<T: CopyClone>(x: T) -> (T, T) { (x, x) }
```

Read the declaration from the anchor. Every implementation of
`Cloning` for a copyable type must supply `CopyClone`. The author can
put a stronger contract there. A consumer asks for `CopyClone` to use
that contract. This example introduces no library trait or law.

## Design

```proverb
trait RequiresCopy: Copy {}
struct Handle { id: u32 }
impl RequiresCopy for Handle {} // rejected because Handle is move-only
```

Accept positive type bounds on ordinary traits too. In M1-37 the
compiler lost the prerequisite, so the migration rejected the whole
declaration. Replace that expectation with the actual safety property.
Every implementation must discharge the requirement from its own head
and declared bounds. Generic consumers may rely on the requirement.

```proverb
trait Base<Q: ?Discard> {}
trait Mark {}
trait Extra<Q: ?Discard>: Base<Q> whenever Self: Mark + Copy, Q: Discard {}
```

1. Resolve each bound by identity. Accept the positive type bounds
   `Copy`, `Discard`, `Logical`, `Phantom`, `Literal` and `Closed`. Keep the syntax and
   receiver restrictions of RFC 0173. A relaxation like `?Discard`
   supplies no fact. A derive-only attribute such as `Ambient` supplies no bound. The
   anchor still needs an ordinary implementation owner.
2. Compare parameter declarations before applying the guards. Here Q
   ranges over possibly linear types for Base. Extra is required for
   discardable Q. At a use of Extra the caller must establish that bound
   on Q as usual. When the guard entails Discard, it replaces the
   relaxation inside Extra. The two requirements are never simultaneous.
   A provider must prove all its requirements, even for
   a head for which coverage would require nothing.
3. Carry these requirements through the same substitutions as ordinary
   guards. Reduce them by the existing rules on the resulting types.
   For example `Copy` entails `Discard`. A generic container declared
   copyable only for copyable fields places the corresponding bounds on
   those fields. Closedness follows the names of the substituted type.
   Keep unresolved projections conservative. Only a proven impossibility
   removes an obligation. For example, an open N in `[u8; N]` can
   become closed. Retain that requirement on N. The uniform index rule
   still excludes providers that constrain the index. A provider that
   cannot be written does not excuse a missing implementation.
   No synthetic class implementation participates
   in coherence, ownership or lookup.
4. A receiver bound supplies its prerequisites transitively. The converse
   is a coverage check on the anchor's owner. The caller with
   `T: Cloning + Copy` must still request `T: CopyClone` to call its methods.
   A transitive Closed bound has all the restrictions of a direct one,
   including those on hidden binders and a trait method's own parameters
   in chapter 25. Existing specialization and type level checks apply.
   No new dictionary, runtime test or implicit evidence search is needed.

## Rules

| Rule | Examples |
|---|---|
| `gen.trait.super` | `litmus/gen-trait/supertrait-bounds-generic-callers.accept.prvb`, `litmus/gen-trait/supertrait-bounds-generic-callers.reject.prvb` |
| `gen.whenever.guard` | `litmus-packages/whenever/copy-mixed.accept.json`, `litmus-packages/whenever/copy-query-unmet.reject.json`, `litmus-packages/whenever/copy-query.accept.json`, `litmus-packages/whenever/copy-receiver.accept.json`, `litmus-packages/whenever/copy-relaxed.reject.json`, `litmus-packages/whenever/copy-shadow.accept.json`, `litmus-packages/whenever/copy-unmet.reject.json` |
| `gen.whenever.regions` | `litmus-packages/whenever/closed-missing.reject.json`, `litmus-packages/whenever/closed-open.reject.json`, `litmus-packages/whenever/closed-provider.accept.json`, `litmus-packages/whenever/copy-empty.accept.json`, `litmus-packages/whenever/copy-missing.reject.json`, `litmus-packages/whenever/copy-mixed.accept.json`, `litmus-packages/whenever/copy-query.accept.json`, `litmus-packages/whenever/copy-receiver.accept.json`, `litmus-packages/whenever/discard-gap.reject.json`, `litmus-packages/whenever/literal-missing.reject.json`, `litmus-packages/whenever/logical-empty.accept.json`, `litmus-packages/whenever/phantom-missing.reject.json` |
| `gen.whenever.use` | `litmus-packages/whenever/copy-query-split.reject.json`, `litmus-packages/whenever/copy-query-use.accept.json`, `litmus-packages/whenever/copy-receiver.accept.json`, `litmus-packages/whenever/copy-split.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Use resolved bounds. Only the compiler derives built-in classes. |
| Contracts, logic and proofs | Existing proof obligations apply to each provider. No new axiom. |
| Ownership and permissions | Repeated use requires actual Copy evidence. A linear argument still has to be consumed. |
| Erasure and runtime behavior | Class evidence has no runtime representation. |
| Modules, compilation and caching | Recheck affected obligations on changes to fields, derives, guard bounds or implementations. Structural checks avoid enumerating built-in implementations. |
| C interoperability | No ABI change. |
| Diagnostics | Identify the unproved bound on a provider or the missing provider at its anchor. |
| Trust model and Lean model | No new trust. Preserve effective requirements on definitions and uses. Check coverage in the source reference. Core checks Copy and Discard at instantiation. Refuse unsupported evidence as required by `elab.evidence`. |

## Alternatives

A library marker duplicating Copy would need a separate completeness
rule. A special clone predicate would solve only the motivating example.
Spelling the clause `required whenever` would emphasize the obligation,
at the cost of changing source for the same rule. Keep `whenever` and
document the obligation from the anchor owner's point of view.

## Prior art

[Rust's Copy](https://doc.rust-lang.org/reference/special-types-and-traits.html#copy)
also admits bounds on a compiler-checked trait. Proverb reserves the
derivation for the compiler. RFC 0173 adds coverage at the anchor.

## Unresolved questions

Implicit use stays outside this change. Check both source implementations
against the package examples, then exercise generic calls, repeated use,
provider failures and changes to the subject's class in the build.
The examples here specify expected outcomes.
