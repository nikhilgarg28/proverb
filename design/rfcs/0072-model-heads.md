# RFC 0072: Implementations for the structural model of a type

- **Status:** proposed
- **Issue:** issues/model-heads.md
- **Supersedes:** none

## Summary

A trait may be implemented for the structural model of a struct or enum:
`impl<T: PartialOrd> PartialOrder for ModelOf<Option<T>>`. Such a *model
head* `ModelOf<S<P..>>` is allowed when `S` has no written `Model`
implementation and `P..` are distinct type parameters. It is matched as a
type of its own, keyed by `S`. Today a head may name no associated type
(RFC 0044), and `ModelOf<..>` is one, so the standard library can order
`Option<T>` itself but not its model, which is what `<` in logical code
compares.

The owner agreed to this on 2026-12-13 (issue M1, M3), in the thread
building the standard library's comparison contracts.

## Motivation

`PartialOrd` requires `where ModelOf<Self>: PartialOrder`: the logical
order that `<` means in contracts is an order on models. For `u32` the
model is `Nat`, which has its order. For `Option<T>` the model is the
structural model, a logical enum with `None` and `Some` whose payload is
`ModelOf<T>`. Nothing can give it `PartialOrder` today:

```
impl<T: PartialOrd> PartialOrder for ModelOf<Option<T>> {   // P0236 today
    logic fn lt(a: Self, b: Self) -> Prop {
        match a {
            None => match b { None => false, Some(_) => true },
            Some(x) => match b { None => false, Some(y) => x < y },
        }
    }
    ..
}
```

The library's current stopgap orders `Option<T>` instead, the wrong type,
and `impl<T: PartialOrd> PartialOrd for Option<T>` then fails its own
requirement `ModelOf<Option<T>>: PartialOrder` (P0225).

## Design

```
enum Maybe<T> { Nothing, Just(T) }
struct Meters { mm: u64 }
impl Model for Meters { type M = Nat; logic fn model(self) -> Nat { self.mm } }

impl<T: Ordered> Before for ModelOf<Maybe<T>> { .. }   // accepted
impl Tag for ModelOf<Meters> { .. }                    // rejected: Meters's model is the written Nat
impl<T> Tag for ModelOf<Pair<T, T>> { .. }             // rejected: repeated parameter
impl Tag for ModelOf<Wrap<u8>> { .. }                  // rejected: not a parameter
impl<U> Tag for ModelOf<Wrap<U>> { .. }                // rejected beside impl<T> Tag for ModelOf<Wrap<T>>: overlap
impl<T> Sum for ModelOf<Option<T>> { .. }              // rejected outside std: neither Sum nor Option is local
```

- **Form.** The head's receiver is `ModelOf<S<P..>>` for a struct or enum
  `S` and distinct type parameters `P..` of the implementation. Its trait
  arguments obey the rule unchanged: they name no associated type.
- **No written model.** If `S` implements `Model`, its model is the written
  type and `ModelOf<S<..>>` is not a structural model. The head is an
  error (P0236); implement the trait for the written model type (M2).
- **Matching.** A model head is a type of its own, keyed by `S`: the type
  `ModelOf<S<A..>>`, for any `A..`, is an instance of it, and nothing else
  is. The trait solver sees the projection `<S<A..> as Model>::M` with `S`
  structural as that type, not as a projection to reduce. Two model heads
  of one `S` and one trait overlap (P0235); a model head never overlaps a
  head that is not a model, since a structural model is a type distinct
  from every written one.
- **Termination.** The head's size is that of `S<P..>` and one more, and
  the bounds are below it by the existing rule: `T: PartialOrd` is smaller
  than `ModelOf<Option<T>>`.
- **Orphans.** A model head is local exactly when `S` is, and covers its
  parameters as `S<P..>` does (M4). The standard library writes the heads
  of its own types.
- **Unchanged.** A type parameter's model `ModelOf<T>` remains abstract; a
  bound `ModelOf<T>: Tr` in a `where` clause is still an error (it names an
  associated type); such a fact comes through a trait's `where` clause, as
  `PartialOrd` gives `ModelOf<T>: PartialOrder`.

## Rules

| Rule | Examples |
|---|---|
| `core.check.impl.founded` | `litmus/gen-impl/model-head.accept.prvb`, `litmus/gen-impl/model-head-written-model.reject.prvb`, `litmus/gen-impl/model-head-repeated-parameter.reject.prvb` |
| `gen.impl.coherence` | `litmus/gen-impl/model-head.accept.prvb`, `litmus/gen-impl/model-head-overlap.reject.prvb` |
| `mod.coherence.orphan` | `litmus/gen-impl/model-head-local.accept.prvb`, `litmus/gen-impl/model-head-foreign.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | A structural model gains implementations; the solver treats `ModelOf<S<..>>` of a structural `S` as a type with head `S` |
| Contracts, logic and proofs | Logical operators on models (`<` through `PartialOrder`) work on models of structs and enums; the order is the library's, written in Proverb |
| Ownership and permissions | None: model types are logical |
| Erasure and runtime behavior | None: the members are logic functions or erased |
| Modules, compilation and caching | A model head belongs with `S` for the orphan rule and is recorded with `S`'s implementations |
| C interoperability | None |
| Diagnostics | P0236 for a written-model or non-parameter head; P0235 for overlap; P0109 for a foreign head |
| Trust model and Lean model | Lean first: the generic-declarations model gains a model-head constructor matched by `S`; the typer reference and the Rust solver follow |

## Alternatives

- **Order `Option<T>` instead of its model.** The library's stopgap. Wrong
  type: contracts compare models, and `PartialOrd`'s requirement is then
  unmet.
- **Give structural models built-in orders.** A language-chosen order for
  every enum; the owner prefers library code with `ModelOf` heads.
- **Allow any projection head.** Unsound for termination and coherence:
  `<T as Tr>::N` may be any type. Model heads are sound because a
  structural model is determined by `S` alone.

## Prior art

Lean and Coq attach instances to inductive types directly; the logical
enum here is that inductive, reached through its run-time type's name.

## Unresolved questions

M2 and M4 are recommended (a). Otherwise only acceptance.

Implementation sequence (build PRs, after acceptance):

1. Lean generic-declarations model: a model-head pattern keyed by `S`,
   its matching, overlap and size.
2. Rust core generics (`matching.rs`) and the type checker's solver
   encoding and `founded.rs` head check, with the Lean type reference;
   lean-compare at 0.
3. The standard library's `Option` and `Result` order on models; the
   examples run.
