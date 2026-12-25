# RFC 0072: Implementations for the structural model of a type

- **Status:** accepted
- **Issue:** issues/model-heads.md
- **Supersedes:** none

## Summary

A trait may be implemented for the structural model of a struct or enum:
`impl<T: Ordered> Before for ModelOf<Maybe<T>>`. In the head of an
implementation such a model counts as a type of its own, not as an
associated type. Today the compiler allows this for five traits it knows
by name: `PartialEquiv`, `Equiv`, `ExactEquiv`, `DecidableEq` and
`TotalOrder`. This RFC replaces that list by one rule for every trait.

The owner agreed to such implementations on 2026-12-13 (issue M1), and
accepted this RFC with M2 to M5 on 2026-12-25
([record](../decisions/traits-on-structural-models.md)). The rule for the
traits on that list was built before that.

## Motivation

Logical code sees a run-time type through its model, so a property of
values in contracts is a trait on models. The standard library says when
two `Option`s are equal that way:

```
impl<T: ?Discard + PartialEq> PartialEquiv for ModelOf<Option<T>> { .. }
```

A program cannot do the same with a trait of its own:

```
enum Maybe<T> { Nothing, Just(T) }

trait Before: Logical { logic fn before(a: Self, b: Self) -> Prop; }

impl<T: Ordered> Before for ModelOf<Maybe<T>> {   // P0236 today
    logic fn before(a: Self, b: Self) -> Prop {
        match a {
            Maybe::Nothing => match b { Maybe::Nothing => False, Maybe::Just(_) => true === true },
            Maybe::Just(x) => match b { Maybe::Nothing => False, Maybe::Just(y) => <ModelOf<T> as Before>::before(x, y) },
        }
    }
}
```

`ModelOf<S>` is written as the associated type `<S as Model>::M`, and a head
names no associated type (RFC 0044). The same error meets `Sum`, the trait
behind `+` in logical code, on the model of a program's own struct. The
error comes from the trait's name, not from anything about the
implementation: with `PartialEquiv` in place of `Before` it is accepted.

## Design

```
impl<T: Ordered> Before for ModelOf<Maybe<T>> { .. }   // accepted
impl<T> Tag for ModelOf<Pair<T, T>> { .. }             // accepted
impl Tag for ModelOf<Pair<u8, bool>> { .. }            // accepted beside it: no pair is both
impl Tag for ModelOf<Pair<u8, u8>> { .. }              // rejected: overlaps Pair<T, T>
impl<T> Sum for ModelOf<Mine<T>> { .. }                // accepted: Mine is this crate's
impl<T> Sum for ModelOf<Option<T>> { .. }              // rejected outside std
impl Tag for ModelOf<Meters> { .. }                    // rejected: Meters has a written model
impl<T> Tag for ModelOf<T> { .. }                      // rejected: any logical type may be the model of T
impl Tag for ModelOf<bool> { .. }                      // rejected: not a struct or an enum
```

- **What counts.** `ModelOf<S<B..>>` for a struct or enum `S` that
  implements no `Model`. `B..` are any types a head may name (M3).
- **Where.** Anywhere in a head: the receiver or a trait argument (M5).
  `Sum<Rhs = Self>` needs the second, because its argument is the receiver.
- **Written models.** If `S` implements `Model`, `ModelOf<S>` is the type
  written there. The head is an error; implement the trait for that type
  (M2).
- **Matching.** `ModelOf<S<B..>>` is an instance of `ModelOf<S<C..>>`
  exactly when `S<B..>` is an instance of `S<C..>`, and of nothing else.
  Overlap of two models is overlap of the types inside them. A model never
  overlaps another type, because a structural model is a type distinct from
  every written one.
- **Termination.** Its size is that of `S<B..>` and one more. The bounds
  then go below the head by RFC 0044's rule, unchanged.
- **Orphans.** It is local exactly when `S` is, and covers type parameters
  as `S<B..>` does (M4).
- **Unchanged.** The bounds of an implementation follow RFC 0044 and RFC
  0099. A type parameter's model `ModelOf<T>` stays abstract.

## Rules

| Rule | Examples |
|---|---|
| `core.check.impl.founded` | `litmus/gen-impl/model-head.accept.prvb`, `litmus/gen-impl/model-head-arguments.accept.prvb`, `litmus/gen-impl/model-head-written-model.reject.prvb`, `litmus/gen-impl/model-head-parameter.reject.prvb` |
| `gen.impl.coherence` | `litmus/gen-impl/model-head.accept.prvb`, `litmus/gen-impl/model-head-arguments.accept.prvb`, `litmus/gen-impl/model-head-overlap.reject.prvb` |
| `mod.coherence.orphan` | `litmus/gen-impl/model-head-local.accept.prvb`, `litmus/gen-impl/model-head-foreign.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | The solver treats the structural model of a struct or enum as a type with a head of its own, for every trait |
| Contracts, logic and proofs | A program's own logical traits, and the operators of logical code, work on the models of its structs and enums |
| Ownership and permissions | None: model types are logical |
| Erasure and runtime behavior | None: the members are logic functions or erased |
| Modules, compilation and caching | Such an implementation belongs with `S` for the orphan rule and is recorded with `S`'s implementations |
| C interoperability | None |
| Diagnostics | P0236 for a written, parameter's or primitive type's model; P0235 for overlap; P0109 for a foreign type |
| Trust model and Lean model | The core checks implementations as before. The compiler's list of trait names goes away |

## Alternatives

- **Keep the list.** Every new logical trait of the standard library is
  another name in the compiler, and a program's own traits never qualify.
- **Distinct type parameters only** (M3 a), as first agreed:
  `ModelOf<Pair<T, T>>` would be an error. It is a second rule beside the one
  for ordinary heads, and it would reject implementations of `PartialEquiv`
  that the compiler accepts and tests today.
- **Allow any associated type in a head.** Unsound for termination and
  coherence: `<T as Tr>::N` may be any type. A structural model is
  determined by `S<B..>` alone.

## Prior art

Lean and Coq attach instances to inductive types directly; the logical
enum here is that inductive, reached through its run-time type's name.

## Unresolved questions

None. M3 replaces what was agreed on 2026-12-13, distinct type parameters
only.

What has been run: a local trial of the general rule on the compiler of
2026-12-24, not part of this change. With it, the five examples that only
write heads gave the outcomes above. The two that also call such an
implementation (`model-head.accept`, `model-head-arguments.accept`) had
their heads accepted and stopped at the call, whose implementation the
solver does not find yet.

Implementation sequence (build PRs, after acceptance):

1. The head check, the orphan rule and the resolver's module rule apply to
   every trait, and the list of names in them goes away; the Lean type
   reference follows.
2. The solver finds these implementations at calls, for receivers and trait
   arguments, in the compiler and in the Lean type reference.
