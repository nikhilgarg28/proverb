# RFC 0244: Blanket implementations by header

- **Status:** accepted
- **Issue:** issues/blanket-impls.md
- **Supersedes:** none

## Summary

Nikhil's rule lets an impl use a bare type parameter as receiver.
The headers alone must show that no two implementations of the trait
can apply together. No new keyword, negative reasoning or specialization.

## Motivation

```rust
impl<I: Iterator> Itertools for I { /* … */ }
impl<T> From<T> for T { /* … */ }
impl From<u8> for u32 { /* … */ }
```

The last two would need the same `T` to be both `u8` and `u32`.
In contrast, `impl<I: Iterator> IntoIterator for I` overlaps
`impl<T> IntoIterator for Vec<T>` at `I = Vec<T>`, even if no vector
implements `Iterator` today.

## Design

[Chapter 244](../../spec/244-proposed-blanket-impls.md) retains the
existing rule identifiers. Unify the complete headers with separate
binders and an occurs check. Associated outputs never select. A projection
cannot occur in a head, except that RFC 0072's structural model is a
type in its own right. RFC 0138 still requires fresh, single-use const
parameters in heads. Values and logical indices cannot separate impls.

Keep RFC 0051's declaring-module boundary for a blanket. Even a local
argument in `impl<T> foreign::Tag<Local> for T` comes too late under
the ordered orphan test. With the diagonal `From` above, a dependent
crate can add `From<u8> for Local`. Adding `From<Local> for Local`
fails in the combined graph, even without a call. Two sibling crates
cannot both supply blankets for a shared trait. Resolve aliases and
deduplicate a shared declaration by identity before comparing.

Derives and direct closure impls compete like written heads. Keep
`Model` structural unless a particular type replaces it. For a type parameter, a method on a declared bound takes precedence over blankets. For concrete dot calls
`mod.method.clash` counts applicable methods. If only one blanket's
bounds hold, it wins. If an edit makes both hold, `x.count()` becomes
ambiguous. Write `First::count(&x)` to pin the choice.

### Why search ends

A blanket may now ask for `T: Into<Error>` or forward an item with
`impl<I: Iterator> Stream for I { type Item = I::Item; }`. Both keep the
receiver. Include ordinary non-shrinking receiver steps too. Otherwise
a downstream impl shrinking only its arguments could take the search
back to the first trait. See the [graph rule](../../spec/244-proposed-blanket-impls.md#search).

Order goals lexicographically by receiver size, rank of the trait's
strongly connected component (longest outgoing path in the condensation),
then whole goal size. A smaller receiver wins unconditionally. Otherwise
an edge leaving a component lowers rank. Inside a component no edge can
use the new allowance, so RFC 0044 lowers the whole size. Its occurrence
test preserves those comparisons under substitution. The assertion about
whole size concerns search and normalization steps. Trait requirements
expand separately along an acyclic hierarchy. Branching is finite.
RFC 0099 is still marked proposed. Preserve Nikhil's projected-bounds
decision and its implemented limits, including counting plain steps
under a projection. Between counted steps the argument above applies.

`impl<T,U> Into<U> for T where U: From<T>` exchanges receivers.
Reject it for now. A blanket implementation may put plain trait bounds
only on its implemented parameter. This also rules out
`impl<T: A, X: A> B<X> for T {}` even when `A` has no requirements
and the search would end. The first bound is on `T`. The second is on
`X`, which is only a trait argument.

In a separate program pair the swap with `impl<X,Y> From<Wrap<Wrap<X>>>
for Wrap<Y> where Y: Into<Wrap<Wrap<Wrap<X>>>>`. That second step
shrinks its receiver but can grow its argument. Write W² and W³ for
two and three wraps. Then
`W²<u8>: Into<W³<u8>>` asks for `W³<u8>: From<W²<u8>>`, which
asks for the original goal. A graph of swaps alone misses that loop.

RFC 0234 keeps Rust blanket instances concrete. Generic
bridge callers continue to state the bound they use.

### What Core checks

Given `impl<T: A> B for T`, a caller with `U: A` can pass evidence of
`U: B` consisting of the impl name, `U`, and its proof of `U: A`.
RFC 0089's abstract-receiver guard changes. The independent overlap
check and every premise check remain. A substitution for `U` carries
its evidence into the same checked declaration. Uniqueness prevents a
different impl or associated definition from taking over. A bare bound
doesn't reveal an output. Reduction via a named impl requires its
evidence, even inside another projection.
A finite proof tree alone is insufficient. With `trait A: B {}` and
`impl<T: A> B for T {}`, the graph rejects the blanket at declaration.
Otherwise `impl A for u8 {}` could supply its own premise beneath the
blanket and a law of B could prove itself. Include trait where clauses
even on models. Check actual evidence dependencies transitively too,
since a smaller receiver can hide a return path from the rank graph.
Without supertraits, mutually dependent proofs still have to pass
`logic.fn.total`. The [two laws](../../litmus-packages/blanket/law-body.reject.json)
call one another through the selected impls with no decrease.

Logic has no evidence variable for a bound on an associated type.
In [this example](../../litmus-packages/blanket/law-associated.reject.json),
the law of `F: Claim` would follow from `F::Out: Claim` and `u8::Out`
would be `u8`. Before allowing such calls, chapter 99 requires tracking
the dependencies. Include the associated bound in the trait graph and
the witness chosen for each definition in the grounding check, including
its nested premises. Otherwise the proof could use itself.

This revises RFC 0089 G6. At `U: A + B` there can be two open terms,
the dictionary parameter for `B` and the blanket witness built from
`A`. Prefer the bound. Consequently
`fn f<T: A + B>(x: <T as B>::Out) -> u32 { x }` gets a type mismatch
even if the blanket defines `Out = u32`. Write `B<Out = u32>` to expose it. Do not equate those logical terms by fiat.
After closing substitution, any valid evidence for that application
must use the same head. Its arguments are fixed by the application
and its premises agree recursively by induction on finite evidence.
Check that property on diamonds and substitutions in the model.

The trusted change is in Core's validation, substitution and normalization
of this evidence, including the termination check. Elaboration still
chooses and supplies it. No new axiom, trusted function or unchecked
dictionary is added.

## Rules

| Rule | Examples |
|---|---|
| `core.check.evidence` | `litmus-packages/blanket/evaluated.accept.json`, `litmus-packages/blanket/abstract-item.accept.json`, `litmus-packages/blanket/bound.accept.json`, `litmus-packages/blanket/concrete-bound.accept.json`, `litmus-packages/blanket/item-missing.reject.json`, `litmus-packages/blanket/missing.reject.json` |
| `life.lend` | `litmus/life-lend/shared-lending-runs.accept.prvb`, `litmus/life-lend/shared-scope-key.reject.prvb` |
| `mod.method.clash` | `litmus/blanket/bound-method.accept.prvb`, `litmus-packages/blanket/ambiguous.reject.json`, `litmus-packages/blanket/method.accept.json` |
| `core.ty.assoc` | `litmus-packages/blanket/bound-output.accept.json`, `litmus-packages/blanket/opaque-output.reject.json`, `litmus-packages/blanket/projection.accept.json`, `litmus-packages/blanket/wrong-output.reject.json` |
| `core.check.trait` | `litmus-packages/blanket/evaluated.accept.json`, `litmus-packages/blanket/bound.accept.json`, `litmus-packages/blanket/missing.reject.json`, `litmus-packages/blanket/super-missing.reject.json`, `litmus-packages/blanket/super.accept.json` |
| `gen.impl.no-blanket` | `litmus-packages/blanket/bounds.reject.json`, `litmus-packages/blanket/diagonal.accept.json`, `litmus-packages/blanket/discard.reject.json`, `litmus-packages/blanket/linear.accept.json`, `litmus-packages/blanket/model.reject.json`, `litmus-packages/blanket/module.accept.json`, `litmus-packages/blanket/sibling.reject.json` |
| `gen.impl.coherence` | `litmus-packages/blanket/bounds.reject.json`, `litmus-packages/blanket/const-overlap.reject.json`, `litmus-packages/blanket/const-param.accept.json`, `litmus-packages/blanket/diagonal-hit.reject.json`, `litmus-packages/blanket/diagonal.accept.json`, `litmus-packages/blanket/outputs.reject.json` |
| `core.check.impl.founded` | `litmus-packages/blanket/chain.accept.json`, `litmus-packages/blanket/cycle.reject.json`, `litmus-packages/blanket/growth.accept.json`, `litmus-packages/blanket/mixed-cycle.reject.json`, `litmus-packages/blanket/ordinary-return.reject.json`, `litmus-packages/blanket/other-parameter.reject.json`, `litmus-packages/blanket/projection-head.reject.json`, `litmus-packages/blanket/self-cycle.reject.json`, `litmus-packages/blanket/strict-return.accept.json`, `litmus-packages/blanket/swap.reject.json` |
| `gen.impl.const` | `litmus-packages/blanket/const-param.accept.json`, `litmus-packages/blanket/const-value.reject.json` |
| `mod.coherence` | `litmus-packages/blanket/downstream-hit.reject.json`, `litmus-packages/blanket/downstream.accept.json`, `litmus-packages/blanket/uncovered.reject.json` |
| `core.check.impl.founded.assoc` | `litmus-packages/blanket/forward.accept.json`, `litmus-packages/blanket/mixed-cycle.reject.json`, `litmus-packages/blanket/nested.reject.json` |
| `logic.fn.total` | `litmus-packages/blanket/grounded.accept.json`, `litmus-packages/blanket/law-body.reject.json`, `litmus-packages/blanket/law-associated.reject.json` |
| `core.check.trait.acyclic` | `litmus-packages/blanket/grounded.accept.json`, `litmus-packages/blanket/law-cycle.reject.json`, `litmus-packages/blanket/model-cycle.reject.json` |
| `gen.any.no-impl` | `litmus-packages/blanket/hidden.reject.json`, `litmus-packages/blanket/packed.accept.json`, `litmus-packages/blanket/opened.accept.json` |

## Reworded rules

The revision tables following these rules in chapters 49 and 51
describe the blanket restriction under `gen.impl.no-blanket`. The
rules on containers and module completeness keep their meaning.

| Rule |
|---|
| `mem.containers.drop` |
| `mod.spec.complete` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Defaults, bounds and supertraits use ordinary impl evidence. Per-type derives stay separate. |
| Contracts, logic and proofs | Check the same member contracts, dictionaries and laws. |
| Ownership and permissions | Plain `T` requires `Discard` and `Send`. Use `T: ?Discard + ?Send` for both lending traits, retaining their trusted bodies and `?Send` trait declarations. |
| Erasure and runtime behavior | Use the selected member as for any generic impl. No runtime search. |
| Modules, compilation and caching | See below. |
| C interoperability | Unchanged. |
| Diagnostics | Report both headers, the bound cycle or the unsatisfied premise at source. |
| Trust model and Lean model | Check named evidence at abstract receivers in Lean first, then Rust. |

Extend the existing per-trait index to bare receivers. Track failed
lookups too, including visible method names. On insertion, removal or
header edit, revisit old and new trait buckets, affected cycle paths and
dependent queries. Propagate changed answers, including projected types.
An ordinary runtime body edit invalidates that body and dependent code
generation. Logical bodies retain proof dependencies. Unrelated edits
leave trait work reusable.

## Alternatives

Keeping only per-type derivation loses extension traits. Testing whether
a bound can never hold would make coherence depend on negative facts.

## Prior art

RFC 0044 describes the Paterson conditions. Claude's Rust source tally
found 127 of 205 headers alone or disjoint. Its receiver filter kept
109 of those, before checking sizes or cycles.

## Decision

Nikhil [accepted RFC 0244](../decisions/rfc-0244-accepted.md) on 2027-01-01.
Keep the implementation in its trait’s module. Plain trait bounds may
only be on the implemented parameter, even when a bound on another
parameter could never lead back to the original goal.

## Unresolved questions

None.
