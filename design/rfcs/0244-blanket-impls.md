# RFC 0244: Blanket implementations by header

- **Status:** draft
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

[Proposed text](../../spec/244-proposed-blanket-impls.md) retains the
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

### Why search ends

Keep RFC 0044's strict steps. For a blanket only, also allow a plain
bound on the very same receiver with a non-growing whole goal. If it
doesn't already decrease, draw an edge from implemented trait to required
trait. Reject cycles of these edges. In particular `T: Iterator` works
for `Itertools` unless there is a path back. The ordinary equal-size
`Wrap<T>` rejection in RFC 0044 stays.

Order steps by receiver size, whole goal size, then longest remaining
edge path. The occurrence tests preserve the size inequalities under
substitution. Every strict bound or associated definition decreases
one of the first two coordinates. Every tie decreases the third.
Scope expansion is separately acyclic and branching is finite.
RFC 0099 is still marked proposed. Preserve Nikhil's projected-bounds
decision and its implemented limits, including counting plain steps
under a projection. Between counted steps the argument above applies.

`impl<T,U> Into<U> for T where U: From<T>` exchanges receivers.
Reject it for now. In a separate program pair the swap with `impl<X,Y> From<Wrap<Wrap<X>>>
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
evidence, even inside another projection. Preserve the existing checks
against circular requirements and laws.

This revises RFC 0089 G6. At `U: A + B` there can be two open terms,
the dictionary parameter for `B` and the blanket witness built from
`A`. Prefer the bound. Do not equate those logical terms by fiat.
After closing substitution, any valid evidence for that application
must use the same head. Its arguments are fixed by the application
and its premises agree recursively by induction on finite evidence.
Check that property on diamonds and substitutions in the model.

The trusted change is in Core's validation, substitution and normalization
of this evidence, including the termination check. Elaboration still
chooses and supplies it. No new axiom, trusted function or unchecked
dictionary is proposed.

## Rules

| Rule | Examples |
|---|---|
| `gen.impl.no-blanket` | `litmus-packages/blanket/diagonal.accept.json`, `litmus-packages/blanket/bounds.reject.json`, `litmus-packages/blanket/module.accept.json`, `litmus-packages/blanket/sibling.reject.json`, `litmus-packages/blanket/linear.accept.json`, `litmus-packages/blanket/discard.reject.json` |
| `gen.impl.coherence` | `litmus-packages/blanket/diagonal.accept.json`, `litmus-packages/blanket/diagonal-hit.reject.json`, `litmus-packages/blanket/bounds.reject.json`, `litmus-packages/blanket/outputs.reject.json`, `litmus-packages/blanket/const-param.accept.json`, `litmus-packages/blanket/const-overlap.reject.json` |
| `core.check.impl.founded` | `litmus-packages/blanket/projection-head.reject.json`, `litmus-packages/blanket/chain.accept.json`, `litmus-packages/blanket/cycle.reject.json`, `litmus-packages/blanket/swap.reject.json`, `litmus-packages/blanket/growth.reject.json`, `litmus-packages/blanket/self-cycle.reject.json`, `litmus-packages/blanket/strict-return.accept.json` |
| `gen.impl.const` | `litmus-packages/blanket/const-param.accept.json`, `litmus-packages/blanket/const-value.reject.json` |
| `mod.coherence` | `litmus-packages/blanket/downstream.accept.json`, `litmus-packages/blanket/downstream-hit.reject.json`, `litmus-packages/blanket/uncovered.reject.json` |
| `core.check.evidence` | `litmus-packages/blanket/bound.accept.json`, `litmus-packages/blanket/missing.reject.json`, `litmus-packages/blanket/concrete-bound.accept.json`, `litmus-packages/blanket/abstract-item.accept.json`, `litmus-packages/blanket/item-missing.reject.json` |
| `core.check.trait` | `litmus-packages/blanket/bound.accept.json`, `litmus-packages/blanket/missing.reject.json`, `litmus-packages/blanket/super.accept.json`, `litmus-packages/blanket/super-missing.reject.json` |
| `core.ty.assoc` | `litmus-packages/blanket/projection.accept.json`, `litmus-packages/blanket/wrong-output.reject.json` |
| `gen.any.no-impl` | `litmus-packages/blanket/packed.accept.json`, `litmus-packages/blanket/hidden.reject.json` |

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

## Unresolved questions

[Choices for Nikhil](../../issues/blanket-impls.md) block the build.
The examples are design fixtures. Check Lean litmus and random mutants,
then compare focused kernel verdicts and source results, including
missing premises and incorrect outputs. Measure full checks and warm
insertion, header, body and unrelated edits against main at several
sizes. Compare with fresh results and enforce work budgets with a
changed dependency as a negative control.
