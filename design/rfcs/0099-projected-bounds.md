# RFC 0099: Bounds on associated types in implementations

- **Status:** draft
- **Issue:** issues/projected-bounds.md
- **Supersedes:** none

## Summary

An implementation may require a trait of an associated type:
`impl<I: Source> Show for Wrap<I> where I::Item: Show`. RFC 0044 rejects
this today. The bounds RFC 0044 allows keep its guarantee that the search
ends, and are checked as today. Only the new bounds are counted while the
compiler searches, and a search that meets too many is an error.

This amends rule `core.check.impl.founded` of accepted RFC 0044 and its
decision that no limit on depth is a rule of the language. The owner agreed
to the direction on 2026-12-23, asking first that compile time not suffer.
Accepting this RFC authorizes the build. Nothing here is built, and the
examples have not been run against these rules.

## Motivation

Ordinary generic code needs these bounds. A type that holds an iterator and
one of its items can be cloned when both can:

```
struct Peekable<I: Iterator> { iter: I, peeked: Option<I::Item> }
impl<I: Iterator + Clone> Clone for Peekable<I> where I::Item: Clone { .. }
```

RFC 0044's answer is to name the item as a parameter, `Peekable<I, A>`. The
parameter then spreads to every type and function that holds one.

The same rule has needed an exception each time the standard library reached
for a model, because `ModelOf<T>` is itself an associated type,
`<T as Model>::M`: for the heads of model relations (RFC 0072), for the size
of a logical head (RFC 0089), and now for this, which RFC 0084 asks for:

```
impl<T: ?Discard + Eq> ExactEquiv for ModelOf<Option<T>>
where ModelOf<T>: ExactEquiv { .. }
```

Functions already accept `where I::Item: Show`, and traits accept
`where ModelOf<Self>: PartialEquiv`. Implementations are the exception.

## Design

A bound of an implementation is *plain* when it names no associated type.
Plain bounds obey RFC 0044 unchanged: each leads to a smaller goal. A bound
that names an associated type is *projected*, and may lead to any goal.

```
impl<I: Source> Show for Wrap<I> where I::Item: Show {}         // projected
impl<X: Show, I: Source<Item = X>> Show for Wrap<I> {}          // the same
impl<I: Source> Show for Flat<I>
where I::Item: Source, <I::Item as Source>::Item: Show {}       // nested
impl<T> P for Wrap<T> where Wrap<Wrap<T>>: P {}                 // error: plain, larger
impl<I, X: Show> Show for Wrap<I> {}                            // error: nothing fixes X
```

The second form shows how the first is compiled. Functions already turn
`I::Item` in a bound into a hidden parameter that `I: Source<Item = X>`
fixes, and implementations do the same.

A projected bound can make the search endless:

```
struct Loop {}
impl Source for Loop { type Item = Wrap<Loop>; }
// Wrap<Loop>: Show needs <Loop as Source>::Item: Show, which is Wrap<Loop>: Show
```

These implementations are accepted, and asking for `Wrap<Loop>: Show` is an
error (P0288) at the place that asks. The compiler counts the projected
bounds a search meets and stops above 1024, or at a goal larger than 4096
names.

### Why the search ends

Between two projected bounds the search follows plain bounds only. By RFC
0044 those strictly decrease a measure, so there are finitely many. The
projected bounds are at most 1024. Each step has finitely many bounds, so
the whole search is finite. Working out `I::Item` itself ends by
`core.check.impl.founded.assoc`, which this RFC does not relax.

### Compile time

- Checking an implementation's form stays one pass over its bounds.
- A search that meets no projected bound does the work it does today. The
  count is one integer kept with each remembered result.
- A remembered result carries its count, so meeting it again adds the count
  and does not repeat the search. The total therefore bounds the new
  goals reached through projected bounds as well as the length of a chain.
- The size limit stops types that double at each step, which would exhaust
  memory long before 1024 steps.
- No size-change analysis returns. RFC 0044 removed it for costing about 12%
  of type checking.

None of this is measured yet. The build must pass the compile-time gate on
the existing benchmarks without the `compile-time-change` label, and reports
a benchmark of nested adapters with projected bounds. If it can't, it
comes back to the owner.

### No built-in exceptions

`where ModelOf<T>: ExactEquiv` is a projected bound like any other. No
trait or associated type is named in the rule. The rule for heads that are
structural models (RFC 0072) is separate and stays.

## Rules

| Rule | Examples |
|---|---|
| `core.check.impl.founded` | `litmus/gen-impl-projected/bound-on-item.accept.prvb`, `litmus/gen-impl-projected/fixed-parameter.accept.prvb`, `litmus/gen-impl-projected/nested-item.accept.prvb`, `litmus/gen-impl-projected/exact-structural-model.accept.prvb`, `litmus/gen-impl-projected/unfixed-parameter.reject.prvb`, `litmus/gen-impl-projected/unmet-at-item.reject.prvb` |
| `core.check.impl.founded.assoc` | `litmus/gen-impl-projected/item-of-fixed-parameter.reject.prvb` |
| `core.check.impl.founded.limit` | `litmus/gen-impl-projected/endless-unused.accept.prvb`, `litmus/gen-impl-projected/endless.reject.prvb`, `litmus/gen-impl-projected/endless-growing.reject.prvb`, `litmus/gen-impl-projected/endless-doubling.reject.prvb` |

`core.check.impl.founded.assoc` keeps its accepted examples under RFC 0044;
only its new sentence has one here, a rejection. `fixed-parameter` and
`bound-on-item` show that a fixed parameter is the associated type.

Two decided examples of RFC 0044 change from rejected to accepted when this
is built: `litmus-packages/impl-termination/bound-projection.reject.json`
and `litmus-packages/impl-termination/bound-fresh-parameter.reject.json`.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | An implementation's bounds are part of its interface as today. A hidden parameter is not: it can't be named or written in a call. |
| Contracts, logic and proofs | An implementation of a logical trait may be bounded on `ModelOf<T>`. Proof search may use such an implementation like any other. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | None: the instance is chosen from the same evidence. |
| Modules, compilation and caching | The limits are fixed numbers of the language and the count belongs to the goal, so separate compilation and caches can't change a verdict. A package can define an implementation that is an error only at some type in another package. |
| C interoperability | None. |
| Diagnostics | P0288, a new planned code, for the limit, naming the goals that led to it. P0236 keeps the plain and unfixed cases, and its page drops the advice to name the item. |
| Trust model and Lean model | See below. |

### Trust

Under RFC 0089 the compiler names the evidence for each requirement and Core
only checks it, without a search. Evidence is a finite term, and every bound
in it is checked, so an endless search can't produce any. The limit then
protects the compiler from running forever, and no proof depends on it. That
is why the build comes after RFC 0089: without it Core searches for itself,
and its search would need the same limit in Lean and in Rust.

RFC 0089 must hold for one more thing: that evidence can't refer to itself.
An implementation's own evidence is available in its members as today, and
its supertraits are met without it (`core.check.trait.acyclic`).

## Alternatives

- **Keep RFC 0044.** The search always ends and nothing is counted. Each use
  of an associated type needs an extra parameter or another exception.
- **Allow only `ModelOf<T>`.** The smallest change for `ExactEquiv`, and a
  third exception for one trait. `Peekable` stays rejected.
- **A runtime trait `ExactEq` whose where clause gives the bound on the
  model.** It reverses a decision of RFC 0084, and every type has one more
  trait to implement.
- **Limit the depth, as Rust does.** A chain of 128 steps with two bounds at
  each can take 2^128 steps. The total bounds the work.
- **Bring back the size-change analysis for these bounds only.** It costs
  compile time and still rejects `I::Item: Clone`, whose size is unknown.

## Prior art

- Rust accepts these bounds and reports an overflow when evaluating a
  requirement passes the crate's `recursion_limit`, 128 by default
  ([reference](https://doc.rust-lang.org/reference/attributes/limits.html)).
  A parameter may be fixed by an associated type
  ([RFC 447](https://github.com/rust-lang/rfcs/blob/master/text/0447-no-unused-impl-parameters.md)).
- Lean 4 limits an instance search by `synthInstance.maxSize`, 128 instances
  by default, and by a budget of work, `synthInstance.maxHeartbeats`
  ([source](https://github.com/leanprover/lean4/blob/master/src/Lean/Meta/SynthInstance.lean)).
  Its limit is on the whole solution, as the one proposed here.

## Unresolved questions

The issue lists the details to confirm: what the limit counts (Q1), its
numbers (Q2), whether a package may raise it (Q3), and leaving associated
type definitions alone (Q4). Each has a recommendation that this text
follows.

Build order, after RFC 0089 is merged: the Lean reference checker's form
rule and count; the type checker; elaboration of projected bounds on
implementations as hidden parameters, `ModelOf<T>` included; then
`ExactEquiv` for the models of `Option` and `Result`. Each step is checked
by the differential tests and the last by the compile-time gate.
