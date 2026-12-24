# RFC 0099: Bounds on associated types in implementations

- **Status:** proposed
- **Issue:** issues/projected-bounds.md
- **Supersedes:** none

## Summary

An implementation may require a trait of an associated type:
`impl<I: Source> Show for Wrap<I> where I::Item: Show`. RFC 0044 rejects
this today. The bounds RFC 0044 allows keep its guarantee that the search
ends, and are checked as today. Once a search follows one of the new bounds
it is counted, and a search that goes on too long is an error.

This amends rule `core.check.impl.founded` of accepted RFC 0044 and reverses
two of its decisions: that a bound may not fix an associated type to a new
parameter (T2 in issues/impl-termination.md), and that no limit on depth is a
rule of the language. The owner agreed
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

The rule also stops the standard library, because `ModelOf<T>` is itself an
associated type, `<T as Model>::M`. RFC 0072 already treats the head
`ModelOf<Option<T>>` specially. RFC 0084 asks for this next:

```
impl<T: ?Discard + Eq> ExactEquiv for ModelOf<Option<T>>
where ModelOf<T>: ExactEquiv { .. }
```

Functions already accept `where I::Item: Show`, and traits accept
`where ModelOf<Self>: PartialEquiv`. Implementations are the exception.

## Design

A bound of an implementation is *plain* when it names no associated type.
Plain bounds obey RFC 0044 unchanged. A bound that names an associated type,
or a parameter that stands for one, is *projected* and may lead to any goal.

```
impl<I: Source> Show for Wrap<I> where I::Item: Show {}         // projected
impl<X: Show, I: Source<Item = X>> Show for Wrap<I> {}          // the same
impl<I: Source> Show for Flat<I>
where I::Item: Source, <I::Item as Source>::Item: Show {}       // nested
impl<T> P for Wrap<T> where Wrap<Wrap<T>>: P {}                 // error: plain, larger
impl<I, X: Show> Show for Wrap<I> {}                            // error: nothing fixes X
```

The second form shows how the first is compiled. Functions already turn a
bound on `I::Item` into a hidden parameter that `I: Source<Item = X>` fixes.
Implementations will do the same, and the build extends it to associated
types in a trait's arguments, inside other types, and of types that are not
parameters.

A bound on `ModelOf<T>` is compiled another way. Every type has a model, so
Core has no `Model` bound that a hidden type could be fixed by, and `T: Eq`
already gives `ModelOf<T>` its `==`: a hidden type with a bound of its own
would bring a second one that nothing says is the same. The implementation
takes the bound's witness as a hidden proof parameter instead, stated about
the `==` that `T`'s own bounds give:

```
impl<T: ?Discard + Eq> ExactEquiv for ModelOf<Option<T>>
where ModelOf<T>: ExactEquiv { .. }
// in Core, one more parameter:
//   T::model::ExactEquiv : ExactEquiv.interface T::model <T's == and its laws>
```

A projected bound can make the search endless:

```
struct Loop {}
impl Source for Loop { type Item = Wrap<Loop>; }
// Wrap<Loop>: Show needs <Loop as Source>::Item: Show, which is Wrap<Loop>: Show
```

These implementations are accepted, and needing `Wrap<Loop>: Show` is an
error (P0288) where the program needs it. After the first projected bound,
the compiler counts every bound under it. It stops above 16384 of them, above
128 one under another, or at a type of size above 1024.

Plain bounds count too there. With two plain bounds on `Wrap<T>`, a
projected bound that adds one `Wrap` at each step reaches 2^k goals after k
steps, so counting only projected bounds would not stop it in time.

### Why the search ends

Before the first projected bound a search follows plain bounds only, and ends
by RFC 0044's measure. Under one, every bound counts. Working out an
associated type matches implementation heads only and never searches for
bounds, so it ends by `core.check.impl.founded.assoc` alone.

### Laws can't be proved from themselves

A search that ends is not enough for soundness. If `Sub: Bad`, and
`Bad for Wrap<I>` is implemented from `I::Item: Sub`, then at `Loop` the
implementation of `Sub` gets its `Bad` from an implementation that takes its
law from that same `Sub`. `core.check.trait.acyclic` now excludes this
directly: no implementation or logical definition is built from itself.

RFC 0044's bounds that get smaller exclude the program above, but not this
one, which has the same flaw through a bound of an associated type:

```
trait Source { type Item: Bad; }
impl<I: Source> Bad for Wrap<I> { logic fn bad() -> @(0 === 1) { <I::Item as Bad>::bad() } }
impl Source for Loop { type Item = Wrap<Loop>; }
```

P0326 already reports logical definitions that lead back to themselves.
Whether it catches these programs today was not tested. The check finds a cycle
among definitions that are found anyway, and skips traits that carry no laws,
so `trait Node { type Child: Node; }` can still have a recursive
implementation.

### Compile time

- Checking an implementation's form stays a few passes over its bounds.
- A search that follows no projected bound does the work it does today.
- After a projected bound, the cost is two integers kept with each remembered
  result, including failures. Meeting a result again adds its counts without
  repeating the search, so the limit bounds the new work.
- The size limit stops types that double at each step, which would exhaust
  memory after a few dozen steps. It is checked while a type is worked out.
- No size-change analysis returns. RFC 0044 removed it for costing about 12%
  of type checking.

None of this is measured yet. Two parts of today's type checker need work for
it to hold: the search in `founded.rs` remembers nothing between bounds, and
the memory of the one in `queries/environment.rs` is a list searched in
order. The build must pass the compile-time gate on the existing benchmarks
without the `compile-time-change` label. It also adds benchmarks for nested
adapters, a type reached by two paths, a search that fails and one that is
endless. If it can't meet the gate, it comes back to the owner.

### No built-in exceptions

`where ModelOf<T>: ExactEquiv` is a projected bound like any other. No
trait or associated type is named in the rule. The rule for heads that are
structural models (RFC 0072, built in part and not merged as a document) is separate and
stays.

## Rules

| Rule | Examples |
|---|---|
| `core.check.impl.founded` | `litmus-packages/projected-bounds/bound-on-item.accept.json`, `litmus-packages/projected-bounds/fixed-parameter.accept.json`, `litmus-packages/projected-bounds/named-by-head.accept.json`, `litmus-packages/projected-bounds/nested-item.accept.json`, `litmus-packages/projected-bounds/item-in-argument.accept.json`, `litmus-packages/projected-bounds/exact-structural-model.accept.json`, `litmus-packages/projected-bounds/unfixed-parameter.reject.json`, `litmus-packages/projected-bounds/circular-fixing.reject.json`, `litmus-packages/projected-bounds/two-bindings.reject.json`, `litmus-packages/projected-bounds/unmet-at-item.reject.json` |
| `core.check.impl.founded.assoc` | `litmus-packages/projected-bounds/item-is-fixed-parameter.accept.json`, `litmus-packages/projected-bounds/item-of-fixed-parameter.reject.json` |
| `core.check.impl.founded.limit` | `litmus-packages/projected-bounds/endless-unused.accept.json`, `litmus-packages/projected-bounds/same-goal-twice.accept.json`, `litmus-packages/projected-bounds/endless.reject.json`, `litmus-packages/projected-bounds/endless-growing.reject.json`, `litmus-packages/projected-bounds/endless-doubling.reject.json`, `litmus-packages/projected-bounds/endless-plain-fan-out.reject.json`, `litmus-packages/projected-bounds/huge-argument.reject.json` |
| `core.check.trait.acyclic` | `litmus-packages/projected-bounds/law-from-item.accept.json`, `litmus-packages/projected-bounds/recursive-item.accept.json`, `litmus-packages/projected-bounds/law-from-item-bound.reject.json`, `litmus-packages/projected-bounds/law-through-helper.reject.json`, `litmus-packages/projected-bounds/law-from-itself.reject.json`, `litmus-packages/projected-bounds/law-from-each-other.reject.json` |

Today's type checker reports P0236 on the implementations of the last four
endless examples and then searches through them without end, so a test can
run them only once the limit is built.

Two other rules get matching wording when this is built. `core.check.trait`
says every parameter of an implementation occurs in its head, and
`core.check.impl` says associated types are not used to find parameters.
Both become: occurs in the head or is fixed by a binding.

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
| Diagnostics | P0288, a new planned code, for the limit, naming the goals that led to it. P0236 keeps the plain and unfixed cases. P0326 (a logical definition that depends on itself) covers an implementation built from itself. The last paragraph of P0236's page changes, since it says a bound names no associated type. |
| Trust model and Lean model | See below. |

### Trust

Under RFC 0089 the compiler names the evidence for each requirement and Core
only checks it, without a search. Core needs no limit: evidence is a finite
term. That is why the build comes after RFC 0089. Without it Core searches
for itself, and would need the same limit in Lean and in Rust.

An implementation with a hidden proof parameter is checked for every value of
it. Evidence, which chooses what runs, names no such implementation. A proof
uses its witness as a term, and the kernel checks that term and the proof it
passes like any other.

Core does need the check that no implementation is built from itself, because
soundness depends on it. In Core an implementation's laws are one definition
that names the definitions it is built from, so the check is that all logical
definitions have an order in which each uses only earlier ones. The build states and
checks this in the Lean model first, with the programs above.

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
- **Count different goals only.** It never charges twice for a goal, but each
  remembered result needs the set of its goals instead of two integers.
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
numbers (Q2), whether a package may raise it (Q3), leaving associated type
definitions alone (Q4), and how implementations built from themselves are
excluded (Q5). Each has a recommendation that this text follows.

Build order, after RFC 0089 is merged:

1. The Lean reference checker: the form rule, the count, and the cycle check,
   in Core as well.
2. The type checker: one search with a memory, replacing the fixed depths at
   which `founded.rs` (256) and `projection.rs` (64) stop today, which would
   report a missing implementation instead of P0288.
3. Elaboration of projected bounds on implementations as hidden parameters,
   and of those on `ModelOf<T>` as hidden proof parameters.
4. `ExactEquiv` for the models of `Option` and `Result`.

At first an implementation with a hidden proof parameter has only logical
members, and of functions only a logic fn may have such a bound: nothing that
runs takes such a proof yet, and the compiler says so (P0300).

The differential tests check each step, and the compile-time gate runs on
the steps that change the compiler.
