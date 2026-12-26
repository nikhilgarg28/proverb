# RFC 0063: `open logic fn`, and which logic bodies proof search sees

- **Status:** accepted
- **Issue:** issues/logic-body-visibility.md
- **Supersedes:** none

## Summary

`open logic fn` says that callers may rely on the function's body. Proof search reads a
call of it as its body, wherever it is called. The body of any other logic
fn is hidden from search, and only a written `unfold!` opens it.

```
open logic fn small(n: Nat) -> Prop { n < 100 }
logic fn hidden(n: Nat) -> Prop { n < 100 }

logic fn a(n: Nat, h: @(small(n))) -> @(n < 100) { _ }     // accepted
logic fn b(n: Nat, h: @(hidden(n))) -> @(n < 100) { _ }    // rejected
```

The owner decided this on 2026-12-12 (08:36Z to 18:43Z). The first text was
[PR 191](https://github.com/nikhilgarg28/proverb/pull/191). This one fits it to today's
language and leaves out what other RFCs have settled since:

- Openings written as `rewrite E => unfold!(E);`: RFC 0120 removes `rewrite`,
  and a strategy opens a body by name.
- Propositions without a body: RFC 0070 has declared propositions.

One part of the decision is not in this build, and the rules here do not state it: that a
closed fn of an `impl` can be opened anywhere in its module, by a free fn too.
`logic.unfold.lookup` still asks for an `impl` of the same type.

## Motivation

`v[i]` needs a proof of `Index::in_bounds(v, i)`. What that means is each container's
own choice, so a program that has compared `i < v.len()` could not use it:
the comparison is about the body of `in_bounds`, which is closed. Slices worked
because std stated the bound twice, and `Vec` did not. A rule
for std's containers alone would leave out containers that programs write.

With `in_bounds` open in the trait, every container's bound is what it says:

```
impl Index<usize> for Repeated {
    open logic fn in_bounds(r: ModelOf<Self>, i: ModelOf<usize>) -> Prop { i < r.count }
    ..
}
fn pick(r: &Repeated, i: usize) -> u32 { if i < r.count { r[i] } else { 0 } }
```

The body of a helper is a promise only if its author says so. If every proof could lean on
every body, no helper could change without breaking proofs that its author never sees.

## Design

The rules are in [chapter 63](../../spec/63-proposed-search-visible-bodies.md).

- **The function decides, not the place.** An open body is seen everywhere the function can
  be named, and a closed one nowhere, its own module included.
- **A trait decides for its implementations.** Each implementation writes `open` again,
  so that its reader sees that others rely on the body.
- **Through a type parameter nothing is seen**, because there is no single body. Generic code
  uses the trait's contracts.
- **No recursion.** Opening a recursive body could go on for ever.
- **A body names nothing more private than the function**, as a signature.

One more rule makes `v[i] = x; v[j] = y` work for every container. After a
write, `v` has a new value, and the program knows `in_bounds` of the old
one. `IndexMut` already promises that a write keeps every other index valid, but as a
`forall`, which search does not use by itself. `ops.index.bound` uses this
promise for the index at hand.

## Rules

| Rule | Examples |
|---|---|
| `logic.fn.recursive` | `litmus/logic-fn/open-recursive.reject.prvb`, `litmus/logic-fn/open-calls-recursive.accept.prvb` |
| `logic.fn.open` | `litmus-packages/open-logic-fn/other-module.accept.json`, `litmus/logic-fn/open-no-body.reject.prvb`, `litmus/logic-fn/open-trait-member.accept.prvb`, `litmus/logic-fn/open-trait-member-generic.reject.prvb`, `litmus/logic-fn/open-default-inherited.accept.prvb`, `litmus/logic-fn/open-missing-in-impl.reject.prvb`, `litmus/logic-fn/open-only-in-impl.reject.prvb`, `litmus-packages/open-logic-fn/unfold-other-module.accept.json` |
| `logic.fn.open.privacy` | `litmus/logic-fn/open-body-private.reject.prvb`, `litmus/logic-fn/open-body-private-fn.accept.prvb` |
| `logic.search.bodies` | `litmus/logic-fn/closed-own-module.reject.prvb`, `litmus/logic-fn/open-in-a-fact.accept.prvb`, `litmus/logic-fn/open-proof-passed.accept.prvb` |
| `ops.index.bound` | `litmus/ops-index/own-container.accept.prvb`, `litmus/ops-index/bound-after-a-write.accept.prvb`, `litmus/ops-index/vec-without-a-bound.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `open` is part of a logic fn's signature, and the body of an open fn is part of its interface. `Index::in_bounds` becomes open, so each implementation writes `open`. |
| Contracts, logic and proofs | Holes prove more. No proof found today is lost. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | None. |
| Modules, compilation and caching | A change to an open body rechecks the declarations that call it. |
| C interoperability | None. |
| Diagnostics | `P0257` (the body names something private), `P0258` (an implementation differs from its trait), `P0283` (a recursive fn, or no body). |
| Trust model and Lean model | Nothing new is trusted: the kernel unfolds definitions already. The Lean reference checks `P0258` and `P0283`, and access of `unfold!`. |

## Alternatives

**Every body in its own module is seen.** Then a proof would depend on where it
stands, and moving it would break it. The owner chose against it on 2026-12-12.

**An attribute, `#[open]`.** `open` changes what other code may rely on, as `pub` does, so it
is a word of the signature.

**A second member of `Index` that states the bound as facts.** Every container would write
its bound twice and prove that the two agree.

## Prior art

Verus and Creusot hide a body outside its module unless it is marked `open`.
Dafny shows bodies unless they are marked `opaque`. Lean marks a definition
`@[reducible]` for its search to see through it.

## Unresolved questions

- `unfold!` of an open default that an implementation inherits is not built. Search sees it.
