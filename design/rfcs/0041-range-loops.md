# RFC 0041: Range loops through `Range<T>`, and what an iterator keeps

- **Status:** draft
- **Issue:** issues/range-loops.md
- **Supersedes:** none

## Summary

The owner decided on 2026-12-09 to retire the built-in integer loop
`for i in a..b` (`ops.for`) in favour of the general path. This RFC
states what replaces it:

- `a..b` in an expression builds a value of the standard type
  `Range<T> { pub start: T, pub end: T }`, the language item `range`
  (RFC 0018). Each integer type implements `Iterator` for its range,
  counting up by one (RFC 0040's `step`).
- `for i in a..b` is then `ops.for.iter` over that range, like any other
  `for`. Nothing about ranges is built into `for`.
- `Iterator` gains a member `within(origin, now)`: what stays true of an
  iterator from where a loop started it. It has two laws, `within_start`
  and `within_step`. A `for` loop knows `within(start, it)` at every
  step, and for a range that gives the `a <= i && i < b` that `ops.for`
  used to build in.
- An implementation's logic members can be opened wherever that
  implementation is selected at concrete types (a revision of
  `logic.unfold.lookup`). User code can then see what `Range::step` and
  `Range::within` say, as RFC 0040's examples already assume.

Accepting it authorizes chapter 41 (`ops.range`, `gen.std.iter.within`,
the revision of `logic.unfold.lookup`), the removal of `ops.for`, the
revisions of `ops.for.kept`, `ops.for.facts`, `gen.std.iter` and RFC
0040's `ops.for.place`, and the examples in `litmus/range-loops/`. The
std side is already built on the std Build PR (#144): `Iterator::step`,
`Range<T>` and the twelve integer impls, without `within`. Nothing in
this RFC has run; the examples are paper examples.

## Motivation

`ops.for` builds one form into the language: the loop over an integer
range, with its fact `a <= i && i < b` stated by the rule itself. With
RFC 0040 the same loop can be written over a named range,
`let mut r = a..b; for i in &mut r`, through std's `Range<T>`. That gives
two meanings for `a..b` in a `for` head, and two paths to check, elaborate
and compile. The owner chose one path.

Over the general path alone, the body of

```
fn get(v: &[u32; 8]) -> u32 {
    let mut s = 0u32;
    for i in 0usize..8usize {
        s = s.wrapping_add(v[i]);       // index: needs i < 8
    }
    s
}
```

knows only what `next` gives: `step(it₀, Some(i), it)`, that is
`it₀.start < it₀.end && i === it₀.start`. The hidden iterator's `it₀` is
not the range the loop started with, so nothing says `it₀.end === 8`, and
the index cannot be proved. The fact the old rule gave has to come from
somewhere general: something each iterator promises across its steps.

## Design

### `a..b` is a `Range`

```
let r = 3u32..7u32;                     // Range { start: 3u32, end: 7u32 }
let n = r.start;                        // 3
```

`a..b`, as an expression, is `Range { start: a, end: b }`. `Range` is
found by its language item `range`, not by its path. `a` and `b` have one
type, and are evaluated once, `a` first. `for i in a..b` is
`ops.for.iter` over that value. `v[a..b]` on an array or slice keeps its
meaning: a range index is a form of the index operation (`ops.by.ops`),
not a `Range` value. `a..=b`, `a..` and `..b` are not values (their
meaning in patterns is unchanged).

### What an iterator keeps

```
pub trait Iterator {
    type Item;
    type Needs;
    logic fn step(before: ModelOf<Self>, item: ModelOf<Option<Self::Item>>, after: ModelOf<Self>) -> Prop;
    // what stays true of the iterator from where a loop started it
    logic fn within(origin: ModelOf<Self>, now: ModelOf<Self>) -> Prop;
    logic fn within_start(o: ModelOf<Self>) -> @(Self::within(o, o));
    logic fn within_step(o: ModelOf<Self>, b: ModelOf<Self>, item: ModelOf<Option<Self::Item>>,
        a: ModelOf<Self>, w: @(Self::within(o, b)), s: @(Self::step(b, item, a)))
        -> @(Self::within(o, a));
    fn next(&mut self) -> (item: Option<Self::Item>)
        needs(&Self::Needs)
        gives(@(Self::step(self, item, final!(self))));
}
```

A `for` loop over an iterator that starts as `it₁` knows, in its body,
`I::within(it₁, it₀) && I::step(it₀, Some(x), it)`, and where the
iteration ends, `I::within(it₁, it₀) && I::step(it₀, None, it)`, with
`it₀` the iterator at the call of `next`. The compiler establishes
`within` by the laws, `within_start(it₁)` at entry and `within_step` after
each step, so no proof is written in the loop. In `for x in &mut it`
(`ops.for.place`) `it₁` is `it` at the loop's entry, and `for x # (st, w)
in ..` names both proofs (`w` the `within`).

A range's `within` says that the start only moves up and the end stays:

```
impl Iterator for Range<u32> {
    type Item = u32;
    type Needs = ();
    logic fn step(b: ModelOf<Self>, item: ModelOf<Option<u32>>, a: ModelOf<Self>) -> Prop {
        if b.start < b.end {
            item === Some(b.start) && a.start === b.start + 1 && a.end === b.end
        } else {
            item === None && a === b
        }
    }
    logic fn within(o: ModelOf<Self>, n: ModelOf<Self>) -> Prop {
        o.start <= n.start && n.end === o.end
    }
    logic fn within_start(o: ModelOf<Self>) -> @(Self::within(o, o)) { _ }
    logic fn within_step(o: ModelOf<Self>, b: ModelOf<Self>, item: ModelOf<Option<u32>>,
        a: ModelOf<Self>, w: @(Self::within(o, b)), s: @(Self::step(b, item, a)))
        -> @(Self::within(o, a)) { _ }
    fn next(&mut self) -> (item: Option<u32>) .. // as RFC 0040
}
```

In `for i in a..b`, `it₁` is `Range { start: a, end: b }`, so the body
knows `a <= it₀.start && it₀.end === b && it₀.start < it₀.end && i ===
it₀.start`: `a <= i && i < b`, the fact `ops.for` stated. The search finds
it once it can open `within` and `step` (below), and closes `v[i]` in
`get` with no line written.

An iterator that needs no such fact states `within` as `true`, and both
laws are then `{ _ }`:

```
impl Iterator for Countdown {
    ..
    logic fn within(o: ModelOf<Self>, n: ModelOf<Self>) -> Prop { n.n <= o.n }
    logic fn within_start(o: ModelOf<Self>) -> @(Self::within(o, o)) { _ }
    logic fn within_step(..) -> @(Self::within(o, a)) { _ }   // step: a.n === b.n - 1, or a === b
}
```

`within` and its laws have no default. A default could not be used: a
trait default is checked once with `Self` abstract
(`logic.unfold.defaults`), where `within`'s default body cannot be opened,
so no default law could be proved. Each implementation writes the three
members, as it restates `next`'s contract (`gen.trait.contract`).

### Opening an implementation's logic members

The facts above are about `Range::within` and `Range::step`, whose bodies
are in std. Today an implementation's logic body opens only inside the
same implementation's members (`logic.unfold.lookup`). User code could
not see `a <= i`. RFC 0040's loops over `&mut r` make the same assumption
in user code ("step(r₀, Some(i), r), which unfolds to ...").

This RFC revises `logic.unfold.lookup`. The logic body of a member of a
trait implementation may be opened wherever that member is visible and
resolves, at concrete types, to that implementation. In generic code the
member stays opaque, since no implementation is selected
(`logic.unfold.generic`). A library keeps a fact abstract by putting it
in a helper: helpers inside an opened body stay opaque
(`logic.unfold.helpers`), so `within(o, n) { secret(o, n) }` shows only
`secret(o, n)`. Inherent members, free helpers and trait defaults keep
their rules. This also covers the `Proved`/`Asserted` `bound` members of
RFC 0037, which were made transparent there as a building decision.

## Rules

| Rule | Examples |
|---|---|
| `ops.range` | `litmus/range-loops/range-value.accept.prvb`, `litmus/range-loops/range-ends-differ.reject.prvb` |
| `gen.std.iter.within` | `litmus/range-loops/for-range-bound.accept.prvb`, `litmus/range-loops/for-range-bound-past.reject.prvb`, `litmus/range-loops/within-kept.accept.prvb`, `litmus/range-loops/within-unproved.reject.prvb` |
| `logic.unfold.lookup` | `litmus/range-loops/open-concrete-step.accept.prvb`, `litmus/range-loops/open-generic-step.reject.prvb` |

## Revised rules

| Rule | Revision |
|---|---|
| `ops.for` | Removed. `for i in a..b` is `ops.for.iter` over the `Range` that `a..b` builds (`ops.range`); its fact comes from `gen.std.iter.within`. `litmus/ops-for/for-range-fact.accept.prvb` keeps its outcome by those rules. |
| `ops.for.kept` | Its last sentence reads "A loop that keeps a fact about its counter names its iterator (`ops.for.place`) or is written as a `while` over a `let mut` counter." (as RFC 0040, without the reference to the removed rule) |
| `ops.for.facts` | Reads "What the body knows about `x` is what `next`'s contract and the iterator's `within` give (`gen.std.iter.within`)." |
| `gen.std.iter` | `Iterator` gains `step` (RFC 0040), `within`, `within_start` and `within_step`, and `next` gives `@(Self::step(self, item, final!(self)))`. |
| `ops.for.place` (RFC 0040) | The body and the exit also know `within(it₁, it₀)`, `it₁` being `it` at the loop's entry; `# (st, w)` names both. RFC 0040's sentence on `for i # (s) in a..b` is replaced: that loop is `ops.for.iter` and binds `# (st, w)` like any other. |
| `logic.unfold.lookup` | A member of a trait implementation also opens wherever it is visible and resolves at concrete types to that implementation. |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `a..b` types as `Range<T>`, with `a` and `b` of one type `T`. `Iterator` has three more members, which every implementation writes. Each integer type implements `Iterator` for `Range` of it. |
| Contracts, logic and proofs | A loop's facts come from `step` and `within`, established by the laws, which each implementation proves. The search finds `a <= i && i < b` by opening `Range`'s members. Opening trait implementation members at concrete calls makes more facts visible, and so more search candidates: the search opens a body only when a goal names the member. |
| Ownership and permissions | None. `Range` is `Copy` when `T` is. |
| Erasure and runtime behavior | `for i in a..b` compiles to a `Range` and calls of its `next`, which the backend must inline to keep today's loop. Erasure inlines small concrete calls at release. In debug builds a range loop makes a call per iteration. Both are to be measured against the 5% rule before the built-in path is deleted. |
| Modules, compilation and caching | An implementation's logic body becomes part of what callers depend on, so a change to it invalidates callers that open it. This is the same dependency an exported lemma would have. |
| C interoperability | None |
| Diagnostics | A missing `within` or law names the member, as for any trait member. An unproved law is P0312 at the implementation. |
| Trust model and Lean model | No new trust. The core is unchanged: loops, matches and calls. The Lean model of logical unfolding gains the concrete-selection case. |

## Alternatives

- **Keep `ops.for` beside `ops.range`** (the design before the owner's
  decision). Two meanings for one head, and two compiler paths.
- **Only `step` facts.** A range loop's body knows
  `i === it₀.start < it₀.end` but not `a <= i < b`, so every loop over
  `a..b` that indexes needs a named range and a hand-written invariant.
- **The compiler states the range fact.** That is `ops.for` again,
  special-cased on `Range`.
- **Default `within = true`.** Not provable in the trait's defaults
  (`logic.unfold.defaults`); it would also make an iterator that forgets
  to state one silently useless in loops.
- **Exported lemmas instead of opening.** std would export
  `Range::<T>::within_eq` and `step_eq`, and the search would have to
  apply lemmas, which it does not, or the user would call them in every
  loop.
- **Open only std's language-item implementations.** A special case for
  std, which user iterators would not get.

## Prior art

Rust's `for` loops over `IntoIterator` and has no built-in range loop.
Its `Range<Idx>` is a library type built by `a..b`, a language item
(`#[lang = "Range"]`). Dafny's and Verus's loops state invariants by
hand. Verus's `for` over a range adds the bound as a generated invariant,
special to ranges. Creusot's iterators carry `produces` and `completed`
predicates with reflexivity and transitivity laws, which is the shape
`within` takes here, specialized to a loop's start.

## Unresolved questions

The decisions are in [range-loops](../../issues/range-loops.md):

- R1: `within` and its laws, without a default (recommended), or only
  `step` facts.
- R2: opening trait implementation members at concrete selection
  (recommended), or exported lemmas.
- R3: `Range` impls for every integer type, signed included
  (recommended).

Implementation sequence after acceptance: std (`within` and the laws on
each `Range` impl and the examples' iterators); the typer for `a..b` as
`Range` and the laws (agent 2); the `for` desugaring and the knowledge of
`within` in elaboration (agent 1); opening at concrete selection in the
search (agent 3); then compile time and debug run time measured against
the old path before it is deleted.
