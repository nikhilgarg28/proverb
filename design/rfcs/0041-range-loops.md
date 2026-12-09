# RFC 0041: Range loops through `Range<T>`, and what an iterator keeps

- **Status:** accepted
- **Issue:** issues/range-loops.md
- **Supersedes:** none
- **Depends on:** RFC 0018 (language items, accepted), RFC 0040 (loop exits and
  `for x in &mut it`, accepted)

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
- An implementation may restate its members' signatures with its own
  logic members written out, and a call that selects the implementation
  sees them. std's `Range` impls write `step` and `within` out, so user
  code sees what they say, and no body is opened outside std (RFC 0008 is
  unchanged).

Accepting it authorizes chapter 41 (`ops.range`, `gen.std.iter.within`,
`gen.trait.contract.restate`), the removal of `ops.for`, the revisions listed under
"Revised rules", and the examples in `litmus/range-loops/` and
`litmus-packages/range-loops/`. The std side is partly built on the std
Build PR (#144): `Iterator::step`, `Range<T>` and the twelve integer
impls, without `within` and without restated signatures. Nothing in this RFC has
run; the examples are paper examples.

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

knows only what `next` gives: `step(it₀, Some(i), it)`. Two things stop
the index from being proved.

1. `it₀` is the hidden iterator at the call of `next`, not the range the
   loop started with, so even an opened `step` (`it₀.start < it₀.end &&
   i === it₀.start`) says nothing of `it₀.end === 8`. The fact the old
   rule gave has to come from something each iterator promises across its
   steps.
2. `step` is a logic fn of std's implementation, and a logic fn is opaque
   at calls (`logic.fn.opaque`). Explicit opening by `unfold!` is allowed
   only inside the same implementation (`logic.unfold.lookup`), never
   across packages (`logic.unfold.dependencies`), and the search never
   opens a body (`logic.unfold.scope`). The user cannot write the opening
   either: `it₀` and `it` have no names.

RFC 0040's own examples over `&mut r` (`step(r₀, Some(i), r)`, "which
unfolds to ...") meet the second problem too.

## Design

### `a..b` is a `Range`

```
let r = 3u32..7u32;                     // Range { start: 3u32, end: 7u32 }
let n = r.start;                        // 3
```

`a..b`, as an expression, is `Range { start: a, end: b }`. `Range` is
found by its language item `range` (`mod.std.lang`), not by its path.
`a` and `b` have one type, and are evaluated once, `a` first. `for i in
a..b` is `ops.for.iter` over that value.

The grammar keeps its other range forms, with these meanings only:

- `v[a..b]`, `v[a..]`, `v[..b]` and `v[..]` on an array or a slice are
  forms of the index operation (`ops.index`, `ops.split`), not `Range`
  values;
- `a..=b` and the other forms keep their meaning in patterns
  (`syntax.pattern`);
- anywhere else, `a..=b`, `a..` and `..b` are errors (P0200, "this range
  form is not a value"). A future RFC may give them std types.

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

`next` promises `step`; the two laws tie `within` to `step`, so `within`
holds at every step a loop takes.

**Where a loop starts.** `it₁` is the iterator the loop steps, before its
first call of `next`:

- in `for x in e` (`ops.for.iter`), the value of the hidden `let mut it =
  e`, after `e.into_iter()` (`ops.for.consume`) or the lending call
  (`ops.for.lend`) where those apply;
- in `for x in &mut it` (`ops.for.place`), `it` at the loop's entry.

**What the loop knows.** In the body, with `it₀` the iterator at that
step's call of `next` and `it` after it:

- `I::within(it₁, it₀)` and `I::step(it₀, Some(x), it)`;
- `I::within(it₁, it)`, which `within_step` gives from those two.

In the `else` block of RFC 0040 (where the iteration ends),
`I::within(it₁, it₀)` and `I::step(it₀, None, it)`. The compiler builds
the proofs from the laws: `within_start(it₁)` before the first call, and
`within_step` after each. No proof is written in the loop, and `continue`
reaches the next call with `within(it₁, it)` already known.

**Why it holds.** Nothing but the loop's calls of `next` changes the
iterator between steps. The hidden `it` of `ops.for.iter` has no name, and
under `ops.for.place` the loop holds `it` exclusively while it runs. So
`it₀` at each call is the `it` of the step before.

**Names.** `for x # (st, w) in ..` names `st: @(I::step(it₀, Some(x),
it))` and `w: @(I::within(it₁, it₀))` in the body, and the `None` step and
the same `within` in the `else` block. As RFC 0040 revised them, these
names are never in scope after the loop; facts leave through the loop's
`gives`.

**A range.** `within` says that the start only moves up and the end stays.
std's implementation restates its members' signatures with `step` and
`within` written out (`gen.trait.contract.restate`, below):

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
    // the laws, with `within` and `step` written out, proved by the search
    logic fn within_start(o: ModelOf<Self>) -> @(o.start <= o.start && o.end === o.end) { _ }
    logic fn within_step(o: ModelOf<Self>, b: ModelOf<Self>, item: ModelOf<Option<u32>>,
        a: ModelOf<Self>, w: @(o.start <= b.start && b.end === o.end),
        s: @(if b.start < b.end {
            item === Some(b.start) && a.start === b.start + 1 && a.end === b.end
        } else {
            item === None && a === b
        }))
        -> @(o.start <= a.start && a.end === o.end) { _ }
    // `next`, with `step` written out
    fn next(&mut self) -> (item: Option<u32>)
        needs(&())
        gives(@(if self.start < self.end {
            item === Some(self.start) && final!(self).start === self.start + 1
                && final!(self).end === self.end
        } else {
            item === None && final!(self) === self
        }))
    {
        if h: self.start < self.end { let i = self.start; self.start = self.start + 1; Some(i) }
        else { None }
    }
}
```

In `for i in a..b`, the type of the hidden iterator is `Range<T>`, so the
loop's calls of `next` and of the laws select this implementation and see
its signatures as written. `it₁` is `Range { start: a, end: b }`, so the
body knows `a <= it₀.start && it₀.end === b`, and from `next`,
`it₀.start < it₀.end && i === it₀.start` (the `if`'s other branch says
`item === None`, which `Some(i)` contradicts). That is `a <= i && i < b`,
the fact `ops.for` stated, and the search closes `v[i]` in `get` with no
line written. No body of `std` is opened outside `std`: the facts are in
signatures that std wrote and checked.

**A user iterator** restates its own:

```
impl Iterator for Countdown {
    type Item = u32;
    type Needs = ();
    logic fn step(b: ModelOf<Self>, item: ModelOf<Option<u32>>, a: ModelOf<Self>) -> Prop {
        if b.n === 0 { item === None && a === b }
        else { item === Some(b.n) && a.n + 1 === b.n }
    }
    logic fn within(o: ModelOf<Self>, n: ModelOf<Self>) -> Prop { n.n <= o.n }
    logic fn within_start(o: ModelOf<Self>) -> @(o.n <= o.n) { _ }
    logic fn within_step(o: ModelOf<Self>, b: ModelOf<Self>, item: ModelOf<Option<u32>>,
        a: ModelOf<Self>, w: @(b.n <= o.n),
        s: @(if b.n === 0 { item === None && a === b } else { item === Some(b.n) && a.n + 1 === b.n }))
        -> @(a.n <= o.n) { _ }
    fn next(&mut self) -> (item: Option<u32>)
        needs(&())
        gives(@(if self.n === 0 { item === None && final!(self) === self }
                else { item === Some(self.n) && final!(self).n + 1 === self.n }))
    {
        if h: self.n == 0 { None }
        else { let k = self.n; self.n = self.n - 1; Some(k) }
    }
}
```

An implementation that writes its signatures as the trait does, with
`Self::step` and `Self::within`, is correct too; its callers then know
only those opaque facts. An iterator that needs no loop fact states
`within` as `true`.

`within` and its laws have no default. A trait default is checked once
with `Self` abstract (`logic.unfold.defaults`), where nothing about `step`
is known, so no default law could be proved; and laws have no defaults
(`gen.trait.laws`). Each implementation writes the three members, as it
restates `next`'s contract (`gen.trait.contract`).

### Implementations restate contracts

The owner decided on 2026-12-09 that an implementation restates its
trait's signatures in full, contracts included (`gen.trait.contract`).
This RFC lets that restatement be written in the implementation's own
terms:

- **What may differ.** Where the trait's signature applies one of the
  implementation's own logic members (`Self::step(..)`,
  `Self::within(..)`), the implementation may write that member's body
  instead, at those arguments, one layer. Anywhere else the signatures
  are the same, after `Self` and associated types are put in place and
  parameters renamed, as today.
- **Where it is checked.** In the implementation, which may open its own
  members (`logic.unfold.lookup`). The check is that the two signatures
  are equal once those applications are opened, so neither is stronger
  than the other.
- **What a caller sees.** A call that selects the implementation, at
  concrete types, sees the signature as the implementation wrote it. A
  call through a bound, in generic code, sees the trait's
  (`logic.unfold.generic`). The loop's calls of `next` and of the laws
  (`gen.std.iter.within`) are such calls.
- **What stays hidden.** Only what the implementation wrote. Its bodies
  stay opaque to everyone else (RFC 0008 is unchanged), and a restated
  signature is visible interface like any signature, so it names only what
  is visible wherever the member is. An edit to a body changes no caller
  unless the restated signature then fails its check.

Why not a stronger contract (an implementation that gives more than its
trait)? It would also serve here, but a call through the trait then needs
the implementation adapted to the trait's weaker contract, which
`gen.trait.contract` rules out ("Elaboration does not adapt a differing
source contract"). Equality up to opening needs no adapting: the two
contracts are the same proposition, and the core sees them as equal by
unfolding the definitions it is given. The owner chose this form.

RFC 0037's `Assurance::bound` can use the same rule: `Proved`'s and
`Asserted`'s members whose contracts mention `Self::bound(p)` may write
`p` and `true`. The std thread had made those two transparent as a
building decision of RFC 0037; this rule replaces that special case.

## Rules

| Rule | Examples |
|---|---|
| `ops.range` | `litmus/range-loops/range-value.accept.prvb`, `litmus/range-loops/range-ends-differ.reject.prvb`, `litmus/range-loops/range-inclusive-value.reject.prvb` |
| `gen.std.iter.within` | `litmus/range-loops/for-range-bound.accept.prvb`, `litmus/range-loops/for-range-bound-past.reject.prvb`, `litmus/range-loops/within-kept.accept.prvb`, `litmus/range-loops/within-unproved.reject.prvb`, `litmus-packages/range-loops/within-named.accept.json`, `litmus-packages/range-loops/within-after-loop.reject.json` |
| `gen.trait.contract.restate` | `litmus/range-loops/restated-concrete.accept.prvb`, `litmus/range-loops/restated-generic.reject.prvb`, `litmus/range-loops/not-restated.reject.prvb`, `litmus/range-loops/restated-stronger.reject.prvb`, `litmus-packages/range-loops/restated-other-package.accept.json`, `litmus-packages/range-loops/body-other-package.reject.json` |

## Revised rules

| Rule | Revision |
|---|---|
| `ops.for` | Removed. `for i in a..b` is `ops.for.iter` over the `Range` that `a..b` builds (`ops.range`); its fact comes from `gen.std.iter.within`. In `litmus/ops-for/for-range-fact.accept.prvb` the index `a[i]` is proved by those rules; its `total += a[i]` owes an overflow proof under RFC 0003, independently of this RFC, so that example's outcome is RFC 0003's to settle. |
| `ops.for.kept` | Its last sentence reads "A loop that keeps a fact about its counter names its iterator (`ops.for.place`) or is written as a `while` over a `let mut` counter." |
| `ops.for.facts` | Reads "What the body knows about `x` is what `next`'s contract and the iterator's `within` give (`gen.std.iter.within`)." |
| `gen.std.iter` | `Iterator` gains `step` (RFC 0040), `within`, `within_start` and `within_step`, and `next` gives `@(Self::step(self, item, final!(self)))`. |
| `ops.for.place` (RFC 0040) | The body and the `else` block also know `within(it₁, it₀)`, `it₁` being `it` at the loop's entry, and the body `within(it₁, it)`; `# (st, w)` names `st` and `w: @(within(it₁, it₀))`, in the body and the `else` block only. RFC 0040's sentence on the built-in `for i # (st) in a..b` is removed: that loop is `ops.for.iter` and binds `# (st, w)` like any other. |
| `gen.trait.contract` | Its first sentence reads "A trait member's signature is the signature every call through a bound sees; a call that selects an implementation sees the implementation's, which may restate it (`gen.trait.contract.restate`)." Its second sentence adds "or as `gen.trait.contract.restate` allows". |
| `mod.std.lang` (RFC 0018) | The table of language items gains `range`, struct, named by `ops.range`. `Iterator`'s members (`next`, `step`, `within` and its laws) are found by name, as `mod.std.lang` says of a language item's members. |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `a..b` types as `Range<T>`, with `a` and `b` of one type `T`. `Iterator` has three more members, which every implementation writes. Each integer type implements `Iterator` for `Range` of it. A member's signature is now looked up at the implementation when the call selects one. |
| Contracts, logic and proofs | A loop's facts come from `step` and `within`, established by the laws, which each implementation proves. A restated signature is checked equal to the trait's by opening the implementation's own members, inside the implementation. No opening rule of chapter 22 changes. |
| Ownership and permissions | None. `Range` is `Copy` when `T` is. The soundness of `within` at each step rests on the loop's exclusive hold of the iterator (`ops.for.place`) or its hidden name (`ops.for.iter`). |
| Erasure and runtime behavior | `for i in a..b` compiles to a `Range` and calls of its `next`, which the backend must inline to keep today's loop. Erasure inlines small concrete calls at release. In debug builds a range loop makes a call per iteration. Both are to be measured against the 5% rule before the built-in path is deleted. Restated signatures erase. |
| Modules, compilation and caching | A restated signature is part of the implementation's interface; callers depend on it as on any signature. Body edits are not visible to callers. |
| C interoperability | None |
| Diagnostics | A missing `within` or law names the member, as for any trait member. An unproved law is P0312 at the implementation. A restated signature that is not equal to the trait's is P0200 at the member, naming the part that differs. |
| Trust model and Lean model | No new trust: the equality is checked. The core is unchanged: loops, matches, calls, and definitions it already unfolds; a witness built for generic code uses the implementation's member, whose type the core sees as equal to the trait's. The Lean model of trait members checks restated signatures. |

## Alternatives

- **Keep `ops.for` beside `ops.range`** (the design before the owner's
  decision). Two meanings for one head, and two compiler paths.
- **Only `step` facts.** A range loop's body knows
  `i === it₀.start < it₀.end` but not `a <= i < b`, so every loop over
  `a..b` that indexes needs a named range and a hand-written fact.
- **The compiler states the range fact.** That is `ops.for` again,
  special-cased on `Range`.
- **Default `within = true`.** Laws have no defaults, and a default
  `within` would make an iterator that forgets one silently useless in
  loops.
- **Open bodies to callers** (an earlier draft: every implementation
  member at concrete types, then an opt-in `#[open]`). Reverses or adds to
  RFC 0008, and makes body edits visible to clients. The owner rejected
  it.
- **A stronger implementation contract** (give more, need less).
  Needs adapting where the implementation is used through the trait.
- **A std lemma per loop.** std exports `Range::bounds`, and each indexing
  loop calls it, with the hidden iterators as `_` arguments, which the
  language would have to infer.
- **Strengthening only `next`.** The loop's `it₀.end === b` comes from the
  laws across steps, so `next` alone cannot give it.

## Prior art

Rust's `for` loops over `IntoIterator` and has no built-in range loop.
Its `Range<Idx>` is a library type built by `a..b`, a language item.
Lean resolves a class method at a concrete instance to that instance's
definition, so its equations become available there; here only the
signature the implementation wrote does. Dafny lets a class's method
refine a trait method's specification. Verus's `for` over a range adds the
bound as a generated invariant special to ranges. Creusot's iterators
carry `produces` and `completed` predicates with reflexivity and
transitivity laws, the shape `within` takes here, specialized to a loop's
start.

## Unresolved questions

The decisions are in [range-loops](../../issues/range-loops.md):

- R1: `within` and its laws, without a default (agreed by the owner).
- R2: how user code sees what `Range::step` and `Range::within` say:
  implementations restate contracts with their own logic members written
  out (chosen by the owner).
- R3: `Range` impls for every integer type, signed included
  (accepted with the RFC).

Implementation sequence after acceptance: std (`within`, the laws and
restated signatures on each `Range` impl, and on `Assurance::bound`'s
users); the typer for `a..b` as `Range`, the laws, and restated
signatures (checked by opening, and looked up at the selected
implementation) (agent 2); the `for` desugaring and the knowledge of
`within` in elaboration (agent 1); the core's view of a witness member at
the trait's type (agent 3); then compile time and debug run time measured
against the old path before it is deleted.
