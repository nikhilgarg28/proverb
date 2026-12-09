# RFC 0041: Range loops through `Range<T>`, and what an iterator keeps

- **Status:** proposed
- **Issue:** issues/range-loops.md
- **Supersedes:** none
- **Depends on:** RFC 0018 (language items, accepted), RFC 0028 (the
  closed attribute table, accepted), RFC 0040 (loop exits and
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
- A logic fn may be declared `#[open]`. Its body is then part of its
  signature: a call of it equals its body wherever it is visible and
  selected, in any package, and the search compares through it. Every
  other logic fn stays opaque as today (RFC 0008). std declares `Range`'s
  `step` and `within` open, so user code sees what they say.

Accepting it authorizes chapter 41 (`ops.range`, `gen.std.iter.within`,
`logic.unfold.open`), the removal of `ops.for`, the revisions listed under
"Revised rules", and the examples in `litmus/range-loops/` and
`litmus-packages/range-loops/`. The std side is partly built on the std
Build PR (#144): `Iterator::step`, `Range<T>` and the twelve integer
impls, without `within` and without `#[open]`. Nothing in this RFC has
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

**A range.** `within` says that the start only moves up and the end stays:

```
impl Iterator for Range<u32> {
    type Item = u32;
    type Needs = ();
    #[open]
    logic fn step(b: ModelOf<Self>, item: ModelOf<Option<u32>>, a: ModelOf<Self>) -> Prop {
        if b.start < b.end {
            item === Some(b.start) && a.start === b.start + 1 && a.end === b.end
        } else {
            item === None && a === b
        }
    }
    #[open]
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
it₀.start`: `a <= i && i < b`, the fact `ops.for` stated. The search
finds it because `within` and `step` are open, and closes `v[i]` in `get`
with no line written.

**A user iterator** states its own:

```
impl Iterator for Countdown {
    ..
    #[open]
    logic fn step(b: ModelOf<Self>, item: ModelOf<Option<u32>>, a: ModelOf<Self>) -> Prop {
        if b.n === 0 { item === None && a === b }
        else { item === Some(b.n) && a.n + 1 === b.n }
    }
    #[open]
    logic fn within(o: ModelOf<Self>, n: ModelOf<Self>) -> Prop { n.n <= o.n }
    logic fn within_start(o: ModelOf<Self>) -> @(Self::within(o, o)) { _ }
    logic fn within_step(..) -> @(Self::within(o, a)) { _ }
}
```

An iterator that needs no such fact states `within` as `true`, and both
laws are `{ _ }`.

`within` and its laws have no default. A trait default is checked once
with `Self` abstract (`logic.unfold.defaults`), where nothing about `step`
is known, so no default law could be proved; and laws have no defaults
(`gen.trait.laws`). Each implementation writes the three members, as it
restates `next`'s contract (`gen.trait.contract`).

### Open logic fns

```
pub struct Celsius { pub deg: Int }
impl Celsius {
    #[open]
    pub logic fn freezing(c: Celsius) -> Prop { c.deg <= 0 }
    pub logic fn cold(c: Celsius) -> Prop { c.deg <= 10 }
}

fn f(t: Celsius) needs(@(t.deg === -5)) {
    prove!(Celsius::freezing(t));       // accept: freezing is open
    prove!(Celsius::cold(t));           // reject: cold is opaque, as today
}
```

`#[open]` before a logic fn with a body makes the body part of the fn's
signature. A call of an open fn equals its body, one layer and
instantiated, by definition: proofs, the search and conversion compare
through it wherever the fn is visible and the call selects it, in its own
module, elsewhere in its package, or in another package. Concretely:

- **Selection.** A free fn or an inherent member is selected by its path.
  A trait implementation's member is selected only where the call's types
  select that implementation. Through a bound in generic code, `I::step`
  stays opaque, since no implementation is selected
  (`logic.unfold.generic`).
- **Helpers stay opaque.** Calls inside an open body to fns that are not
  open stay opaque. A library keeps a fact abstract by putting it in a
  helper: `#[open] logic fn within(o, n) -> Prop { secret(o, n) }` shows
  only `secret(o, n)`.
- **Privacy.** An open body is public interface, so it may name only what
  is visible wherever the fn is: no private field, helper or type of a
  public open fn. Naming one is an error at that name, as a private type in
  a public signature is.
- **Where it is allowed.** On a logic fn with a body: a free fn, an
  inherent member, or a member of a trait implementation. Not on a trait's
  member declaration, a trait default, a law (a fn returning a proof), a
  runtime fn, a recursive fn, or a bodyless or `{ .. }` fn. Each is an
  error at the attribute.
- **Signatures.** An open fn's body is part of its signature for the
  dependency rules: a change to the body re-checks every client, in other
  packages too, as any signature change does. A fn not marked `#[open]`
  keeps every rule of chapter 22, and `unfold!` still opens it where those
  rules allow.

This is an opt-in. A program that writes no `#[open]` means what it means
today, and RFC 0008's guarantee, that publishing a fn exposes its
signature and not its body, holds for every fn whose author did not choose
otherwise.

Within an implementation, its own laws prove facts about its open members
by the search, as `{ _ }` does above. A non-open member could still be
used there through `unfold!` (`logic.unfold.lookup`).

RFC 0037's `Assurance::bound` is the other std use: `Proved`'s `bound(p)
{ p }` and `Asserted`'s `bound(p) { true }` are marked `#[open]`. The
std thread had made those two transparent as a building decision of
RFC 0037; this RFC replaces that special case with the general rule.

## Rules

| Rule | Examples |
|---|---|
| `ops.range` | `litmus/range-loops/range-value.accept.prvb`, `litmus/range-loops/range-ends-differ.reject.prvb`, `litmus/range-loops/range-inclusive-value.reject.prvb` |
| `gen.std.iter.within` | `litmus/range-loops/for-range-bound.accept.prvb`, `litmus/range-loops/for-range-bound-past.reject.prvb`, `litmus/range-loops/within-kept.accept.prvb`, `litmus/range-loops/within-unproved.reject.prvb`, `litmus-packages/range-loops/within-named.accept.json`, `litmus-packages/range-loops/within-after-loop.reject.json` |
| `logic.unfold.open` | `litmus/range-loops/open-concrete-step.accept.prvb`, `litmus/range-loops/open-generic-step.reject.prvb`, `litmus/range-loops/not-open-member.reject.prvb`, `litmus/range-loops/open-helper-opaque.reject.prvb`, `litmus-packages/range-loops/open-other-package.accept.json`, `litmus-packages/range-loops/closed-other-package.reject.json` |

## Revised rules

| Rule | Revision |
|---|---|
| `ops.for` | Removed. `for i in a..b` is `ops.for.iter` over the `Range` that `a..b` builds (`ops.range`); its fact comes from `gen.std.iter.within`. In `litmus/ops-for/for-range-fact.accept.prvb` the index `a[i]` is proved by those rules; its `total += a[i]` owes an overflow proof under RFC 0003, independently of this RFC, so that example's outcome is RFC 0003's to settle. |
| `ops.for.kept` | Its last sentence reads "A loop that keeps a fact about its counter names its iterator (`ops.for.place`) or is written as a `while` over a `let mut` counter." |
| `ops.for.facts` | Reads "What the body knows about `x` is what `next`'s contract and the iterator's `within` give (`gen.std.iter.within`)." |
| `gen.std.iter` | `Iterator` gains `step` (RFC 0040), `within`, `within_start` and `within_step`, and `next` gives `@(Self::step(self, item, final!(self)))`. |
| `ops.for.place` (RFC 0040) | The body and the `else` block also know `within(it₁, it₀)`, `it₁` being `it` at the loop's entry, and the body `within(it₁, it)`; `# (st, w)` names `st` and `w: @(within(it₁, it₀))`, in the body and the `else` block only. RFC 0040's sentence on the built-in `for i # (st) in a..b` is removed: that loop is `ops.for.iter` and binds `# (st, w)` like any other. |
| `logic.fn.opaque` | Begins "A source logic fn not marked `#[open]` (`logic.unfold.open`) is opaque at calls". |
| `logic.unfold.scope` | Its last sentence ends "..., except that an `#[open]` fn's calls equal their bodies (`logic.unfold.open`)." |
| `logic.unfold.dependencies` | Adds: "An `#[open]` fn's body is part of its signature (`logic.unfold.open`): clients in any package depend on it as on the rest of the signature. The ancestry restriction applies to openings by `unfold!`." |
| `logic.unfold.privacy` | Adds: "The body of an `#[open]` fn names only what is visible wherever the fn is." |
| `gen.trait.contract` | Its first sentence adds: "An `#[open]` member of an implementation also shows its body where a call selects that implementation (`logic.unfold.open`)." |
| `syntax.attr` (RFC 0028) | The table gains the row `#[open]`, rule `logic.unfold.open`. |
| `mod.std.lang` (RFC 0018) | The table of language items gains `range`, struct, named by `ops.range`. `Iterator`'s members (`next`, `step`, `within` and its laws) are found by name, as `mod.std.lang` says of a language item's members. |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `a..b` types as `Range<T>`, with `a` and `b` of one type `T`. `Iterator` has three more members, which every implementation writes. Each integer type implements `Iterator` for `Range` of it. |
| Contracts, logic and proofs | A loop's facts come from `step` and `within`, established by the laws, which each implementation proves. An open fn adds definitional equations, so goals and facts that name it are compared through its body; a fn not marked open adds none. The search's work grows only where code names open fns. |
| Ownership and permissions | None. `Range` is `Copy` when `T` is. The soundness of `within` at each step rests on the loop's exclusive hold of the iterator (`ops.for.place`) or its hidden name (`ops.for.iter`). |
| Erasure and runtime behavior | `for i in a..b` compiles to a `Range` and calls of its `next`, which the backend must inline to keep today's loop. Erasure inlines small concrete calls at release. In debug builds a range loop makes a call per iteration. Both are to be measured against the 5% rule before the built-in path is deleted. `#[open]` erases: nothing of it reaches the runtime. |
| Modules, compilation and caching | An open fn's body is part of its signature, so an edit to the body re-checks its clients, across packages. This is the cost the author takes on by writing `#[open]`; an edit to the body of a fn not marked open invalidates nothing outside the rules of chapter 22. |
| C interoperability | None |
| Diagnostics | A missing `within` or law names the member, as for any trait member. An unproved law is P0312 at the implementation. `#[open]` where it is not allowed is an error at the attribute; a private name in a public open body is an error at that name. |
| Trust model and Lean model | No new trust: an open fn's equation is its checked definition, as `unfold!`'s is (`logic.unfold.checked`). The core is unchanged: loops, matches, calls, and definitions it already unfolds. The Lean model of logical unfolding gains open fns. |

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
- **Open every trait implementation member at concrete selection** (this
  RFC's first draft). It reverses RFC 0008 for every program, exposes
  bodies across packages without the author choosing it, and makes every
  edit to an implementation's logic body a breaking change.
- **`#[open]` on the trait's member declaration**, making every
  implementation's body open. Takes the choice from the implementation's
  author, who is the one whose body becomes interface.
- **Exported lemmas instead of opening.** std would export
  `Range::<T>::within_eq` and `step_eq`. The search does not apply lemmas,
  and the user cannot call them in a loop because `it₀` and `it` have no
  names.
- **Open only std's language-item implementations.** A special case for
  std, which user iterators would not get.

## Prior art

Rust's `for` loops over `IntoIterator` and has no built-in range loop.
Its `Range<Idx>` is a library type built by `a..b`, a language item.
Verus's `open spec fn` and `closed spec fn` are this RFC's split: an open
spec fn's body is visible to its clients, a closed one's only by explicit
reveal. Dafny's functions are transparent unless marked `opaque`; this RFC
keeps RFC 0008's opaque default. Dafny's and Verus's loops state
invariants by hand; Verus's `for` over a range adds the bound as a
generated invariant special to ranges. Creusot's iterators carry
`produces` and `completed` predicates with reflexivity and transitivity
laws, the shape `within` takes here, specialized to a loop's start.

## Unresolved questions

The decisions are in [range-loops](../../issues/range-loops.md):

- R1: `within` and its laws, without a default (agreed by the owner), or
  only `step` facts.
- R2: how user code sees what `Range::step` and `Range::within` say: an
  opt-in `#[open]` on the defining logic fn (recommended), opening every
  implementation member at concrete types, `#[open]` on the trait
  declaration, or exported lemmas.
- R3: `Range` impls for every integer type, signed included
  (recommended).
- R4: what `#[open]` exposes across packages: the body as signature in
  every package (recommended), or only within the defining package.

Implementation sequence after acceptance: std (`within`, the laws and
`#[open]` on each `Range` impl and on `Assurance::bound`); the parser and
attribute table for `#[open]` (agent 1); the typer for `a..b` as `Range`,
the laws and the `#[open]` placement checks (agent 2); the `for`
desugaring and the knowledge of `within` in elaboration (agent 1); open
definitions in the search and the checker (agent 3); then compile time and
debug run time measured against the old path before it is deleted.
