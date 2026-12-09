# 41. Proposed: range loops through `Range<T>` (RFC 0041)

**Every rule in this chapter is proposed by
[RFC 0041](../design/rfcs/0041-range-loops.md). None is accepted and none is
implemented.** If the RFC is accepted, `ops.range` moves to chapter 6 in
place of `ops.for`, which is removed; `gen.std.iter.within` moves to
chapter 7 after `gen.std.iter`; `logic.unfold.open` moves to chapter 22
after `logic.unfold.lookup`; and the rules listed at the end of this
chapter are revised as given there.

r[ops.range]
`a..b` in an expression is `Range { start: a, end: b }`, where `Range` is
std's language item `range` (`mod.std.lang`):

```
pub struct Range<T> { pub start: T, pub end: T }
```

`a` and `b` have one type and are evaluated once, `a` first. `for i in
a..b` is `ops.for.iter` over that value, and nothing about ranges is built
into `for`. A range index `v[a..b]`, `v[a..]`, `v[..b]` or `v[..]` on an
array or a slice is a form of the index operation (`ops.index`,
`ops.split`), not a `Range` value, and range patterns keep their meaning
(`syntax.pattern`). Anywhere else `a..=b`, `a..` and `..b` are errors:
they are not values. Each integer type implements `Iterator` for `Range`
of it: a step yields `start` and moves it up by one, while `start < end`.

r[gen.std.iter.within]
`Iterator` has, beside `step` and `next`, a member stating what stays
true of an iterator from where a loop started it, and two laws
(`gen.trait.laws`) that tie it to `step`:

```
logic fn within(origin: ModelOf<Self>, now: ModelOf<Self>) -> Prop;
logic fn within_start(o: ModelOf<Self>) -> @(Self::within(o, o));
logic fn within_step(o: ModelOf<Self>, b: ModelOf<Self>, item: ModelOf<Option<Self::Item>>,
    a: ModelOf<Self>, w: @(Self::within(o, b)), s: @(Self::step(b, item, a)))
    -> @(Self::within(o, a));
```

None has a default. `it₁` is the iterator a loop steps, before its first
call of `next`: in `ops.for.iter` the value of the hidden `it` (after
`ops.for.consume` or `ops.for.lend` where they apply), in
`ops.for.place` the place `it` at the loop's entry. With `it₀` the
iterator at a step's call of `next` and `it` after it, the body knows
`I::within(it₁, it₀)`, `I::step(it₀, Some(x), it)` and
`I::within(it₁, it)`, and the `else` block knows `I::within(it₁, it₀)`
and `I::step(it₀, None, it)`. The loop builds these proofs by
`within_start(it₁)` before the first call and `within_step` after each,
and nothing is written for them; `continue` reaches the next call with
`within(it₁, it)` known. Only the loop's calls of `next` change the
iterator between steps: the hidden `it` has no name, and a place `it` is
held exclusively by its loop. `for x # (st, w) in ..` names
`st` (the step) and `w: @(I::within(it₁, it₀))`, in the body and the
`else` block only; neither is in scope after the loop. A range's `within`
is `o.start <= n.start && n.end === o.end`, so the body of `for i in a..b`
knows `a <= i && i < b`.

r[logic.unfold.open]
`#[open]` before a logic fn with a body makes the body part of its
signature. A call of an open fn equals its body, one instantiated layer,
by definition, wherever the fn is visible and the call selects it, in any
module or package; proofs, proof search and conversion compare through
it. A trait implementation's member is selected where the call's types
select that implementation; through a bound in generic code it stays
opaque (`logic.unfold.generic`). Calls in an open body to fns not marked
open stay opaque. An open body names only what is visible wherever the fn
is. `#[open]` is allowed on a free logic fn, an inherent member or a
member of a trait implementation; it is an error on a trait's member
declaration, a trait default, a law, a runtime fn, a recursive fn and a
fn without a checked body. A change to an open fn's body is a change to
its signature for every client.

```
impl Celsius {
    #[open] pub logic fn freezing(c: Celsius) -> Prop { c.deg <= 0 }
    pub logic fn cold(c: Celsius) -> Prop { c.deg <= 10 }
}
fn f(t: Celsius) needs(@(t.deg === -5)) {
    prove!(Celsius::freezing(t));       // accept
    prove!(Celsius::cold(t));           // reject: opaque
}
```

## Revisions to existing rules

`ops.for`: removed. Its loop is `ops.for.iter` over the `Range` of
`ops.range`, and its fact comes from `gen.std.iter.within`.

`ops.for.kept`, its last sentence: "A loop that keeps a fact about its
counter names its iterator (`ops.for.place`) or is written as a `while`
over a `let mut` counter."

`ops.for.facts`: "What the body knows about `x` is what `next`'s contract
and the iterator's `within` give (`gen.std.iter.within`)."

`gen.std.iter`: `Iterator` is

```
trait Iterator {
    type Item;
    type Needs;
    logic fn step(before: ModelOf<Self>, item: ModelOf<Option<Self::Item>>, after: ModelOf<Self>) -> Prop;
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

`ops.for.place` (RFC 0040): the body and the `else` block also know what
`gen.std.iter.within` gives, and `for x # (st, w) in ..` names both
proofs. The sentence on the built-in `for i # (st) in a..b` is removed.

`logic.fn.opaque` begins: "A source logic fn not marked `#[open]`
(`logic.unfold.open`) is opaque at calls".

`logic.unfold.scope`, its last sentence ends: "..., except that an
`#[open]` fn's calls equal their bodies (`logic.unfold.open`)."

`logic.unfold.dependencies` adds: "An `#[open]` fn's body is part of its
signature: clients in any package depend on it as on the rest of the
signature. The ancestry restriction applies to openings by `unfold!`."

`logic.unfold.privacy` adds: "The body of an `#[open]` fn names only what
is visible wherever the fn is."

`gen.trait.contract`, its first sentence adds: "An `#[open]` member of an
implementation also shows its body where a call selects that
implementation (`logic.unfold.open`)."

`syntax.attr` (RFC 0028): the table gains `#[open]`, rule
`logic.unfold.open`.

`mod.std.lang` (RFC 0018): the table of language items gains `range`,
struct, named by `ops.range`.
