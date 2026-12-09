# 41. Proposed: range loops through `Range<T>` (RFC 0041)

**Every rule in this chapter is proposed by
[RFC 0041](../design/rfcs/0041-range-loops.md). None is accepted and none is
implemented.** If the RFC is accepted, `ops.range` moves to chapter 6 in
place of `ops.for`, which is removed; `gen.std.iter.within` moves to
chapter 7 after `gen.std.iter`; and `logic.unfold.lookup`, `ops.for.kept`,
`ops.for.facts`, `gen.std.iter` and RFC 0040's `ops.for.place` are revised
as given at the end of this chapter.

r[ops.range]
`a..b` in an expression is `Range { start: a, end: b }`, where `Range` is
std's language item `range` (`mod.std.lang`):

```
pub struct Range<T> { pub start: T, pub end: T }
```

`a` and `b` have one type and are evaluated once, `a` first. `for i in
a..b` is `ops.for.iter` over that value, and nothing about ranges is built
into `for`. A range index `v[a..b]` on an array or a slice is a form of
the index operation (`ops.by.ops`), not a `Range` value. `a..=b`, `a..`
and `..b` are not values. Each integer type implements `Iterator` for
`Range` of it: a step yields `start` and moves it up by one, while
`start < end`.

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

None has a default. A `for` loop over an iterator that is `it₁` where the
loop starts knows `I::within(it₁, it₀)` with each step's
`I::step(it₀, item, it)`, in the body and at the exit where the iteration
ends. `it₀` is the iterator at the call of `next`. The loop establishes
it by `within_start(it₁)` at entry and `within_step` after each step, and
nothing is written for it. A range's `within` is
`o.start <= n.start && n.end === o.end`, so the body of `for i in a..b`
knows `a <= i && i < b`.

## Revisions to existing rules

`ops.for`: removed. Its loop is `ops.for.iter` over the `Range` of
`ops.range`, and its fact comes from `gen.std.iter.within`.

`logic.unfold.lookup`, a sentence added: "The logical body of a member of
a trait implementation may also be opened wherever the member is visible
and resolves, at concrete types, to that implementation; in generic code
it stays opaque (`logic.unfold.generic`), and helpers in an opened body
open only under their own rules (`logic.unfold.helpers`)."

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

`ops.for.place` (RFC 0040): the body and the exit where the iteration ends
also know `within(it₁, it₀)`, `it₁` being `it` at the loop's entry, and
`for x # (st, w) in ..` names both proofs. The sentence on `for i # (s)
in a..b` is replaced: that loop is `ops.for.iter`, and binds `# (st, w)`
like any other.
