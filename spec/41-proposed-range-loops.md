# 41. Proposed: range loops through `Range<T>` (RFC 0041)

**Every rule in this chapter is from
[RFC 0041](../design/rfcs/0041-range-loops.md), which the owner accepted on
2026-12-09. None is implemented yet.** When it is built, `ops.range` moves to chapter 6 in
place of `ops.for`, which is removed; `gen.std.iter.within` moves to
chapter 7 after `gen.std.iter`; `gen.trait.contract.restate` moves to
chapter 7 after `gen.trait.contract`; and the rules listed at the end of this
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
is `o.start <= n.start && n.end === o.end`, and std's implementations
restate their laws and `next` with it and `step` written out
(`gen.trait.contract.restate`), so the body of `for i in a..b` knows
`a <= i && i < b`.

r[gen.trait.contract.restate]
An implementation may restate a member's signature with its own logic
members written out: where the trait's signature applies one of the
implementation's logic members, the implementation may write that
member's body at those arguments, one layer. The two signatures must be
equal once those applications are opened; the implementation checks
this, opening its own members (`logic.unfold.lookup`). A call that selects
the implementation at concrete types sees the signature as the
implementation wrote it; a call through a bound sees the trait's
(`logic.unfold.generic`). Under RFC 0046 (accepted) the implementation may
write `unfold!` of the application instead of the body
(`logic.unfold.signature`); the comparison uses the expansion. A restated signature is interface like any
signature: it names only what is visible wherever the member is, and no
body is opened for a caller.

```
impl Iterator for Range<u32> {
    ..
    fn next(&mut self) -> (item: Option<u32>)
        needs(&())
        gives(@(if decide!(self.start < self.end) {
            item === Some(self.start) && final!(self).start === self.start + 1
                && final!(self).end === self.end
        } else {
            item === None && final!(self) === self
        }))
    { .. }
}
fn first() -> u32 {
    let mut r = 0u32..5u32;
    let x = r.next();
    prove!(x === Some(0u32));           // accept: the restated `gives`
    ..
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

`gen.trait.contract`, its first sentence: "A trait member's signature is
the signature every call through a bound sees; a call that selects an
implementation sees the implementation's, which may restate it
(`gen.trait.contract.restate`)." Its second sentence adds "or as
`gen.trait.contract.restate` allows".

`mod.std.lang` (RFC 0018): the table of language items gains `range`,
struct, named by `ops.range`.
