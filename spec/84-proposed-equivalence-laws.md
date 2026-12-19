# 84. Proposed: the laws of equivalence as members (RFC 0084)

**Every rule in this chapter is from
[RFC 0084](../design/rfcs/0084-equivalence-laws.md), a draft.** None is
accepted or implemented. On acceptance `gen.std.logical.laws` joins
chapter 7, beside `gen.std.logical` (whose table then names the members),
and `logic.hole.equiv-laws` joins chapter 5. Reflexivity is `Equiv`'s
`refl`, `gen.std.logical.refl` (RFC 0083).

r[gen.std.logical.laws]
`PartialEquiv` has, beside `equiv`, the members
`logic fn symm(a: Self, b: Self, h: @(a == b)) -> @(b == a)` and
`logic fn trans(a: Self, b: Self, c: Self, h1: @(a == b), h2: @(b == c)) -> @(a == c)`,
which every implementation defines. They are its laws; their bodies are
proofs the kernel checks, like any logic fn body. A relation's laws are
not decided from the form of its body, and std's implementations prove
theirs like any other. A derived relation is written with proofs of its
laws.

```
#[derive(Logical, Copy)]
struct Rec { key: Nat, note: Nat }
impl PartialEquiv for Rec {
    logic fn equiv(a: Rec, b: Rec) -> Prop { a.key === b.key }
    logic fn symm(a: Rec, b: Rec, h: @(a == b)) -> @(b == a) {   // accept
        rewrite (a == b) => unfold!(a == b);
        rewrite (b == a) => unfold!(b == a);
        _
    }
    logic fn trans(a: Rec, b: Rec, c: Rec, h1: @(a == b), h2: @(b == c)) -> @(a == c) {
        rewrite (a == b) => unfold!(a == b);
        rewrite (b == c) => unfold!(b == c);
        rewrite (a == c) => unfold!(a == c);
        _
    }
}

#[derive(Logical, Copy)]
struct Lt { n: Nat }
impl PartialEquiv for Lt {
    logic fn equiv(a: Lt, b: Lt) -> Prop { a.n < b.n }
    logic fn symm(a: Lt, b: Lt, h: @(a == b)) -> @(b == a) {
        rewrite (a == b) => unfold!(a == b);
        rewrite (b == a) => unfold!(b == a);
        _   // reject: P0312, the law is false
    }
    logic fn trans(a: Lt, b: Lt, c: Lt, h1: @(a == b), h2: @(b == c)) -> @(a == c) {
        rewrite (a == b) => unfold!(a == b);
        rewrite (b == c) => unfold!(b == c);
        rewrite (a == c) => unfold!(a == c);
        _
    }
}
```

r[logic.hole.equiv-laws]
The fact reading of `logic.hole.fact` gains two rules. Where a type `T`
has `PartialEquiv` evidence (an implementation the trait solver finds or
a bound in scope), a fact `a == b` at `T` is also the fact `b == a`, by
`T::symm`; and a goal `a == c` at `T` holds when facts `a == b` and
`b == c` at `T` are known, by `T::trans`. A fact so produced is not read
by these rules again, and the goal rule takes one step: it does not
chain. A `==` at a type without the evidence is read as before.

```
logic fn back<T: Copy + PartialEquiv>(a: T, b: T, h: @(a == b)) -> @(b == a) { _ }       // accept
logic fn two<T: Copy + PartialEquiv>(a: T, b: T, c: T, d: T,
    h: @(a == b), g: @(b == c), k: @(c == d)) -> @(a == d) { _ }                          // reject: two steps
```
