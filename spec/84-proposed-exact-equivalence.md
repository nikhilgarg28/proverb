# 84. Proposed: the equivalence laws as members, and exact equivalence (RFC 0084)

**Every rule in this chapter is from
[RFC 0084](../design/rfcs/0084-exact-equivalence.md), which the owner
accepted on 2026-12-19. None is implemented yet.** It depends on RFC 0063 (accepted, not yet on
main). On acceptance `gen.std.logical.laws`, `gen.std.logical.refl`,
`gen.std.exact-equiv`, its helper and `gen.derive.exact-equiv` join
chapter 7, whose `gen.std.logical` table then names the members, and
`logic.hole.laws` joins chapter 5.

r[gen.std.logical.laws]
`PartialEquiv` has, beside `equiv`, the members
`logic fn symm(a: Self, b: Self, h: @(a == b)) -> @(b == a)` and
`logic fn trans(a: Self, b: Self, c: Self, h1: @(a == b), h2: @(b == c)) -> @(a == c)`,
which every implementation defines, with no default. They are its laws;
their bodies are proofs the kernel checks, like any logic fn body. A
relation's laws are not decided from the form of its body, and std's
implementations prove theirs like any other.

```
#[derive(Logical, Copy)]
struct Lt { n: Nat }
impl PartialEquiv for Lt {
    logic fn equiv(a: Lt, b: Lt) -> Prop { a.n < b.n }
    logic fn symm(a: Lt, b: Lt, h: @(a == b)) -> @(b == a) {
        rewrite (a == b) => unfold!(Self::equiv(a, b));
        rewrite (b == a) => unfold!(Self::equiv(b, a));
        _   // reject: P0312, the law is false
    }
    ..
}
```

r[gen.std.logical.refl]
`Equiv` has one member, `logic fn refl(a: Self) -> @(a == a)`, which every
implementation defines. It names the reflexivity that `gen.std.logical`
states for `Equiv`; its body is a proof the kernel checks. Builtin
carriers without source (`Seq`, `Set`, the bounded integers) get `refl`
from their builtin declaration.

```
impl Equiv for Rec {}                                              // reject: missing `refl`
impl Equiv for Rec {                                               // accept
    logic fn refl(a: Rec) -> @(a == a) { rewrite (a == a) => unfold!(Self::equiv(a, a)); _ }
}
```

r[gen.std.exact-equiv]
`std::logical::ExactEquiv: Equiv` (lang item `logic.exact_equiv`) has one
member, `logic fn exact(a: Self, b: Self, h: @(a == b)) -> @(a === b)`.
Its body is a proof the kernel checks like any logic fn body; an
implementation whose body does not prove it is rejected. With `refl`, it
makes `==` and `===` one relation on the type. `Nat`, `Int`, `bool` and
the bounded integers implement it (the `Nat` and `Int` impls cover the
models of the integer types and `char`); so do `()` and tuples of up to 12 components, `List<T>`,
`ModelOf<Option<T>>` and `ModelOf<Result<T, E>>`, when their components'
types, or the payloads' models, do. Float types do not.

```
#[derive(Logical, Copy)]
struct Rec { key: Nat, note: Nat }
impl PartialEquiv for Rec { logic fn equiv(a: Rec, b: Rec) -> Prop { a.key === b.key } .. }
impl Equiv for Rec { .. }
impl ExactEquiv for Rec {
    logic fn exact(a: Rec, b: Rec, h: @(a == b)) -> @(a === b) {
        rewrite (a == b) => unfold!(Self::equiv(a, b));
        _   // reject: a.note is not compared
    }
}
```

r[gen.derive.exact-equiv]
Extends `gen.derive.model.relations`: `#[model(derive(PartialEquiv, Equiv, ExactEquiv))]` asks for
those implementations on the structural model, and `PartialEquiv`,
`Equiv` and `ExactEquiv` in the `derive` of a logical type ask for them
on the type. The derive writes each implementation with its `symm`, `trans`, `refl`
and `exact` proofs, which are checked like written ones. `ExactEquiv`
requires it of every compared component's type. Without a derive the
structural model has no `==`. A type with a hand-written model uses the
implementations its model type already has.

```
#[derive(Logical, Copy, PartialEquiv, Equiv, ExactEquiv)]
struct Outer { r: Rec, n: Nat }      // reject: Rec is not ExactEquiv
```

r[gen.std.exact-equiv.helper]
std's `logic fn exact<T: ExactEquiv, a: T, b: T>(h: @(a == b)) -> @(a === b)`
names the conversion, for `rewrite .. by` and for arguments.
`rewrite` itself still needs `===` or `<==>` (`logic.rewrite`).

r[logic.hole.laws]
The known-fact step of `logic.hole` gains eight rules. The last
two are those of `transmute.proof`. Of the first six, three read known
facts (in the sense of `logic.hole.fact`, in each case of a split), each
once per source fact, and three apply to an `==` goal. Evidence for a trait at a type `T` is an implementation the
trait solver finds or a bound in scope. Where `T` has `ExactEquiv`
evidence, a fact `a == b` at `T` is also the fact `a === b`, and a fact
`!(a === b)` is also `!(a == b)` (by `T::exact`). Where `T` has `Equiv`
evidence, a goal `a == b` also holds when the goal `a === b` does, and a
fact `!(a == b)` is also `!(a === b)` (by `T::refl`). Where `T` has
`PartialEquiv` evidence, a goal `b == a` holds when the fact `a == b` is
known (by `T::symm`), and a goal `a == c` holds when facts relating `a` to
some `b` and `b` to `c`, each in either direction, are known (by
`T::trans` and `T::symm`); this takes one step and does not chain. Inside
the members of an implementation, and the bodies they open, evidence that
resolves to that implementation is not used. A `==` at a type without the
evidence is read as before.

```
logic fn gen<T: ExactEquiv>(a: T, b: T, h: @(a == b)) -> @(a === b) { _ }   // accept
logic fn weak<T: Equiv>(a: T, b: T, h: @(a == b)) -> @(a === b) { _ }       // reject: no law
logic fn back<T: Equiv>(a: T, b: T, h: @(a === b)) -> @(a == b) { _ }       // accept: refl
logic fn two<T: Copy + PartialEquiv>(a: T, b: T, c: T, d: T,
    h: @(a == b), g: @(b == c), k: @(c == d)) -> @(a == d) { _ }            // reject: two steps
```

r[logic.match.rest]
In a `match` on a logical variable `v` that is not a proof, an arm after
arms whose patterns are `p1 .. pk` is checked with the fact
`!matches!(v, p1) && .. && !matches!(v, pk)`, the patterns taken without
their guards; an arm with a guard contributes nothing. The fact can be
named as an arm's fact is (RFC 0039). A hole reduces a `match v` in a
fact or goal to its first arm that no known fact excludes, where a fact
`!matches!(v, p)`, with `p` a variant pattern whose payload has only
bindings and wildcards, excludes every arm of the same variant.

```
logic fn f(b: Option<Nat>, x: Nat, h: @(x === 0)) -> @(match b { Some(y) => y === y, _ => x === 0 }) {
    match b { Some(y) => _, _ => _ }   // accept: in the `_` arm the goal reduces to x === 0
}
```
