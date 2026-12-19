# 83. Proposed: exact equivalence (RFC 0083)

**Every rule in this chapter is from
[RFC 0083](../design/rfcs/0083-exact-equivalence.md), proposed.** None is
accepted or implemented. It depends on RFC 0063 (accepted, not yet on
main). On acceptance `gen.std.logical.refl`, `gen.std.exact-equiv` and
its helper and `gen.derive.exact-equiv` join chapter 7, the `Equiv` row of `gen.std.logical` gains "named by `refl`",
and `logic.hole.exact` joins chapter 5.

r[gen.std.logical.refl]
`Equiv` has one member, `logic fn refl(a: Self) -> @(a == a)`, which every
implementation defines. It names the reflexivity that `gen.std.logical`
states for `Equiv`; its body is a proof the kernel checks. The compiler's
check of reflexivity by the shape of the relation is retired. Builtin
carriers without source (`Seq`, `Set`, the bounded integers) get `refl`
from their builtin declaration.

```
impl Equiv for Rec {}                                              // reject: missing `refl`
impl Equiv for Rec { logic fn refl(a: Rec) -> @(a == a) { _ } }    // accept
```

r[gen.std.exact-equiv]
`std::logical::ExactEquiv: Equiv` (lang item `logic.exact_equiv`) has one
member, `logic fn exact(a: Self, b: Self, h: @(a == b)) -> @(a === b)`.
Its body is a proof the kernel checks like any logic fn body; an
implementation whose body does not prove it is rejected. With `refl`, it
makes `==` and `===` one relation on the type. `Nat`, `Int`, `bool` and
the bounded integers implement it (which covers the models of the integer
types and `char`); so do `()` and tuples of up to 12 components, `List<T>`,
`ModelOf<Option<T>>` and `ModelOf<Result<T, E>>`, when their components'
types, or the payloads' models, do. Float types do not.

```
#[derive(Logical, Copy)]
struct Rec { key: Nat, note: Nat }
impl PartialEquiv for Rec { logic fn equiv(a: Rec, b: Rec) -> Prop { a.key === b.key } }
impl Equiv for Rec { logic fn refl(a: Rec) -> @(a == a) { _ } }
impl ExactEquiv for Rec {
    logic fn exact(a: Rec, b: Rec, h: @(a == b)) -> @(a === b) { _ }   // reject: a.note is not compared
}
```

r[gen.derive.exact-equiv]
Extends `gen.derive.model.relations`: `#[model(derive(PartialEquiv, Equiv, ExactEquiv))]` asks for
those implementations on the structural model, and `PartialEquiv`,
`Equiv` and `ExactEquiv` in the `derive` of a logical type ask for them
on the type. The derive writes each implementation with its `refl` and
`exact` proofs, which are checked like written ones. `ExactEquiv`
requires it of every compared component's type. Without a derive the
structural model has no `==`. A type with a hand-written model uses the
implementations its model type already has.

```
#[derive(Logical, Copy, PartialEquiv, Equiv, ExactEquiv)]
struct Outer { r: Rec, n: Nat }      // reject: Rec is not ExactEquiv
```

r[gen.std.exact-equiv.helper]
std's `logic fn exact<T: ExactEquiv, a: T, b: T>(h: @(a == b)) -> @(a === b)`
names the conversion, for `rewrite .. using` and for arguments.
`rewrite` itself still needs `===` or `<==>` (`logic.rewrite`).

r[logic.hole.exact]
The fact reading of `logic.hole.fact` gains four rules, applied to every
known fact of that rule and in each case of a split, before `compute` and
`linear`. Evidence for a trait at a type `T` is an implementation the
trait solver finds or a bound in scope. Where `T` has `ExactEquiv` evidence, a fact `a == b` at `T` is
also the fact `a === b`, and a fact `!(a === b)` is also `!(a == b)`
(each by `T::exact`). Where `T` has `Equiv` evidence, a goal `a == b` at
`T` also holds when the goal `a === b` does, and a fact `!(a == b)` is
also `!(a === b)` (each by `T::refl`). A fact or goal so produced is not
read by these rules again. A `==` at a type without the evidence is read
as before.

```
logic fn gen<T: ExactEquiv>(a: T, b: T, h: @(a == b)) -> @(a === b) { _ }   // accept
logic fn weak<T: Equiv>(a: T, b: T, h: @(a == b)) -> @(a === b) { _ }       // reject: no law
logic fn back<T: Equiv>(a: T, b: T, h: @(a === b)) -> @(a == b) { _ }       // accept: refl
```
