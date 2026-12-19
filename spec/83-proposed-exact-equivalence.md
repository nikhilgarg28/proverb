# 83. Proposed: exact equivalence (RFC 0083)

**Every rule in this chapter is from
[RFC 0083](../design/rfcs/0083-exact-equivalence.md), a draft.** None is
accepted or implemented. On acceptance `gen.std.logical.refl`,
`gen.std.exact-equiv` and its helper join chapter 7 and
`logic.hole.exact` joins chapter 5.

r[gen.std.logical.refl]
`Equiv` has one member, `logic fn refl(a: Self) -> @(a == a)`, which every
implementation defines. It names the reflexivity that `gen.std.logical`
states for `Equiv`; its body is a proof the kernel checks.

```
impl Equiv for Rec {}                                              // reject: missing `refl`
impl Equiv for Rec { logic fn refl(a: Rec) -> @(a == a) { _ } }    // accept
```

r[gen.std.exact-equiv]
`std::logical::ExactEquiv: Equiv` (lang item `logic.exact_equiv`) has one
member, `logic fn exact(a: Self, b: Self, h: @(a == b)) -> @(a === b)`.
Its body is a proof the kernel checks like any logic fn body; an
implementation whose body does not prove it is rejected. With `refl`, it
makes `==` and `===` one relation on the type. `Nat`, `Int`, `bool`, `()`
and the integer and `char` models implement it; so do tuples of up to 12
components, `List<T>`, and the models of `Option<T>` and `Result<T, E>`,
when their components' types (or models) do. Float types do not.
`#[model(derive(PartialEquiv, Equiv, ExactEquiv))]`, and `ExactEquiv` in
the `derive` of a logical type, write the implementation and its proof
for a structural relation, and require `ExactEquiv` of each compared
component's type.

```
#[derive(Logical, Copy)]
struct Rec { key: Nat, note: Nat }
impl PartialEquiv for Rec { logic fn equiv(a: Rec, b: Rec) -> Prop { a.key === b.key } }
impl Equiv for Rec { logic fn refl(a: Rec) -> @(a == a) { _ } }
impl ExactEquiv for Rec {
    logic fn exact(a: Rec, b: Rec, h: @(a == b)) -> @(a === b) { _ }   // reject: a.note is not compared
}
```

r[gen.std.exact-equiv.helper]
std's `logic fn exact<T: ExactEquiv, a: T, b: T>(h: @(a == b)) -> @(a === b)`
names the conversion, for `rewrite .. using` and for arguments.
`rewrite` itself still needs `===` or `<==>` (`logic.rewrite`).

r[logic.hole.exact]
The fact reading of `logic.hole.fact` gains four rules. Evidence for a
trait at a type `T` is an implementation the trait solver finds or a bound
in scope. Where `T` has `ExactEquiv` evidence, a fact `a == b` at `T` is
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
