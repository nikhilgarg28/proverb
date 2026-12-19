# 83. Proposed: exact equivalence (RFC 0083)

**Every rule in this chapter is from
[RFC 0083](../design/rfcs/0083-exact-equivalence.md), a draft.** None is
accepted or implemented. On acceptance `gen.std.exact-equiv` and its
helper join chapter 7 and `logic.hole.exact` joins chapter 5.

r[gen.std.exact-equiv]
`std::logical::ExactEquiv: Equiv` (lang item `logic.exact_equiv`) has one
member, `logic fn exact(a: Self, b: Self) -> @(a == b <==> a === b)`. Its
body is a proof the kernel checks like any logic fn body; an
implementation whose body does not prove it is rejected. `Nat`, `Int`,
`bool`, `()` and the integer and `char` models implement it; so do tuples
of up to 12 components, `List<T>`, and the models of `Option<T>` and
`Result<T, E>`, when their components' types (or models) do. Float types
do not. `#[model(derive(PartialEquiv, Equiv, ExactEquiv))]`, and
`ExactEquiv` in the `derive` of a logical type, write the implementation
and its proof for a structural relation, and require `ExactEquiv` of each
compared component's type.

```
#[derive(Logical, Copy)]
struct Rec { key: Nat, note: Nat }
impl PartialEquiv for Rec { logic fn equiv(a: Rec, b: Rec) -> Prop { a.key === b.key } }
impl Equiv for Rec {}
impl ExactEquiv for Rec {
    logic fn exact(a: Rec, b: Rec) -> @(a == b <==> a === b) { _ }   // reject: a.note is not compared
}
```

r[gen.std.exact-equiv.helper]
std's `logic fn exact<T: ExactEquiv, a: T, b: T>(h: @(a == b)) -> @(a === b)`
names the conversion, for `rewrite .. using` and for arguments.
`rewrite` itself still needs `===` or `<==>` (`logic.rewrite`).

r[logic.hole.exact]
Where a type `T` has `ExactEquiv` evidence at a hole, by an implementation
the trait solver finds or a bound in scope, the fact reading of
`logic.hole.fact` also reads a fact `a == b` at `T` as the fact `a === b`,
and a fact `!(a == b)` at `T` as `!(a === b)`; and a goal `a == b` at `T`
also holds when the goal `a === b` does. Each step is an application of
`T::exact(a, b)`. A fact or goal so produced is not read by this rule
again. A `==` at a type without the evidence is read as before.

```
logic fn gen<T: ExactEquiv>(a: T, b: T, h: @(a == b)) -> @(a === b) { _ }   // accept
logic fn weak<T: Equiv>(a: T, b: T, h: @(a == b)) -> @(a === b) { _ }       // reject: no law
```
