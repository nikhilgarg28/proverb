# 220. Proposed: what a law may name (RFC 0220)

**This chapter is from [RFC 0220](../design/rfcs/0220-what-a-law-may-name.md), which Nikhil
accepted on 2026-12-31. It is not built on main yet.**

## A trait's interface

`core.check.trait`, revised in one point: a trait's interface is a family over more than the model
types named there. The trait lists the types whose snapshots or models its laws name, each `Self`, a type parameter of the
trait, or an associated type without parameters of its own. The interface takes, in this order: the model types; the snapshot
type and the model function of each listed type; each const parameter of the trait, as its value and for a `usize` the
fact that it fits; and the dictionaries of the supertraits.

## Where the interface is applied

In a bound the interface is applied to the logical variables that the bound's receiver, its arguments and its associated types
bring into scope. For an associated type that the bound binds (`N = U`), and for an argument that is no variable, it is applied to
that type's own snapshot type, model type and model function. A bound on `ModelOf<T>` takes that model type as the snapshot type and the
identity as the model function. In an implementation the interface is applied to what the types themselves have, and to the
values of the const arguments. A const argument that is a parameter or a constant of a generic parameter gives its own term.

Making and opening a trait value do the same at the hidden types. The arguments of an opened type's bound are read in the scope
where the trait value is opened. So a witness is checked for the model function that its type has, and no other.

## Examples

```
trait Faithful {
    logic fn same(a: Snap<Self>, b: Snap<Self>, h: @(<Self as Model>::model(a) === <Self as Model>::model(b))) -> @(a === b);
}
struct Tag { id: u32, note: u32 }                     // its model is written by hand, and is `id` alone
impl Faithful for bool { .. }                         // accept
impl Faithful for Tag { .. }                          // reject: two tags with one `id` can differ

trait Window<const N: usize> {
    logic fn start(i: Nat) -> Nat;
    logic fn inside(i: Nat, h: @(i < N)) -> @(Self::start(i) < N);    // accept
}
```
