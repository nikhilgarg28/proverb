# 80. Proposed: permissions as ordinary structs (RFC 0080)

**Every rule in this chapter is from
[RFC 0080](../design/rfcs/0080-permissions-as-structs.md), which the owner
accepted on 2026-12-16. None is implemented yet.** The build follows the
RFC's order: a Lean prototype, then the Lean model, then the compiler. When
it lands, these rules join chapters 2, 5, 8 and 13, and the permission
rules the RFC lists under Rules are removed or revised. Until then the
current chapters stay in force.

r[perm.struct]
A permission is an ordinary struct. Its identity is its logical generic
parameters (`Alive<k>`), its state is its logical fields, it is linear when
it is not `Discard`, and it is sealed by private fields: outside the module
that declares it and its descendants, a program cannot build a value of it, take one apart, or
move a field out of one (`mod.vis.default`). A permission with nothing else
to keep private has one private field of type `()`. The core enforces the
same visibility, so a sealed value reaches other code only through
functions of the declaring module. That module is trusted not to forge one;
[deed-forging-in-defining-module](../issues/deed-forging-in-defining-module.md)
records the gap.

r[logic.transport]
`o by h`, where `o` has a type whose logical arguments include `a` and `h`
proves `a == b`, is `o` at the type with `b` in place of `a`. Several
equalities may be given, `o by (h1, h2)`, each replacing one argument. It
applies to any type, not only to permissions. It moves `o`, costs nothing
at run time, and is the only way a value changes its type's logical
arguments: equality of logical terms, never of addresses or runtime values.

r[types.class.phantom]
`Phantom` is a marker trait for types with no runtime representation.
`()`, `!`, the logical types, the proof types, and a tuple or an array of
`Phantom` types are `Phantom`. So are a type parameter and an associated type
that are declared with the bound `Phantom`. Whatever is given for one must be
`Phantom`: the argument at each use of a function, a type or a trait, and the
type in each implementation. A `where` clause cannot ask for `Phantom` of an
associated type: the trait does that where it declares the type.

`#[derive(Phantom)]` on a struct, an enum or a union is accepted only when the
type of every field is `Phantom`, those of all variants included. An enum may
have only one variant then, since the tag of a second one is stored. The tag of
a union is logical (`types.union`), so a union may have any number. `Phantom` is
never derived without being asked for.

r[erase.phantom]
A value whose type is `Phantom` has no runtime representation: building,
moving, passing and returning it cost nothing, and a function's `Phantom`
parameters and results are absent from its compiled form. A reference to a
`Phantom` value passed as a parameter or a `needs` entry erases too; a
reference stored in a runtime place is an ordinary pointer.

r[fn.contract.entries]
An entry of `needs` or `gives` is a proof or a value, or a reference to a
value, whose type implements `Fungible`: any two values of the type are
equal, as its law `same(a: Snap<Self>, b: Snap<Self>) -> @(a === b)`
proves. `Fungible` is derived when each field's type is
`Fungible` or the field is fixed by a proof field over the type's logical
arguments, and may be implemented by hand with a proof of that law; it does
not require `Phantom`. A call finds a `needs` entry by its type among the
locals and entries in scope; it does not look inside the fields of a local.
Entries are appended to the function's parameters and results as ordinary
ones, and are erased exactly when their types are (`erase.phantom`).

r[fn.erase]
`#[attr(Erase)]` on a function marks it erased: its calls are removed from
the compiled program. It is accepted only when every parameter and its
result are `Phantom` or logical, its body has no loop and no recursive
call, it calls only erased functions and trusted functions listed as
erasable, it drops no value whose type implements `Drop` or is a type
parameter that may be given one that does, and it neither
aborts, enters a scope nor touches a static. A function without the mark
is never erased, whatever its types.

r[types.remains]
`Remains<T>` is the part of a value of `T` that must not be lost: the
fields, at any depth, whose types are not `Discard`, as a tuple in
declaration order, or `()` when there are none. The compiler computes it
from `T`'s declaration. A function that lets a value of `T` go without
dropping it returns its `Remains<T>`, so a linear part still has to be
consumed.

r[types.param.index]
A runtime struct, enum or union may take a logical parameter of any
logical type, not only of an opaque one; this replaces the opaque-type
clause of `types.param.logical` when built. A logical type argument is
still a variable, a named constant or a literal, never another expression. An index that
would be an expression is bound as a logical parameter or field, with a
proof that it equals the expression.

r[logic.fn.signature]
**Draft RFC 0246.** A logic fn's parameters and results have logical
types only. Write `self: ModelOf<Self>` for a model receiver or
`self: Snap<Self>` for a snapshot receiver. Bare `self` is permitted only
when the declaration establishes that `Self` is logical. It then has
type `Self`, which is its own model. A trait establishes this by naming
`Logical` as a direct or inherited supertrait (`gen.trait.super`). For
an impl, use the type in its header and its declared bounds, including
on a type parameter. The same test applies to a derived impl. Neither a
method's own bounds nor the set of current implementations qualifies a
trait. Reject bare `self` elsewhere and offer both written receiver types.
References, including `&self` and `&mut self`, are rejected.
A dot call in logic captures its runtime
receiver as specified by `logic.method.lookup`. Arguments pass what is
written (`logic.capture.written`), so a call to a snapshot method can
be written `x.same(snap!(y))` or `T::same(snap!(x), snap!(y))`.
A permission, being a runtime value, reaches logic only as a
snapshot.
