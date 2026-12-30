# 108. Proposed: proofs about types that contain themselves

These rules are from [RFC 0108](../design/rfcs/0108-recursive-types-in-proofs.md),
which the owner accepted on 2026-12-25. None is implemented yet. When they are, the
`types.*` rules move to chapter 2 beside `types.logical.snapshot` and the
`core.*` rules to chapter 13.

r[types.snapshot.recursive]
A runtime struct, enum or union that contains itself has a snapshot, as every
other runtime type does ([types.logical.snapshot](02-types.md)), when each
place it stands in meets
[types.snapshot.recursive.held](108-proposed-recursive-types-in-proofs.md).
Its fields and variants are read, matched and compared as those of any
other. If it does not implement `Model`, its model is its snapshot. A type
that contains itself and does not meet the condition has no snapshot. It can
be used at run time, and a proposition about a value of it is P0291, which
names the field that does not meet the condition.

r[types.snapshot.recursive.held]
A struct, enum, union or logical type `D` *holds* its type parameter `P` when

1. each field's type mentions `P` only as the whole type, as a component of
   a tuple, or as an argument of a declaration that holds that parameter;
2. no such declaration takes, beside `P`, a logical argument that names a
   field of `D` and that its own snapshot type keeps
   ([core.check.snapshot.inductive](108-proposed-recursive-types-in-proofs.md));
3. no proof field of `D` mentions a field whose type mentions `P`.

A tuple holds its components, and a `Static<X>` holds `X`. `Snap<X>` is read as `X`, and `ModelOf<X>` as
the model type of `X`. A parameter met again while it is being checked, as in
`List<A>`'s own `Cons(A, List<A>)`, counts as held. Three mentions of `P` do
not count anywhere in this rule: as the target of a `Ptr`, as the type whose
size or alignment is asked, and in `typeid`. An array, a slice, a function
type and a trait value do not hold the types in them. Private fields are read.

A type `T` that contains itself meets the condition when 1 and 2 hold with
`T` itself, at its own parameters in order and unchanged, in place of `P`, and
no other type that `T` mentions contains `T` in its declaration.

r[types.snapshot.recursive.proof]
A proof field of a type `T` that contains itself is P0291 at that field when
its proposition mentions `Snap<T>`, or a field whose type mentions `T` other
than as the target of a `Ptr`. An invariant about such fields is stated by a
logic fn over a type without the proof, and held by a struct that contains
both.

r[types.snapshot.size]
Each runtime struct, enum and union `T<A1, .., An>` has a pure logic fn
`T::measure_by(s: Snap<T<A1, .., An>>, f1, .., fm) -> Nat`, with one function
for each type parameter that `T` counts, in the order of the parameters, where the
one for `Ai` takes a `Snap<Ai>` to a `Nat`. `T` *counts* `Ai` when the type of one
of its fields does: `Ai` itself; `Snap<X>`, an array or a slice of `X`, or a tuple
with a component `X`, where `X` counts `Ai`; and a struct, enum or union type
`D<B..>` where some `Bj` counts `Ai` and `D` counts its parameter `j`. Every other
type counts nothing: a pointer, a borrow, a function type, a proof, a projection.
`Box<T, A>` counts `T` and not `A`. A type that counts no parameter also has
`T::measure(s: Snap<T<A1, .., An>>) -> Nat`, equal to `measure_by` with no
function. The measure of a value is one more
than the sum over its fields of: `fi` of a field that holds an `Ai`;
`D::measure_by` of a field of a struct, enum, union or `List` type `D<B..>`,
given the measure of each `B` it counts; the measure of the list of its elements
for an array or a slice; the sum of the components of a tuple; and nothing for
any other field. `Snap<X>` is read as `X`, and a union is counted as an enum.
For a struct the compiler gives `T::measure_eq(s, ..)`, the equation that states
the sum over the fields of `s`; for each variant `V` it gives `T::measure_eq_V`,
as [types.logical.size](33-proposed-recursive-logical-types.md) does. An
equation is visible where the fields it names are. No equation is used unless
the program calls it. One of these names means a function of `T` or of a trait in
scope that `T` implements, where the program may name one there, and else the
compiler's. The equations are always about the compiler's number.

A container with private fields states a public lemma for its elements:
`Box::smaller(b, f)` proves `f(Box::value(b)) < Box::measure_by(b, f)`, and
`Vec::smaller(v, i, f, h)` proves it for element `i`, where `h` proves that `i`
is less than the length. Measures also count the structs inside a container, so
that of a `Box` is larger than its value's by more than one, and no program may
rely on by how much. A logic fn that recurses on a snapshot through a container
uses such a measure in `#[decreases(..)]` (`logic.fn.total`).

r[core.check.snapshot.inductive]
The snapshot type of each runtime struct, enum and union is an inductive
declaration of the logic, admitted as
[core.decl.inductive](33-proposed-recursive-logical-types.md) states. It has
one constructor per variant (`mk` for a struct) and one constructor argument
per field, of the field's snapshot type. Its parameters are the type
parameters, and those of the following that a constructor argument's type
mentions: the layout of a type parameter, its model type and associated
types, the logical values of its trait members, and the declaration's own
logical parameters. A proof field is a constructor argument, so what it
mentions is kept. The layout of a type is computed before its snapshot type
is declared. Two declarations have different snapshot types.

r[core.check.snapshot.ptr]
The logic has one type of pointers, `Ptr`, with no parameter. The snapshot
and the model of a `Ptr<T>` are of that type for every `T`. The type of the
target is checked by the source types and is not part of the value.

## Existing rules this chapter would revise

The owner accepted these revisions with the RFC. The rules named keep their text
until each revision is built.

| Rule | Revision |
|---|---|
| `core.decl.inductive` | "Snapshots of runtime types keep their sum and product encoding" becomes "Snapshots of runtime types are such declarations too (`core.check.snapshot.inductive`)". This reopens part of R1 of RFC 0031. |
| `types.logical.model.structural` | Adds a row: a type that contains itself has its snapshot as its model. |
| `core.syntax.terms` | `cases` and `model` "read the snapshot encoding". `cases t` becomes the case analysis of the named type, and `model t` still builds the model from the fields. |

[D150](../design/decisions/default-layout-opaque.md) says that default layout
is opaque to proofs. The owner's decision of 2026-12-23, that proofs compute
sizes from the fields, is recorded where that is built. This chapter needs
only that a layout does not mention a snapshot type.
[D108](../design/decisions/dependent-snapshot-products-in-core.md) describes
the nested pairs of today, and is superseded for structs, enums and unions
when this is built.
