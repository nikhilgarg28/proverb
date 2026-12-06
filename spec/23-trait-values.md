# 23. Trait values (proposed)

These rules and the marked revision of `gen.no-dyn` in chapter 7 are
proposed by [RFC 0012](../design/rfcs/0012-trait-values.md). They are not
accepted or implemented. Open questions about them are in
[issues/trait-values.md](../issues/trait-values.md).

## The type

r[gen.dyn.type]
`dyn<S: B> F` is a trait value type. `S` is a type name bound in `F` and
nowhere else, `B` is a bound as written on a type parameter, and `F` is a
type that mentions `S`. A value of the type is a value of `F` with `S`
replaced by some type that satisfies `B`, together with that type's
implementation of `B`. Two trait value types are equal when their bounds
are equal and their `F`s are equal up to the name of `S`. `dyn T`, without
a binder, is not a type.

r[gen.dyn.layout]
`S` may occur in the erased form of `F` only as the target of an address:
as the argument of `Ptr`, or of a struct whose runtime fields mention it
only so, such as `Box`, `BoxIn`, `Ref` and `RefMut`. A trait value type in
which `S` occurs elsewhere is rejected. A trait value is represented by
the erased value of `F` and the address of a dictionary.

```
fn f(d: dyn<S: Show> Ref<k, S>) { .. }     // accept
fn g(d: dyn<S: Show> (S, u32)) { .. }      // reject: gen.dyn.layout
```

r[gen.dyn.class]
A trait value type has exactly the classes that `F` has when `S` is a type
parameter bounded by `B`. `S` is `Discard` unless `B` includes `?Discard`.

r[gen.dyn.model]
The model of a trait value is a value of an opaque logical type that
depends only on the trait value type. Equal snapshots have equal models,
and nothing else is known about it.

## Pack

r[gen.dyn.pack]
`pack e` requires an expected trait value type `dyn<S: B> F`. The type of
`e` must be `F` with `S` replaced by a type `C`, found by matching, for
which `B`, including its associated-type equalities, holds where `pack` is
written. `C` may be a type parameter or a type introduced by an unpack; its
implementation is then the one its bound supplies. `pack` takes `e` by
value.

## Unpack

r[gen.dyn.unpack]
A trait value place `d` of type `dyn<S: B> F` has three scopes, written
with a type name `T` in the position of a type argument and used only as
the expression of a `using` statement ([ops.using](06-operations.md)).
`d.unpack<T>()` holds `d` shared for the block and binds the name to a
read-only place of type `F[S := T]`. `d.unpack_mut<T>()` holds `d`
exclusively and binds an exclusive place of that type. `d.unpack_owned<T>()`
moves `d` and binds a local of that type. In the block, `T` is a type that
satisfies `B`, with the members, contracts, laws and associated types the
bound gives a type parameter.

r[gen.dyn.unpack.fresh]
The type `T` an unpack introduces is distinct from every other type,
including the type introduced by another unpack of the same trait value.
A name already in scope as a type cannot be used for it.

r[gen.dyn.unpack.escape]
`T` is local to the block, as a `using` key is
([ops.using.key](06-operations.md)). No value, proof or permission whose
type mentions `T` is returned from the block or assigned to a place
declared outside it, and a fact in which any term has a type that mentions
`T` is not known after the block. A proof whose proposition mentions no
such term may leave it.

## Method calls

r[gen.dyn.method]
A dot call `d.m(args)` on a trait value place `d`, where the trait value
type has no method `m` and `m` is a method of a trait in `B` with receiver
`&self` or `&mut self`, means `{ using x = d.unpack<T>(); x.m(args) }`, or
the same with `unpack_mut`, for a new `T`. A method whose receiver is
`self` is not called on a trait value this way.

r[gen.dyn.no-impl]
A trait value type implements none of the traits of its bound.

## Compilation

r[gen.dyn.compile]
The dictionary of a trait value holds the members of the traits of `B`
and of their supertraits, the layout and drop of the hidden type, and the
layouts of the associated types `B` does not fix. Code checked with a type
introduced by an unpack, and every generic function it instantiates with
such a type, is compiled with dictionaries in every build profile.
