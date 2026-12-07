# 23. Trait values (proposed)

These rules and the marked revisions of `gen.no-dyn`, `ops.using` and
`core.syntax.none` are proposed by
[RFC 0012](../design/rfcs/0012-trait-values.md). They are not accepted or
implemented. Open questions about them are in
[issues/trait-values.md](../issues/trait-values.md).

## The type

r[gen.dyn.type]
`dyn<S: B> F` is a trait value type. `S` is a runtime type name bound in
`F` and nowhere else, `B` is a bound as written on a type parameter, naming
at least one trait, and `F` is a runtime type that mentions `S` at least
once outside a projection. A value of the type is a value of `F` with `S`
replaced by some type that satisfies `B`, together with that type's
implementations of the traits of `B`. Two trait value types are equal when
their bounds name the same traits with the same associated-type equalities
and the same `?Discard`, in any order and without adding supertraits, and
their `F`s are equal up to the name of `S`. `dyn T`, without a binder, is
not a type.

r[gen.dyn.layout]
Every occurrence of `S` in `F` is an argument of `Ptr`, `Box`, `BoxIn`,
`Ref` or `RefMut`. A trait value type in which `S` occurs elsewhere is
rejected.

```
fn f<k: Lifetime>(d: dyn<S: Show> Ref<k, S>) { .. }     // accept
fn g(d: dyn<S: Show> (S, u32)) { .. }                   // reject: gen.dyn.layout
```

r[gen.dyn.class]
A trait value type has exactly the classes that `F` has when `S` is a type
parameter bounded by `B`. `S` is `Discard` unless `B` includes `?Discard`.

r[gen.dyn.model]
The snapshot, the model and the `Held` of a trait value are values of
opaque logical types that depend only on the trait value type. Equal
snapshots have equal models. Nothing else is known about them: after a
`pack!`, and after an `unpack_mut` or `unpack_owned` scope, the content of
the trait value is a new term about which no fact is known.

## Pack

r[gen.dyn.pack]
`pack!(e)` makes a trait value. It requires an expected trait value type
`dyn<S: B> F`, given by a type annotation, a declaration, the type of a
parameter at a call, or the result type of the enclosing function. The
type of `e` must be `F` with `S` replaced by a sized type `C`, found by
matching occurrences of `S` outside projections, and `C` must satisfy `B`
where `pack!` is written: its implementations, its associated-type
equalities, and `Discard` unless `B` includes `?Discard`. `C` may be a type
parameter or a type introduced by an unpack; its implementations are then
the ones its bound supplies. `pack!` takes `e` by value.

r[gen.dyn.pack.keys]
Every `using` key and every type introduced by an unpack that `C` mentions
must be mentioned by the trait value type itself, for example through an
associated-type equality such as `Needs = Alive(k)`. The rules that keep
them inside their blocks ([ops.using.key](06-operations.md),
`gen.dyn.unpack.escape`) then apply to the trait value by its type alone.

## Unpack

r[gen.dyn.unpack]
A trait value place `d` of type `dyn<S: B> F` has three scopes, written
with a type name `T` in the position of a type argument and used only as
the expression of a `using` statement or its block form, never in a
pattern of several scopes. `d.unpack<T>()` holds `d` shared for the block
and binds the name to a read-only place of type `F[S := T]`.
`d.unpack_mut<T>()` holds `d` exclusively and binds an exclusive place of
that type. `d.unpack_owned<T>()` moves `d` and binds a local of that type.
In the block, `T` is a type that satisfies `B`, with the members,
contracts, laws and associated types the bound gives a type parameter.

r[gen.dyn.unpack.fresh]
The type `T` an unpack introduces is distinct from every other type,
including the type introduced by another unpack of the same trait value.
A name already in scope as a type cannot be used for it.

r[gen.dyn.unpack.escape]
`T` is in scope only in the block. After the block, no type, term, fact,
capture or inferred type mentions it. A term mentions `T` if it has a type
that mentions `T` or uses a member of `T`; a `move` closure mentions `T` if
a capture's type or its body does. The facts known after the block are
those known before it, the facts established in it that mention neither
`T` nor a name local to the block, and the propositions of proofs that
leave it; no other consequence of a fact that mentions `T` is kept. Every
linear value and permission whose type mentions `T` is consumed in the
block. A `return`, or the tail of a function body, inside the block
discharges the function's `gives` before the scope ends.

r[gen.dyn.fn-address]
A function address whose type or generic arguments mention a type
introduced by an unpack is rejected.

## Method calls

r[gen.dyn.method]
A dot call `d.m(args)` on a trait value place `d`, reached directly or
through `Deref` ([ops.deref.dot](06-operations.md)), where `m` is a method
of a trait in `B` or of a supertrait, with receiver `&self` or `&mut self`
and a result without a mode, means `{ using x = d.unpack<T>(); x.m(args) }`,
or the same with `unpack_mut`, for a new `T`. A name that more than one
trait of `B` declares is not called this way. A method whose receiver is
`self` is not called on a trait value this way.

r[gen.dyn.no-impl]
A trait value type implements no trait except `Model`, with the model of
`gen.dyn.model`, and a derived trait through its one blanket
implementation ([gen.impl.no-blanket](07-generics.md)). No implementation
may name a trait value type.

## Compilation

r[gen.dyn.compile]
A trait value is represented by the erased value of `F` and one dictionary
address for each trait of `B`. A dictionary holds the members of its trait,
with every generic method compiled with dictionaries, the addresses of its
supertraits' dictionaries, the dictionaries that the trait's associated-type
bounds require, the layout and drop of the hidden type, and the layout and
drop of each associated type `B` does not fix. Code checked with a type
introduced by an unpack, and every generic function reached from it with
that type among its arguments, directly or through other generic functions,
is compiled with dictionaries in every build profile, including inside a
specialized instance of the function that contains the unpack.
