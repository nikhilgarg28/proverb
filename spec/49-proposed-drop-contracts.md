# 49. Proposed: borrowed permissions in two modes, and `drop` with a contract (RFC 0049)

**Every rule in this chapter is proposed by
[RFC 0049](../design/rfcs/0049-drop-contracts.md). None is accepted and
none is implemented.** If the RFC is accepted, `perm.tuple.parts` and
`perm.merged` move to chapter 8, `gen.trait.perm.modes` to chapter 7, the
`values.drop.` rules to chapter 3, `mem.containers.drop` to chapter 9 and
`core.check.merged` to chapter 13. The existing rules listed at the end of
this chapter are then revised as it says.

## Borrowed permissions in two modes

r[perm.tuple.parts]
A `needs` entry whose type is a tuple stands for the *parts* of the tuple.
A tuple inside a tuple is its components in place, and `()` is no part. The
parts are those that the type has once associated types of known
implementations are reduced ([perm.lookup.normalize](08-permissions.md)).
Two tuples of types that have no value at run time are one type if their
parts are the same types in the same order: `(A)` is `A`, and `((), ())` is
`()`.

An entry `&mut (A, B)` is discharged part by part. Each part is found by its
type, as a `&mut` entry written at that place would be
([fn.contract.find](18-proposed-fungible-contracts.md)). An entry with no parts
is discharged as [fn.contract.unit](18-proposed-fungible-contracts.md) says.
Over all the entries of one call, shared ones included, a permission that
discharges a `&mut` part discharges nothing else. The one exception is the
two sides of a `Merged`; a part of that type is discharged as `perm.merged`
says. A part whose type is not known, as an associated type of a type parameter
is not, is found like any other: by exactly that type.

The entry stays one entry of the block and one position of a positional `#`
list. Its argument there is a group of places in parentheses, one for each
part in order, or one place of the tuple type
([values.place.tuple](03-values-and-places.md)). A place of the tuple type
is lent whole only by such a written argument; lookup finds parts. In the
body of the function the parts are separate permissions.

r[perm.merged]
`foundation::perm::Merged<A, B>`, which `std::perm` gives too, is the type of
a borrowed entry that asks for `A` and for `B`, though not for both at once.
`A` and `B` are its *sides*. Each is a type that an entry may have.
`Merged<A, ()>` is `A`, and `Merged<(), B>` is `B`.

- *At a call*, an entry `&mut Merged<A, B>` is discharged once for `A` and
  once for `B`, each as if the other were not there. So one permission may
  serve a part of `A` and a part of `B`. It serves at most one part of each,
  and no other entry of the call.
- *In a body*, a permission `m` that was borrowed as `&mut Merged<A, B>` is
  found where a part of `A` or a part of `B` is needed. All that one call
  takes from `m` comes from one side of it. Only the two sides of another
  `Merged` entry may come from different sides of `m`. If both sides have
  what is needed first, it comes from `A`. Written out, the sides are the
  places `m.left` and `m.right`. While one side is lent with `&mut`, all of
  `m` is lent. Afterwards nothing is known of the state of the other side.
- *Borrowed shared*, `&Merged<A, B>` is `&(A, B)`.

A `Merged` that is not one of its sides is only ever lent. It is not the type
of a parameter, a field, a local, a result or an entry taken by value. It is
`Fungible` as `A` and `B` are. In a `#` list its argument is
`Merged(a, b)`, with an argument for `A` and one for `B`, or one place that
the body holds as a `Merged` of that type.

At run time the sides are lent as a tuple of places is, first those of `A`,
then those of `B`. So the same address may be passed twice, and the backends
do not promise that these addresses differ.

```
fn both(..) needs(&mut (Journal, Journal))       // two journals
fn either(..) needs(&mut Merged<Journal, Journal>)   // one is enough
```

r[core.check.merged]
`Merged<A, B>` is a type of the core, equal to `A` where `B` is `()` and to `B`
where `A` is. The content of a place of that type is a pair of a content of `A`
and one of `B`. A place `m` of it has the places `m.left`, of type `A`, and
`m.right`, of type `B`. They are not apart, whatever `A` and `B` are. When a
`&mut` access through one ends, the content of `m` is a pair of what the access
left on that side and a new unknown on the other. `m` is never moved, opened,
replaced or taken apart.

In an argument for a parameter `&mut Merged<A, B>`, `merged(a, b)` is a place
if `a` is an argument for `&mut A` and `b` one for `&mut B`. `a` and `b` need
not be apart from each other. Both are apart from the call's other arguments.
When the call returns, the content of every place in `a` and in `b` is a new
unknown, and `final` of the parameter is the pair of the contents of `a` and
`b`.

r[gen.trait.perm.modes]
A trait whose method borrows permissions that each implementation chooses
declares two associated types, `Needs` and `NeedsMut`, and the method has
`needs(&Needs, &mut NeedsMut)`. An implementation defines both, writing `()`
for one that it does not use. Its method restates the entries as
[gen.trait.contract](07-generics.md) requires, by those names or with its own
definitions in their place, and leaves none out. In its body the parts of
each are separate permissions (`perm.tuple.parts`). `Iterator`, `Drop`, and
the traits that the library declares for closures to implement
([fn.closure.needs.type](133-proposed-closure-needs.md)) are declared so.

```
trait Iterator {
    type Item;
    type Needs: ?Discard + Fungible;
    type NeedsMut: ?Discard + Fungible;
    fn next(&mut self) -> Option<Item> needs(&Needs, &mut NeedsMut);
}
```

A type that holds two parts and uses one after the other combines what they
need so:

```
type Needs = (I::Needs, F::Needs);
type NeedsMut = Merged<I::NeedsMut, F::NeedsMut>;
```

A tuple is enough for `Needs`, because one permission borrowed with `&` may
serve several of its positions ([perm.tuple](08-permissions.md)). If one part
borrows a permission with `&` and the other borrows the same one with `&mut`,
no caller can lend both. Such a type puts that permission in its `NeedsMut`
only, and so has to know its parts.

## `drop` with a contract

r[values.drop.contract]
`Drop` has three associated types: what its method borrows shared, what it
borrows mutably, and what it gives.

```
trait Drop {
    type Needs: ?Discard + Fungible;
    type NeedsMut: ?Discard + Fungible;
    type Gives: ?Discard + Fungible;
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives);
}
```

An implementation defines all three, writing `()` for one that it does not
use, and restates the contract as `gen.trait.perm.modes` says. `drop` is not
called by name. `std::mem::drop` takes a value and lets it go:
`fn drop<T: ?Discard + Drop>(x: T) needs(&T::Needs, &mut T::NeedsMut) gives(T::Gives) {}`.

r[values.drop.call]
Wherever a value whose type implements `Drop` is dropped
([values.drop](03-values-and-places.md)), the call of its `drop` is checked as
a call written at that point: its `needs` entries are discharged from what is
in scope there, and what it gives enters scope there, unnamed. This holds at
the end of a scope, at an early exit, for a temporary, for `let _ = e;`, and
for the old value where a place is assigned. A function in which a value is
dropped where a need of its `drop` is not met is rejected. The error names the
value, the point and the need, and where the permission went if it was moved.
What `drop` gives is then subject to the ordinary rules: a permission that is
`Discard` may go unused, and a linear one must be consumed. `Gives` is
declared `?Discard`, so where it is not known, as `T::Gives` under a bound
`T: Drop`, it must be consumed ([gen.assoc.discard](07-generics.md)). A bound
`T: Drop<Gives = ()>` leaves nothing to consume.

r[values.drop.order]
Drops happen in the order that [values.drop](03-values-and-places.md) gives:
locals newest first. Permissions that have no value at run time, and proofs,
are not part of that order. At the end of a scope its run-time values are
dropped first. Each call finds its needs among everything that is still there,
the scope's own permissions included. What remains of the scope's permissions
and proofs is let go afterwards, under the ordinary rules. So a permission
bound after the value whose `drop` borrows it is still found. A need that is
met by a run-time value, as a vector's need for its arena is, is met only while
that value is there: an allocator declared after the vector is dropped before
it. What a `drop` gives is in scope from the drop on, as what a call written
there gives would be. At the end of a block it belongs to the enclosing scope,
and where control joins or a loop repeats, the ordinary rules for what each
path holds apply to it.

r[values.drop.before-gives]
Where a function returns, at the end of its body or at a `return`, its
parameters and locals are dropped, as `values.drop.order` says, before the
entries of its `gives` block are found. Its remaining permissions are let go
after that. So what a `drop` gives there may be what the function gives. This
holds of a written `drop` too: the fields that it leaves are dropped before
its own `gives` is found.

r[values.drop.discard]
A type is `Discard` exactly when a value of it may be dropped where nothing is
in scope:

- a struct or enum that implements `Drop` is `Discard` when its `Needs`,
  `NeedsMut` and `Gives` are all `()`;
- a struct or enum that implements no `Drop` is `Discard` when it is not
  declared `!Discard` and the type of every field is `Discard`, a field whose
  type is a parameter counting as that parameter does at the instantiation
  ([types.class.discard.param](02-types.md));
- a tuple, an array or a closure is `Discard` when every component or capture
  is. If it is not, but each of them is `Discard` or implements
  `Drop<Gives = ()>`, the compiler supplies the implementation that
  `values.drop.derive` writes for a struct with those fields. Otherwise it is
  linear. It has no declaration that could say so, and nothing in it is
  hidden;
- a union declares `!Discard` unless every field is `Discard`.

A type that implements `Drop` and is not `Discard` is not linear either: a
value of it is dropped only where `values.drop.call` accepts the call.
Wherever a rule of this specification excludes a linear type or requires a
value not to be linear in order to let it go, it excludes every type that is
not `Discard`, unless this chapter says otherwise. An unmarked type parameter
or associated type is not instantiated with such a type, and a static does not
have one.

A `Discard` type satisfies the bound `Drop`, and `Drop<Gives = ()>`: through
its implementation if it has one, and otherwise through one that the compiler
supplies, with all three types `()`, as it supplies the classes
([types.class.derive.compiler](02-types.md)).

r[values.drop.fields]
A struct or enum with a field whose type is not `Discard` must do exactly one
of three things: declare itself `!Discard`; implement `Drop`; or derive `Drop`
(`values.drop.derive`). Doing none is an error at the declaration. A field
whose type is a parameter marked `?Discard` does not count
([types.class.discard.param](02-types.md)). The fields that
[values.drop](03-values-and-places.md) drops after a written `drop` are those
still initialized at the end of its body. They are dropped there, once, in
declaration order, each by `values.drop.call` from what the body has in scope.
So the implementation's needs cover what its fields' drops need, and a linear
field is consumed in the body as today.

r[values.drop.derive]
`#[derive(Drop)]` on a struct or enum writes the implementation whose `drop`
has an empty body. It takes the distinct types of the fields, in order of first
appearance, a variant's fields following the previous variant's. Its `Needs` is
the tuple of their `Needs`, its `NeedsMut` the `Merged` of their `NeedsMut`,
nested to the right, and its `Gives` is `()`. The implementation has the bound
`P: Drop<Gives = ()>` for each parameter `P` marked `?Discard` that some field
cannot be dropped without. The implementations of `Drop` of the fields' types
say which these are: a field of type `P` asks it of `P`, and one of type
`Vec<P, A>` asks it of `P` and not of the allocator `A`. The implementation is
checked as written code is: it is rejected where a field is linear, or where what a
field's `drop` gives is linear. Where working out the two types comes back to a
type that is being worked out, as in a recursive type, `()` stands there: what
that type needs is already in the rest. So the
`NeedsMut` of `struct Tree { kids: Vec<Tree, Malloc> }` is `Malloc`. A type
that contains itself with other arguments writes its implementation. What a
field's `drop` gives that is `Discard` goes unused.

r[values.drop.param]
A type parameter or associated type marked `?Discard` and bounded by `Drop`
may be instantiated with any type that implements `Drop` or is `Discard`. Code
that it scopes over may let a value of it go where its needs are in scope, by
`values.drop.call`, and otherwise treats the value as linear
([types.param.discard](02-types.md)). An implementation of `Drop` for a
generic type may bound by `Drop` a parameter that the type marks `?Discard`,
and may constrain that parameter's `Gives` to `()`. It constrains neither
`Needs` nor `NeedsMut`, and adds no other bound to what the type declares.
Every `Discard` type meets such a bound. So an instance that the
implementation does not apply to has a parameter that is not `Discard`: its
values are linear, and no instance is `Discard` by its fields while the
implementation passes it by.

r[mem.containers.drop]
`Vec<T, A>` and `Box<T, A>` implement `Drop` where their elements can be
dropped:

```
impl<T: ?Discard + Drop<Gives = ()>, A: ?Discard + Allocator> Drop for Vec<T, A> {
    type Needs = T::Needs;
    type NeedsMut = Merged<A, T::NeedsMut>;
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives);
}
```

`Box` has the same three types. A `drop` lets the elements go, the last one
first, and then gives the block back to `A`. It allocates nothing and does not
need `Heap`.

- The rule is the same for every allocator. A container is dropped where
  `&mut A` can be lent, and nowhere else. So it is never `Discard`.
- Where `T` is linear, or its `drop` gives something, the container has no
  `Drop` and is linear. It is emptied and then ended by `deinit`, which stays.
- A `drop` says nothing about the state in which it leaves the allocator. So
  after it a program does not know how many loans of an arena are out, and asks
  `is_unused`, or ends the container by `deinit` instead.
- `clear` needs what the drops of the elements need.

A type that holds a block and does not say in its type whose it is, such as
`Parts` and `VacantBox`, stays linear.

## Existing rules this chapter would revise

These revisions are not in force. The rules named keep their accepted text
until the owner decides the RFC.

| Rule | Revision |
|---|---|
| `values.drop.trait` | Replaced by `values.drop.contract` |
| `values.drop.discharges` | "A type that implements `Drop` is `Discard`" is replaced by `values.drop.discard`. The rest stands: its `drop` consumes every linear field, and a type declared `!Discard` cannot implement `Drop` |
| `types.class.discard`, `types.class.default` | `Discard` is defined by `values.drop.discard`. There are three cases, not two: `Discard`, droppable where its needs are met, and linear |
| `types.class.copy` | The implementation of `Drop` that a `Copy` type does not have is a written or a derived one. The one that the compiler supplies (`values.drop.discard`) does nothing |
| `types.class.discard.fields` | Replaced by `values.drop.fields`: a field that is not `Discard` is what obliges the declaration, and deriving `Drop` is a third way to meet it |
| `types.class.derive`, `types.class.derive.compiler` | `Drop` may be written in a derive list (`values.drop.derive`). It is a trait, not a class. Its implementation is written out by the compiler and checked |
| `types.class.discard.param` | Its test of a field's type is `Discard` as `values.drop.discard` defines it. A tuple or an array of which a component is not `Discard` has the class that `values.drop.discard` gives it. The standard `Option` and `Result` derive `Drop` |
| `gen.impl.no-blanket` | The implementations of `Drop` that the compiler supplies (`values.drop.discard`) are a second exception. A written implementation takes its place |
| `elab.table`, its row on drops | A drop of a value whose type is a parameter marked `?Discard` and bounded by `Drop` is a call of the drop function passed for it, with its needs (`values.drop.param`). It is an error for a marked parameter without that bound |
| `perm.tuple.mut` | Replaced by `perm.tuple.parts`. A place of the tuple type may still be lent whole |
| `perm.tuple` | "Any other tuple of permissions is needed shared only" is removed |
| `gen.trait.perm` | Its example and text follow `gen.trait.perm.modes`: `type Needs` and `type NeedsMut`, and `fn total<I: Iterator<Item = u32>>(it: I) -> u32 needs(&I::Needs, &mut I::NeedsMut)` |
| `gen.std.iter` | `Iterator` is declared as in `gen.trait.perm.modes`. The `Needs` of an adapter is the tuple of its parts', its `NeedsMut` the `Merged` of theirs |
| `ops.for.iter` | The call of `next` in the expansion borrows the iterator's `Needs` and `NeedsMut` |
| `std.iter.callback`, `std.iter.needs`, `std.iter.consume` | `Mapper` and `Predicate` get `NeedsMut` beside `Needs`, each adapter has the `Merged` of its parts' `NeedsMut`, and the methods that consume an iterator borrow `&mut NeedsMut` too |
| `fn.closure.move.needs` | [RFC 0133](133-proposed-closure-needs.md) replaces it. With the two types of `gen.trait.perm.modes`, a closure's `&` entries belong to `Needs` and its `&mut` entries to `NeedsMut` (`fn.closure.needs.type`) |
| `mem.containers`, `mem.alloc.heap` | "None implements `Drop`" is replaced by `mem.containers.drop`. A container is still ended by a call that takes the allocator where its elements cannot be dropped |
| `types.param.discard`, `gen.assoc.discard` | An unmarked parameter or associated type cannot be instantiated with a type that is not `Discard` (`values.drop.discard`), linear or not. A marked one bounded by `Drop` may be let go where its needs are in scope (`values.drop.param`) |
| `values.drop`, `values.open.assign`, `ops.try.linear`, `ops.pat.linear`, `ops.matches`, `types.logical.held` | "Not linear" as the condition for letting a value go reads "its type implements `Drop` or is `Discard`", and the drop is checked by `values.drop.call`. Drop order is as `values.drop.order` adds |
| `values.drop.fields-out` | Unchanged in what is dropped. Each field dropped at the end of a written `drop` is a checked call (`values.drop.fields`) |
| `core.check.drop-def` | The same, and the type parameters of a `drop` may have the bound that `values.drop.param` allows beside those that the type declares |
| `core.ctx.drop` | `drop` exists also for a type that implements `Drop` and is not `Discard`, a tuple, an array or a closure included, and for a parameter marked `?Discard` and bounded by `Drop`. In each it is the call with its needs passed |
| `gen.trait.contract` | Unchanged, and relied on: an implementation restates `needs(&Needs, &mut NeedsMut)` exactly |
| `fn.closure.move.class` | A closure with a capture that is not `Discard` is not `Discard`. It may still be dropped, by `values.drop.discard`, where each such capture may be |
| `static.class` | Unchanged: the type of a static is `Discard`. [RFC 0134](https://github.com/nikhilgarg28/proverb/pull/824), a proposal, lets a static hold a container too |
| `mod.prelude` | `Drop` stays where it is listed. `Merged` is not in the prelude |
