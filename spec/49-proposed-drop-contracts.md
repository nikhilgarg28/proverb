# 49. Proposed: borrowed permissions in two modes, and `drop` with a contract (RFC 0049)

**Every rule in this chapter is from
[RFC 0049](../design/rfcs/0049-drop-contracts.md), which the owner accepted
on 2026-12-26. None is implemented yet.** With the build, `perm.tuple.parts` and
`perm.merged` move to chapter 8, `gen.trait.perm.modes` to chapter 7, the
`values.drop.` rules to chapter 3, `mem.alloc.needs` and
`mem.containers.drop` to chapter 9 and `core.check.merged` to chapter 13. The existing rules listed at the end of
this chapter are then revised as it says.

The [owner’s decision of 2026-12-26](../design/decisions/rfc-0049-accepted.md)
includes the [revisions at the end of this chapter](#existing-rules-this-chapter-would-revise).
The note there awaiting a decision predates acceptance of RFC 0049.
The original chapters keep their earlier wording until the changes are built.

## Borrowed permissions in two modes

r[perm.tuple.parts]
A `needs` entry whose type is a tuple stands for the *parts* of the tuple.
A tuple inside a tuple is its components in place, and `()` is no part. The
parts are those that the type has once associated types of known
implementations are reduced ([perm.lookup.normalize](08-permissions.md)).

A type *has no parts* if it is `()`, or a tuple or a `Merged` (`perm.merged`)
of types that have none. The `Needs` and `NeedsMut` that a type parameter or
an associated type has for `Drop` have none unless it is marked `?Discard`
(`values.drop.discard`). This is about what an entry asks for and not about
which types are the same: `((), ())` and `()` stay two types, and so do
`(A, (B, C))` and `(A, B, C)`.

An entry `&mut (A, B)` is discharged part by part. Each part is found by its
type, as a `&mut` entry written at that place would be
([fn.contract.find](18-proposed-fungible-contracts.md)). An entry without
parts asks for nothing. Over all the entries of one call, shared ones
included, a permission that discharges a `&mut` part discharges nothing else.
The one exception is the sides of a `Merged`; a part of that type is
discharged as `perm.merged` says. A part whose type is not known, such as
`T::NeedsMut` of a type parameter marked `?Discard`, is found like any other:
by exactly that type.

The entry stays one entry of the block and one position of a positional `#`
list. Its argument there is a group of places in parentheses, one for each
part in order, or one place of the tuple type
([values.place.tuple](03-values-and-places.md)). For an entry without parts
the group is `()`. A place of the tuple type is lent whole only by such a
written argument; lookup finds parts. In the body of the function the parts
are separate permissions.

r[perm.merged]
`foundation::perm::Merged<A, B>`, which `std::perm` gives too, is the type of
a borrowed entry that asks for `A` and for `B`, though not for both at once.
Its *sides* are `A` and `B`. A side that is a `Merged` itself is its own sides
in place. Each side is a type that an entry may have.

- *At a call*, an entry `&mut Merged<A, B>` is discharged once for each side,
  each time as if the other sides were not there. So one permission may serve
  a part of several sides. It serves at most one part of each, and no other
  entry of the call. A side without parts asks for nothing.
- *In a body*, an entry of a call is looked for outside every `Merged` first.
  If it is not there, it is looked for in the permission `m` that came into
  scope last among those that were borrowed as a `&mut Merged<A, B>` and have
  it in one of their sides. All that one call takes from `m` comes from one
  side, the first that has all of it. A call for which no side has all of it is
  rejected. One case is different: if all that the call takes from `m` is for
  one `Merged` entry, each side of that entry is looked up by itself, and two
  of them may come from different sides of `m`.
- *Written out*, the sides are the places `m.left`, of type `A`, and
  `m.right`, of type `B`. To write to one side, or to lend it with `&mut`, is
  to write to all of `m`, or to lend all of it. Nothing is then known of the
  state of the other side, and at a join or a loop all of `m` counts as
  written.
- *Borrowed shared*, an entry `&Merged<A, B>` asks for what `&(A, B)` asks
  for, and its body may read both sides at once.

No value of the type `Merged<A, B>` is ever made. It is an unsized type, as
`str` is, and so is a tuple with a component of an unsized type. A parameter
may borrow it, as an entry may
([fn.contract.sugar](135-proposed-contracts-as-parameters.md)). It is not the
type of a field, a local or a result, or of a parameter or an entry taken by
value. It is not given for a type parameter
([types.static](52-proposed-static-data.md), P0263), except for one of `Merged`
itself. It is `Fungible` if `A` and `B` are, and has no other class. Its
argument, in parentheses or in a `#` list, is `Merged(a, b)`, with an argument
for `A` and one for `B`, which may be the same place, or one place that the
body holds as a `Merged` of that type.

At run time the sides are lent as a tuple of places is, first those of `A`,
then those of `B`. So the same address may be passed twice, and the backends
do not promise that these addresses differ.

```
fn both(..) needs(&mut (Journal, Journal))       // two journals
fn either(..) needs(&mut Merged<Journal, Journal>)   // one is enough
```

r[core.check.merged]
`Merged<A, B>` is a type of the core. The content of a place of that type is a
pair of a content of `A` and one of `B`. A place `m` of it has the places
`m.left`, of type `A`, and `m.right`, of type `B`. They are not apart, whatever
`A` and `B` are. A step that gives a place in one of them a new content, by an
assignment, a `replace` or the end of a `&mut` access, gives the other one a
content of which nothing is known. Where a rule asks which places a join point
or a loop lists, or which place a call changes, a place in `m` counts as `m`.
`m` is never moved, opened, replaced or taken apart.

In an argument for a parameter `&mut Merged<A, B>`, `merged(a, b)` is a place
if `a` is an argument for `&mut A` and `b` one for `&mut B`. `a` and `b` need
not be apart from each other. Both are apart from the call's other arguments.
When the call returns, the content of every place in `a` and in `b` is a new
unknown, and `final` of the parameter is the pair of the contents of `a` and
`b`.

`none` is an argument for a parameter `&T` or `&mut T` where `T` has no parts
(`perm.tuple.parts`), a type parameter's `Needs` included. It borrows nothing.

r[gen.trait.perm.modes]
A trait whose method borrows permissions that each implementation chooses
declares two associated types, `Needs` and `NeedsMut`, and the method has
`needs(&Needs, &mut NeedsMut)`, beside what it asks of every implementation. So
does each such method if there are more. An implementation defines both, writing `()`
for one that it does not use. Its method restates the entries as
[gen.trait.contract](07-generics.md) requires, by those names or with its own
definitions in their place, and leaves none out. In its body the parts of each
are separate permissions (`perm.tuple.parts`). Either type may be unsized, as
the `Target` of `Deref` may ([ops.deref.trait](148-proposed-deref.md)). So where
generic code does not know which type `T::NeedsMut` is, it may lend a
permission of it, name it in an entry, a tuple or a `Merged`, and nothing else.
It is an error to move one, to take or give one by value, or to give the type
for a type parameter (P0263). `Iterator`, `Drop`, `Allocator`
(`mem.alloc.needs`), and the traits that the library declares for closures to
implement ([fn.closure.needs.type](133-proposed-closure-needs.md)) are declared
so.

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
only, and so has to know its parts. A closure that only reads a permission may
have a `&mut` entry for it, and then goes with a part that changes it.

A closure passed for a closure type such as `|A| -> R` has its permissions
borrowed by the call that passes it, until that call returns
([fn.closure.needs.lent](133-proposed-closure-needs.md)), since the function
may call it at any time. So that call lends none of them to a `NeedsMut` as
well. It is rejected as one that needs two permissions, and the error names the
closure and its entry.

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

An implementation that a program writes is the type's *own* `drop`. It takes
the whole value, so such a value is not taken apart
([values.open.owned](03-values-and-places.md)). Every other implementation is
*supplied* by the compiler (`values.drop.discard`, `values.drop.derive`). It
says what it takes to drop the fields one by one, and adds nothing to that. A
value whose type has a supplied one is opened, matched and destructured like
any other, and what is left of it is dropped field by field, each by
`values.drop.call`. A rule with a condition on whether a type implements `Drop`
means its own `drop`. The exceptions are the bound `Drop` and the question
whether a value may be let go.

Whether a type has a `drop` of its own is asked at the types as they are where
the code is checked. Under a parameter marked `T: ?Discard` without a bound
`Drop`, the `drop` of `Vec<T, A>` does not apply. There a function of `Vec`'s
module may take the vector apart, and it may do so whatever `T` is at a call.
That is how `deinit` and `into_parts` end a container without its `drop`.

r[values.drop.call]
Wherever a value whose type implements `Drop` is dropped
([values.drop](03-values-and-places.md)), the call of its `drop` is checked as
a call written at that point: its `needs` entries are discharged from what is
in scope there, and what it gives enters scope there, unnamed. This holds at
the end of a scope, at an early exit, for a temporary, for `let _ = e;`, and
for the old value where a place is assigned. A function in which a value is
dropped where a need of its `drop` is not met is rejected. The error names the
value, the point and the need, and where the permission went if it was moved. A
whole value with a supplied `drop` is checked as one call too, and not as one
for each field. What `drop` gives is then subject to the ordinary rules: a
permission that is `Discard` may go unused, and a linear one must be consumed.
`Gives` is declared `?Discard`, so where it is not known, as `T::Gives` under a
bound `T: Drop`, it must be consumed ([gen.assoc.discard](07-generics.md)). A
bound `T: Drop<Gives = ()>` leaves nothing to consume.

r[values.drop.order]
Drops happen in the order that [values.drop](03-values-and-places.md) gives:
locals newest first. A permission without a name counts as a local from where
it came into scope. Proofs, and permissions whose type is `Phantom` and has no
`drop` of its own, are not part of that order. At the end of a scope everything
else in it is dropped first, but for what the function gives
(`values.drop.before-gives`). Each call finds its needs among all that is still
there, the scope's own permissions included. Then the proofs and those
permissions are let go, under the ordinary rules. So a permission bound after
the value whose `drop` borrows it is still found. A need that is met by a value
that exists at run time, as a vector's need for its arena is, is met only while
that value is there: an allocator declared after the vector is dropped before
it.

At the end of a `using` block, on every way out, the drops of its locals come
before anything that ends the block, its `exit` and the `end` of a period
([ops.using.period.one](145-proposed-block-lifetimes.md)), and find the
permission that the block holds. What ends the block takes that permission from
the block's place ([ops.using.deed](06-operations.md)) after them. Only if the
place is empty before the drops, and a local declared in the block holds such a
permission, is that one taken, and before the drops.

What a `drop` gives is in scope from the drop on, as what a call written there
gives would be, and may fill the empty place of a `using`. At the end of a
block it belongs to the enclosing scope, like what the block's last expression
gives ([fn.contract.tail](135-proposed-contracts-as-parameters.md)). An entry
that this rule keeps in the block, because its type mentions a local of the
block, is let go there, which is an error if it is linear. Where control joins
or a loop repeats, the ordinary rules for what each path holds apply.

r[values.drop.before-gives]
Where a function returns, at the end of its body or at a `return`, the entries
of its `gives` block that are not written out are looked for first, among what
is in scope there. What an entry finds is *kept*: it is not dropped, the drops
may still borrow it, and the function gives it in the state in which they leave
it. Then the function's parameters and locals are dropped, as
`values.drop.order` says. An entry that has found nothing takes a permission of
its type that one of these drops gives, the one given last if there are more.
That one is kept from then on too. The proofs of the block are found last, and
the remaining permissions are let go.

An entry that is written out is a value that has been moved before the drops,
like the function's result. So they do not find it. This rule holds of a
written `drop` too: the fields that it leaves are dropped before its own
`gives` is complete.

r[values.drop.discard]
A type is `Discard` if any code may let its values go. It follows from the
declarations:

- a struct or enum with a `drop` of its own or a derived one is `Discard` when
  its `Needs` and `NeedsMut` have no parts and its `Gives` is `()`. An instance
  that its own `drop` does not apply to (`values.drop.param`) is linear, as if
  it were declared `!Discard`, whatever its fields are. One that a derived
  `drop` does not apply to is linear because of a field, and moving that field
  out ends it;
- any other struct or enum is `Discard` when it is not declared `!Discard` and
  the type of every field is `Discard`, a field whose type is a parameter
  counting as that parameter does at the instantiation
  ([types.class.discard.param](02-types.md));
- a tuple, an array or a closure is `Discard` when every component or capture
  is. If it is not, but each of them is `Discard` or implements `Drop`, the
  compiler supplies the `drop` that `values.drop.derive` gives a struct with
  those fields. Otherwise, or where that rule refuses the derive, it is linear.
  It has no declaration that could say so, and nothing in it is hidden;
- a trait value type is `Discard` when its body is
  ([gen.any.class](23-trait-values.md)). If it is not, the compiler supplies
  the `drop` of its body, worked out as `values.drop.derive` says for a struct
  with that one field, provided that its three types name nothing that the
  trait value type binds, neither a hidden type nor a hidden logical value such
  as a lifetime. Otherwise it is linear;
- a union declares `!Discard` unless every field is `Discard`.

A type that implements `Drop` and is not `Discard` is not linear either: a
value of it is dropped only where `values.drop.call` accepts the call.
Wherever a rule of this specification excludes a linear type or requires a
value not to be linear in order to let it go, it excludes every type that is
not `Discard`, unless this chapter says otherwise. An unmarked type parameter
or associated type is not instantiated with such a type, and a static does not
have one.

Every `Discard` type satisfies the bound `Drop<Gives = ()>`, and its other two
types have no parts. It does so through its implementation if it has one, and
otherwise through one that the compiler supplies, with all three types `()`,
as it supplies the classes
([types.class.derive.compiler](02-types.md)). So generic code drops a value of
an unmarked type parameter without listing anything.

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
field is consumed in the body as today. A payload of an enum is taken out by a
`match` on `self` by value, which only the type's own `drop` may do to it.
After that nothing of `self` is left to drop.

r[values.drop.derive]
`#[derive(Drop)]` on a struct or enum asks the compiler to supply its `drop`,
as `#[derive(Copy)]` asks for a class. This `drop` lets the fields go in the
order of [values.drop](03-values-and-places.md) and does nothing else. Its
types are worked out from those of the fields, taken in declaration order, a
variant's after the previous variant's:

- `Gives` is `()`.
- `Needs` is made from the parts of the fields' `Needs` (`perm.tuple.parts`),
  without those that are a side of `NeedsMut` or a part of one, since the
  field's `drop` finds them there. With no part it is `()`, with one it is that
  type, and with more it is their tuple.
- `NeedsMut` is made from the sides of the fields' `NeedsMut`
  (`perm.merged`), where a type that is no `Merged` is one side. Each side is
  written as its parts: as that type if there is one, and as their tuple if
  there are more. With no side it is `()`, with one it is that side, and with
  more it is their `Merged`, nested to the right.
- In both lists a type that is there already is left out, and so is one
  without parts.
- Where a field leads to a type that this working out has met before, as in a
  recursive type, that type adds nothing. What it needs is in the lists
  already, unless a type on the way puts it in a tuple with other permissions.
  Then the check of the derive finds that something is missing and refuses it.

So the `NeedsMut` of `struct Tree { name: Vec<u8, Malloc>, kids: Vec<Tree, Malloc> }`
is `Malloc`. The types are worked out once, for the declaration at its own
parameters, and an instance has them with its arguments put in.

The implementation has the bound `P: Drop<Gives = ()>` for each parameter `P`
marked `?Discard` that some field cannot be dropped without. The
implementations of `Drop` of the fields' types say which these are: a field of
type `P` asks it of `P`, and one of type `Vec<P, A>` asks it of `P` and not of
the allocator `A`. The derive is checked as a written `drop` is. It is refused
where a field is linear, where what a field's `drop` gives is linear, where
what a field needs mentions another field, and for a type that contains itself
with other arguments. Such a type writes its own `drop` or is declared
`!Discard`. What a field's `drop` gives that is `Discard` goes unused.

r[values.drop.param]
A type parameter or associated type marked `?Discard` and bounded by `Drop` may
be instantiated with any type that implements `Drop` or is `Discard`. Code that
it scopes over may let a value of it go where its needs are in scope, by
`values.drop.call`, and otherwise treats the value as linear
([types.param.discard](02-types.md)). An implementation of `Drop` for a generic
type may bound by `Drop` a parameter that the type marks `?Discard`, and may
constrain that parameter's `Gives` to `()`. It constrains neither `Needs` nor
`NeedsMut`, and adds no other bound to what the type declares. Every `Discard`
type meets such a bound. An instance to which the implementation does not apply
is linear (`values.drop.discard`). So wherever a value is let go implicitly,
the `drop` that its declaration writes is called. Only code that takes the
value apart ends it without (`values.drop.contract`).

r[mem.alloc.needs]
`Allocator` has the two types of `gen.trait.perm.modes`, and both of its
methods borrow them, `alloc` beside `&Heap`:

```
pub trait Allocator: Fungible {
    type Needs: ?Discard + Fungible;
    type NeedsMut: ?Discard + Fungible;
    logic fn id() -> Issuer;
    fn alloc(&mut self, size: usize, align: usize) -> Option<..>
        needs(&Heap, &Needs, &mut NeedsMut, ..);
    fn free<a: Loc, n: Nat>(&mut self, raw: Raw<a, n>)
        needs(&Needs, &mut NeedsMut, ..);
}
```

An allocator names in them what its methods use beside itself and `Heap`: an
allocator that it gets memory from and does not own, or what it takes to wait
for a lock. Both are `()` for `Malloc` and `NoPages`. `Arena<k, B>` owns `B`
and has the two types of `B`. Its `reset`, `finish` and `finish_in`, which
return pages to `B`, borrow them too.

A function that asks an allocator `A` for memory, or gives some back, and does
not know which type `A` is, needs `&A::Needs` and `&mut A::NeedsMut` beside
`&mut A`. So do the functions of `Vec` and `Box` that need `&mut A`. These are
three entries whatever stands behind `A`, because each allocator names in its
own two types what the one behind it needs. Where `A` is known and needs
nothing of its own, the two have no parts and ask for nothing.

r[mem.containers.drop]
`Vec<T, A>` and `Box<T, A>` implement `Drop` where their elements can be
dropped:

```
impl<T: ?Discard + Drop<Gives = ()>, A: ?Discard + Allocator> Drop for Vec<T, A> {
    type Needs = (A::Needs, T::Needs);
    type NeedsMut = Merged<(A, A::NeedsMut), T::NeedsMut>;
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives);
}
```

`Box` has the same three types. A `drop` lets the elements go, the last one
first, and then gives the block back to `A`. It allocates nothing and does not
need `Heap`.

- The rule is the same for every allocator. A container is dropped where
  `&mut A` can be lent and what `A` needs itself (`mem.alloc.needs`), and
  nowhere else. So it is never `Discard`.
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
| `types.class.copy` | The implementation of `Drop` that a `Copy` type does not have is one of its own or a derived one |
| `types.class.discard.fields` | Replaced by `values.drop.fields`: a field that is not `Discard` is what obliges the declaration, and deriving `Drop` is a third way to meet it |
| `types.class.derive`, `types.class.derive.compiler` | `Drop` may be written in a derive list (`values.drop.derive`). It is a trait, not a class. The compiler supplies the implementation from the resolved types of the fields, as it derives a class, and checks it. No macro does |
| `gen.derive.shape.no-mut` | Unchanged. `Drop` is not derived by shape |
| `types.class.discard.param` | Its test of a field's type is `Discard` as `values.drop.discard` defines it. A tuple or an array of which a component is not `Discard` has the class that `values.drop.discard` gives it. The standard `Option` and `Result` derive `Drop` |
| `gen.impl.no-blanket` | The implementations of `Drop` that the compiler supplies (`values.drop.discard`) are a second exception. A written implementation takes its place |
| `values.open.owned`, `values.place.fresh.rest`, `core.check.end`, `core.check.drop-def`, `core.ctx.own.cell`, `types.class.literal`, `fn.erase` | "Implements `Drop`", "has an implementation of `Drop`" and "has no `Drop`" speak of a `drop` of the type's own (`values.drop.contract`). A value with a supplied one may be open at the end of a scope, and what is left in it is dropped |
| `core.check.case` | A `case` that takes the value apart needs a type without a `drop` of its own ([the issue](../issues/core-case-on-enum-with-drop.md)), but for `self` in that `drop`. An enum may then have one |
| `elab.table`, its row on drops | A `drop` of the type's own drops the fields itself, before it returns (`values.drop.fields`), and the caller does not. A derived or supplied one is the drops of the fields, checked as one call. A drop of a value whose type is a parameter marked `?Discard` and bounded by `Drop` is a call of the drop function passed for it, with its needs (`values.drop.param`). It is an error for a marked parameter without that bound |
| `perm.tuple.mut` | Replaced by `perm.tuple.parts`. A place of the tuple type may still be lent whole |
| `perm.tuple` | "Any other tuple of permissions is needed shared only" is removed |
| `fn.contract.ambient` | An ambient type has no `drop` of its own. A part of an entry and a side of a `Merged` are filled as an entry is |
| `types.static`, `types.param.type` | `Merged` is an unsized type (`perm.merged`). `Merged` is a third declaration whose own parameters may stand for one |
| `fn.contract.unit` | Holds for every entry without parts |
| `fn.contract.sugar` | One more place where an entry differs from a parameter: a `Merged` that is left out is found side by side |
| `elab.join`, `elab.loop.writes`, `core.check.assign`, `core.check.call.part` | A write to a place in a `Merged`, or a `&mut` loan of one, is a write to all of it (`core.check.merged`) |
| `ops.using.deed`, `ops.using.period.one`, `elab.hold` | What an `exit`, or the `end` of a period, consumes is taken from the block's place after the block's locals are dropped, as `values.drop.order` says |
| `gen.any.class`, `gen.any.no-impl` | A trait value type implements `Drop` too, by `values.drop.discard` |
| `gen.any.layout`, `gen.any.compile` | Only the size and alignment of a type depend on the types it holds inline alone. Its drop may depend on others: the `drop` of a `Box<S, Malloc>` calls that of `S`. A trait value therefore reaches, in the record of each hidden type, the drop of that type, beside its size and alignment |
| `gen.trait.perm` | Its example and text follow `gen.trait.perm.modes`: `type Needs` and `type NeedsMut`, and `fn total<I: Iterator<Item = u32>>(it: I) -> u32 needs(&I::Needs, &mut I::NeedsMut)` |
| `gen.std.iter` | `Iterator` is declared as in `gen.trait.perm.modes`. The `Needs` of an adapter is the tuple of its parts', its `NeedsMut` the `Merged` of theirs |
| `ops.for.iter` | The call of `next` in the expansion borrows the iterator's `Needs` and `NeedsMut` |
| `std.iter.callback`, `std.iter.needs`, `std.iter.consume` | `Mapper` and `Predicate` get `NeedsMut` beside `Needs`, each adapter has the `Merged` of its parts' `NeedsMut`, and the methods that consume an iterator borrow `&mut NeedsMut` too |
| `fn.closure.move.needs` | [RFC 0133](133-proposed-closure-needs.md) replaces it. With the two types of `gen.trait.perm.modes`, a closure's `&` entries belong to `Needs` and its `&mut` entries to `NeedsMut` (`fn.closure.needs.type`) |
| `mem.containers`, `mem.alloc.heap` | "None implements `Drop`" is replaced by `mem.containers.drop`. A container is still ended by a call that takes the allocator where its elements cannot be dropped |
| `mem.alloc.trait`, `mem.alloc.heap` | `Allocator` is declared as `mem.alloc.needs` says. `free` borrows the two types as `alloc` does. `Heap` is an entry of `alloc` itself and not the `Needs` of `Malloc` |
| `mem.alloc.arena` | `Arena<k, B>` has the `Needs` and `NeedsMut` of `B`, and `reset`, `finish` and `finish_in` borrow them. It still owns `B` |
| `types.param.discard`, `gen.assoc.discard` | An unmarked parameter or associated type cannot be instantiated with a type that is not `Discard` (`values.drop.discard`), linear or not. A marked one bounded by `Drop` may be let go where its needs are in scope (`values.drop.param`) |
| `values.drop`, `values.open.assign`, `ops.try.linear`, `ops.pat.linear`, `ops.matches` | "Not linear" as the condition for letting a value go reads "its type implements `Drop` or is `Discard`", and the drop is checked by `values.drop.call`. Drop order is as `values.drop.order` adds |
| `types.logical.held`, `types.remains` | `Held<T>` is linear if `T` is not `Discard`. For a type that has a `drop` of its own and is not `Discard`, `Remains<T>` is `T` itself, so that no function lets such a value go without its `drop` |
| `values.drop.fields-out` | Unchanged in what is dropped. Each field dropped at the end of a written `drop` is a checked call (`values.drop.fields`) |
| `core.check.drop-def` | Each field that is dropped at a return is a checked call, and the type parameters of a `drop` may have the bound that `values.drop.param` allows beside those that the type declares |
| `core.ctx.drop` | `drop` exists also for a type that implements `Drop` and is not `Discard`, a tuple, an array or a closure included, and for a parameter marked `?Discard` and bounded by `Drop`. In each it is the call with its needs passed |
| `gen.trait.contract` | Unchanged, and relied on: an implementation restates `needs(&Needs, &mut NeedsMut)` exactly |
| `fn.closure.move.class` | A closure with a capture that is not `Discard` is not `Discard`. It may still be dropped, by `values.drop.discard`, where each such capture may be |
| `static.class` | Unchanged: the type of a static is `Discard`. [RFC 0134](https://github.com/nikhilgarg28/proverb/pull/824), accepted, lets a static hold a container too |
| `mod.prelude` | `Drop` stays where it is listed. `Merged` is not in the prelude |
