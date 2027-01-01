# 245. Proposed: one `Needs` with a lifetime (RFC 0245)

**Every rule in this chapter is proposed by
[RFC 0245](../design/rfcs/0245-one-needs.md), which the owner has not
decided. None is implemented.** Until the owner accepts it, the chapters that the
table at the end names keep their text. The choices are on
[one-needs](../issues/one-needs.md). The chapter builds on references as types
([chapter 227](227-proposed-references.md)).

## Groups of borrows

r[perm.borrows]
`std::perm::Borrows<'a>` is a bound that the compiler decides and no program
implements. A type that meets it is a *group* of borrows for `'a`. These do:

- `()`;
- `&'a T` and `&'a mut T`, where `T` is `Fungible`;
- a tuple of groups for `'a`, and `Merged<A, B>` of two of them
  (`perm.borrows.merged`);
- an associated type that its trait declares with this bound, as `I::Needs<'a>`.

No other type does. No `T` in a group mentions the group's own lifetime `'a`, so
a group for `'a` differs from the same group for `'b` in nothing but how long
the borrows last. A group is not `Fungible` for being one, so nothing says that
two values of it have one snapshot: two exclusive references have two origins
([refs.final.rules](227-proposed-references.md)).

In logical code a name of a group stands for the tuple of what its parts lead
to, for a `Merged` the pair of its sides. Its snapshot has no origin in it and
is of one type for every `'a`.

r[perm.borrows.entry]
An entry of a `needs` block whose type is a group has no mode of its own:
`needs(I::Needs<'_>)`, or `needs(n: I::Needs<'_>)` with a name. `&N` and `&mut N`
of a group `N` are errors. The entry stands for the parts of the group
([perm.tuple.parts](49-proposed-drop-contracts.md)), each borrowed in the mode
of its reference.

- *At a call*, each part is found as an entry `&T` or `&mut T` written at that
  place would be. So the parts may be borrowed from different places. One
  permission borrowed with `&` may serve several parts. One that serves a `&mut`
  part serves nothing else in the call, but for the sides of a `Merged`. A group
  that isn't known, such as `I::Needs<'_>` of a type parameter, is found by
  exactly that type, its lifetime aside, among the groups that the body was lent.
- *Written out*, its argument in a `#` list is a tuple of borrows, one for each
  part, as `# ((&heap, &mut suspend))`, or the name of a group of that type.
- *In the body*, each part is a permission of its own in its mode. With a name
  `n` for the entry, the parts are also `n.0`, `n.1` and so on.
- *How long.* The parts are borrowed until the call returns. If the result names
  the group's lifetime, all of them stay borrowed as long as the result is used.
  The lifetime of an entry adds no `Alive` to what
  [refs.alive](227-proposed-references.md) has the function borrow.
- *What may leave.* Where the signature names the lifetime `'a` of the group, the
  body may give a reference for `'a` to what a part leads to, if the part is
  known and isn't in a side of a `Merged`. Every other reference to what a part
  leads to ends before the function returns.

r[perm.borrows.again]
A place whose type is a tuple of references, at any depth, or a group, may be
given as an argument or an entry of a call. Each part is then borrowed again, as
[refs.shorter](227-proposed-references.md) does for a single reference: `&*` for
a shared part, and `&mut *` for an exclusive one. So the place can be used again
after the call. If typing asks there for the lifetime that the place's own type has,
as where the result is returned for it, [refs.part](227-proposed-references.md)
holds of each part, and an exclusive one is used up.

This holds for arguments and entries alike, and for nothing else. A `let`, a
field, an element, an assignment and a `return` move a tuple that has an
exclusive part. So does an argument whose type has a component that is neither a
reference nor such a tuple.

A parameter may have a group as its type, and is then used as an entry is. Where
the group isn't known, a place of it is only given to a call. It is an error to
bind, store, return or take it apart, or to give its type for a type parameter
(P0263).

r[perm.borrows.merged]
`Merged<A, B>` of two groups asks for what `A` asks for and for what `B` does,
though not for both at once. [perm.merged](49-proposed-drop-contracts.md) holds
with these changes:

- It is written without a mode, and its sides are groups.
- What that rule says of a permission that serves several sides, and of taking all
  from one side, is about the `&mut` parts. A `&` part may be used at any time,
  beside a `&mut` part of either side.
- One permission doesn't serve a `&` part of one side and a `&mut` part of another.
- Every borrow made from a side ends before the function returns, and a borrow
  made from a `&mut` part ends before the other side's `&mut` parts are used.

## Traits

r[gen.trait.perm.one]
A trait whose method borrows permissions that each implementation chooses
declares one associated type for them, with a lifetime and the bound `Borrows`, and
the method has it as an entry, beside what it asks of every implementation:

```
trait Iterator {
    type Item;
    type Needs<'a>: Borrows<'a>;
    fn next(&mut self) -> Option<Self::Item> needs(Self::Needs<'_>);
}

impl Iterator for Lines {
    type Item = Line;
    type Needs<'a> = (&'a Heap, &'a mut Suspend);
    fn next(&mut self) -> Option<Line> needs(Self::Needs<'_>) { .. }
}
```

An implementation defines the type, as `()` if it needs nothing, and its method
restates the entry. Generic code lists `I::Needs<'_>` for an `I: Iterator`. For an
unmarked type parameter `T`, the group that `Drop` declares has no parts. A type
that uses two others one after the other has
`type Needs<'a> = Merged<I::Needs<'a>, F::Needs<'a>>`.

In a bound, `F: Mapper<A, Needs<'_> = ()>` fixes the type for every lifetime.

r[fn.closure.needs.one]
Where the method that a closure implements has a group `N` of its trait as an entry, all the
closure's `&` and `&mut` entries belong to `N`. If the bound that the closure
is checked against states `N`, each is found in it by the rules of a call.
Otherwise `N` is `()` without entries, the reference for a single one, and else
the tuple of the references in the order of the entries. An entry taken by value
doesn't belong to a group and is an error there.

r[values.drop.needs]
`Drop` has two associated types:

```
trait Drop {
    type Needs<'a>: Borrows<'a>;
    type Gives: ?Discard + Fungible;
    fn drop(&mut self) needs(Self::Needs<'_>) gives(Self::Gives);
}
```

A type with a `Drop` is `Discard` if its `Needs` has no parts and its `Gives` is
`()`. Otherwise [values.drop.discard](49-proposed-drop-contracts.md) stays as it
is. `#[derive(Drop)]` works out the same lists of `&` and `&mut` permissions as
[values.drop.derive](49-proposed-drop-contracts.md), and writes them as one
group: a `&'a T` for each of the first list, and after them the sides of the second with
`&'a mut` before each permission, in a `Merged` if there is more than one side. So
a permission that one field borrows with `&` and another with `&mut` is listed
once, with `&mut`.

## Translation to the core

*(informative)*

The core doesn't change. Elaboration gives each associated type with the bound
`Borrows` two associated types in the core: the tuple of what its `&` parts lead
to, and that of its `&mut` parts. They mention no lifetime. An entry or a parameter of
the type is two parameters there, one in the mode `&` and one in the mode
`&mut`. A `Merged` gives the tuple of its sides' first types, and a `Merged` of their
second ones. This is what std writes by hand under RFC 0049, so the core of a
program that moves to this chapter differs from today's only in how entries are grouped. To
borrow a group again is to lend a borrowed parameter on, which the core does at each call today.

## Applying the patch

| Existing rule | Change on acceptance |
|---|---|
| `gen.trait.perm.modes` (chapter 49) | Replaced by `gen.trait.perm.one`. Its last two paragraphs stay, about two parts that borrow one permission in two modes, and about a closure passed for a closure type. |
| `perm.merged` (chapter 49) | Revised by `perm.borrows.merged`. `&Merged<A, B>` goes, since a `Merged` of `&` parts asks for what their tuple does. |
| `perm.tuple.parts` (chapter 49) | It is also how a group's parts are counted. |
| `values.drop.contract`, `values.drop.discard`, `values.drop.derive`, `values.drop.param` (chapter 49) | `Needs` and `NeedsMut` become the one `Needs` (`values.drop.needs`). A bound on a parameter still constrains `Gives` alone. |
| `mem.alloc.needs` (chapter 49) | `Allocator` has one `Needs<'a>`. `alloc` and `free` have it as an entry. An arena has that of the allocator it owns. Generic code lists two entries for an allocator `A`, `&mut A` and `A::Needs<'_>`, and not three. |
| `mem.containers.drop` (chapter 49) | `type Needs<'a> = Merged<(&'a mut A, A::Needs<'a>), T::Needs<'a>>;` for `Vec` and `Box`. |
| `gen.std.iter` (chapter 7), `ops.for.iter` (chapter 6), `std.iter.callback`, `std.iter.needs`, `std.iter.consume` (chapter 93) | One `Needs<'a>`, and for an adapter the `Merged` of its parts'. |
| `fn.closure.needs.type` (chapter 133) | Replaced by `fn.closure.needs.one` for the borrowed entries. A method that takes `needs(N)` by value stays as it is. |
| `fn.contract.fungible` (chapter 18) | For an entry whose type is a group, each permission that a part leads to is `Fungible`. |
| `refs.value` (chapter 227) | "A permission that a `needs` block names with `&` or `&mut` is no reference" holds for the parts of a group as well. |
| `refs.shorter` (chapter 227) | An argument that is a tuple of references is borrowed again part by part (`perm.borrows.again`). |
| `gen.assoc` (chapter 7) | No change: an associated type may already take logical parameters, and a lifetime is one. |
| `ops.using.needs`, `gen.scope.tuple` (chapter 150), `fiber.run` (chapter 150), `std.io` traits and drivers (chapter 151) | `Needs` and `NeedsMut` become one `Needs<'a>`. `Holds` stays by itself, since the block keeps it from the body. |
| `gen.trait.perm` (chapter 7), `ops.deref.trait` (chapter 148) | No change. A trait that only ever borrows with `&`, as `Deref` and `Index`, goes on declaring `type Needs: Fungible` and `needs(&Self::Needs)`, because the same permission may serve several steps of one expression. |
