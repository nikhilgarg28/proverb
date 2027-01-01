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

No other type does. The bound leaves its own `Self` marked `?Discard` and `?Send`. No `T` in a group mentions the group's own lifetime `'a`, so
a group for `'a` differs from the same group for `'b` in nothing but how long
the borrows last. A group is not `Fungible` for being one, so nothing says that
two values of it have one snapshot: two exclusive references have two origins
([refs.final.rules](227-proposed-references.md)).

A group is `Copy` if none of its parts is a `&mut`, an unknown group or a `Merged`, but
for an unknown group that a bound says is `Copy`. For an associated type this is decided where an
implementation defines it, with the implementation's own parameters unknown. So the `Needs` of an adapter, which is a `Merged`, is not `Copy`, whatever it is an adapter of.
A bound may ask for it, as `where F::Needs<'_>: Copy`. A permission found for such a group may serve other `&`
parts and entries of the call as well. Whether a group has `Send` follows from what
its parts lead to, so a trait marks the type `?Send` where a permission
without `Send` may be in it.

A group is an *unknown* one if it is an associated type of a type that isn't
known. For a parameter or an entry, the declaration of the function decides this, and for a trait's method the trait's. Callers read the
contract so too, also where they know the type. In an implementation such a parameter is used as an entry whose parts are known.
Nothing says that two unknown groups have the same snapshot, since a group gives no `Fungible` law. A tuple of references that is written out, or that an associated type of a
known type stands for, is an ordinary value by [refs.value](227-proposed-references.md)
wherever it isn't an entry or such a parameter.

r[perm.borrows.entry]
An entry of a `needs` block whose type is a group has no mode of its own:
`needs(I::Needs<'_>)`, or `needs(n: I::Needs<'_>)` with a name. `&N` and `&mut N`
are errors for a group `N` that has parts. The entry stands for the parts of the group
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
- *How long.* An entry that is a single reference, `&'a T` or `&'a mut T`, is as
  [refs.lifetime](227-proposed-references.md) has it. For every other group the parts are borrowed until the call returns, and every reference
  to what one leads to ends before. In a signature its lifetime
  is `'_`, and no result names it. A function that returns a borrow of a
  permission has an entry `&'a T` or `&'a mut T` of its own for it
  ([refs.lifetime](227-proposed-references.md)). The lifetime of a group
  adds neither an `Alive` nor an `Outlasts` to what
  [refs.alive](227-proposed-references.md) has the function borrow.
- *In logical code* the entry's name stands for the tuple of what its parts lead
  to, for a `Merged` the pair of its sides, and `final!(n)` for that at the
  return. An entry has no origin, as a borrowed permission has none today, so
  `alias!` of one is an error.

r[perm.borrows.again]
Let `t` be a place whose type is a tuple of references, or of such tuples. Given as
an argument of a call, `t` stands for a new tuple, which has `&*p` for each shared
reference `p` in `t` and `&mut *p` for each exclusive one. Each of these is a borrow
as [refs.shorter](227-proposed-references.md) says for a single reference, and is
allowed only where that borrow written by hand is: not `&mut *p` if `t` is reached through a shared
reference. So `t` can be used again once the
new borrows have ended, and not while a result of the call still uses them. Where typing asks for
the lifetime of a reference in `t` itself, [refs.part](227-proposed-references.md)
holds of it, and an exclusive one is used up. In the contract of the call the parameter
is the new tuple. Its exclusive references have new origins, so it is no alias of `t`.

An unknown group, and a `Merged`, is lent again as a whole: as one exclusive borrow
of all its parts, or as a shared one if it is known to be `Copy`. A `Merged` is one
place for this, by `core.check.merged`. Its sides aren't borrowed one by one, and no
part of it has an origin. The new loan ends when the call returns. An entry or a
parameter whose type is a tuple with such a group in it, as `(&mut A, A::Needs<'_>)`,
is lent again part by part, and that group is one part.

This holds for arguments and entries alike, and for nothing else. A `let`, a
field, an element, an assignment and a `return` move a tuple that has an
exclusive part. So does an argument whose type has a component that is neither a
reference nor such a tuple.

A parameter may have an unknown group or a `Merged` as its type. It is then used as
such an entry is, with the lifetime `'_`, and `perm.borrows.entry` says what it is in logical code. A
place of an unknown group is only given to a call. It is an error to bind,
store, return or take it apart, or to give its type for a type parameter (P0263).

r[perm.borrows.merged]
`Merged<A, B>` of two groups asks for what `A` asks for and for what `B` does,
though not for both at once. [perm.merged](49-proposed-drop-contracts.md) holds
with these changes:

- It is written without a mode, and its sides are groups.
- What that rule says of a permission that serves several sides, and of taking all
  from one side, is about the `&mut` parts. A `&` part may be used at any time,
  beside a `&mut` part of either side.
- One permission doesn't serve a `&` part of one side and a `&mut` part of another.
- A borrow made from a `&mut` part ends before the other side's `&mut` parts are
  used.
- Written out, its argument is `Merged(a, b)`, as `Merged(&mut j, &mut j)`. The two may name one place. They are the
  two loans of `core.check.merged` and no references, so they have no origins.

## Traits

r[gen.trait.perm.one]
A trait whose method borrows permissions that each implementation chooses
declares one associated type for them, with a lifetime and the bound `Borrows`, and
the method has it as an entry, beside what it asks of every implementation:

```
trait Iterator {
    type Item;
    type Needs<'a>: ?Send + Borrows<'a>;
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

In a bound, `F: Mapper<A, Needs<'_> = ()>` fixes the type for every lifetime, and
`where F::Needs<'_>: Copy` says that nothing is borrowed with `&mut`. A method whose
result borrows from a permission doesn't name `Self::Needs` for that
(`perm.borrows.entry`).

r[fn.closure.needs.one]
Where the method that a closure implements has a group `N` of its trait as an entry, all the
closure's `&` and `&mut` entries belong to `N`. If the bound that the closure
is checked against states `N`, each is found in it by the rules of a call.
Otherwise `N` is `()` without entries, the reference for a single one, and else
the tuple of the references in the order of the entries. An entry taken by value
doesn't belong to a group. It belongs to a type that the method takes by value, as
[fn.closure.needs.type](133-proposed-closure-needs.md) says, and is an error if there
is none. For a method with `needs(&N)` or `needs(&mut N)` of a type that is no group, that rule stays.

r[values.drop.needs]
`Drop` has two associated types:

```
trait Drop {
    type Needs<'a>: ?Send + Borrows<'a>;
    type Gives: ?Discard + ?Send + Fungible;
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
once, with `&mut`. An unknown group, as the `T::Needs<'a>` of a field of type `T`, is one
side of its own, whole and listed once. Where a field's `Needs` has it in a tuple with other parts, as
`(&'a mut A, A::Needs<'a>)` of a `Vec`, it stays in that side.

## Translation to the core

*(informative)*

The core doesn't change. Elaboration gives each associated type with the bound
`Borrows` two associated types in the core: the tuple of what its `&` parts lead
to, and that of its `&mut` parts. They mention no lifetime. An entry or a parameter of
the type is two parameters there, one in the mode `&` and one in the mode
`&mut`. A `Merged` gives the tuple of its sides' first types, and a `Merged` of their
second ones. The second type of a group that is `Copy` is `()`, and the bound says that equality, as
`NeedsMut = ()` does today. This is why an adapter isn't `Copy`: its second type is a `Merged`, and `Merged<(), ()>` isn't `()`. This is what std writes by hand under RFC 0049, so the core of a
program that moves to this chapter differs from today's only in how entries are grouped. To
lend an unknown group again is to lend a borrowed parameter on, which the core does at each call today.
A tuple of references that is given again is the tuple of borrows that a program can write by hand. No
loan of a group outlasts a call, which is why a result can't name its lifetime: a result that is a
reference is a value in the core, and the two parameters have no lifetime to make it from.

## Applying the patch

| Existing rule | Change on acceptance |
|---|---|
| `gen.trait.perm.modes` (chapter 49) | Replaced by `gen.trait.perm.one`. Its last two paragraphs stay, about two parts that borrow one permission in two modes, and about a closure passed for a closure type. |
| `syntax.generics` (chapter 30), `refs.lifetime` (chapter 227) | A binding in a bound may be `Name<'_> = type`, and `'_` may stand in a `where` clause. Both mean every lifetime. |
| `perm.merged` (chapter 49) | Revised by `perm.borrows.merged`. `&Merged<A, B>` goes, since a `Merged` of `&` parts asks for what their tuple does. |
| `perm.tuple.parts` (chapter 49) | It is also how a group's parts are counted. |
| `values.drop.contract`, `values.drop.discard`, `values.drop.derive`, `values.drop.param` (chapter 49) | `Needs` and `NeedsMut` become the one `Needs` (`values.drop.needs`). A bound on a parameter still constrains `Gives` alone. |
| `mem.alloc.needs` (chapter 49) | `Allocator` has one `Needs<'a>`. `alloc` and `free` have it as an entry. An arena has that of the allocator it owns. Generic code lists two entries for an allocator `A`, `&mut A` and `A::Needs<'_>`, and not three. |
| `mem.containers.drop` (chapter 49) | `type Needs<'a> = Merged<(&'a mut A, A::Needs<'a>), T::Needs<'a>>;` for `Vec` and `Box`. |
| `gen.std.iter` (chapter 7), `ops.for.iter` (chapter 6), `std.iter.callback`, `std.iter.needs`, `std.iter.consume` (chapter 93) | One `Needs<'a>`, and for an adapter the `Merged` of its parts'. |
| `fn.closure.needs.type` (chapter 133) | Stays for a method with `needs(N)`, `needs(&N)` or `needs(&mut N)`. `fn.closure.needs.one` is for a method with a group. |
| `fn.contract.fungible` (chapter 18) | For an entry whose type is a group, each permission that a part leads to is `Fungible`. |
| `refs.value` (chapter 227) | "A permission that a `needs` block names with `&` or `&mut` is no reference" holds for the parts of a group as well. |
| `refs.shorter` (chapter 227) | An argument that is a tuple of references is borrowed again part by part (`perm.borrows.again`). |
| `refs.alive`, `refs.final` (chapter 227), `fn.contract.final` (chapter 4) | The lifetime of a group adds no hidden permission. `final!` of a group's entry, and of a part of it, is what that leads to at the return. |
| `fn.contract.modes` (chapter 4), `fn.contract.find` (chapter 18), `perm.lookup.normalize` (chapter 8) | An entry that is a group has the modes of its parts and is found part by part, and an unknown one by its type. |
| `fn.contract.sugar` (chapter 135) | A parameter with an unknown group or a `Merged` as its type works as an entry with it. One with a known group is a tuple of references, whose parts are written `t.0` and not `&t.0`. |
| `types.static` (chapter 52) | An unknown group counts as an unsized type, as an unknown `NeedsMut` does now. |
| `gen.assoc` (chapter 7) | No change: an associated type may already take logical parameters, and a lifetime is one. |
| `ops.using.needs`, `gen.scope.tuple` (chapter 150), `fiber.run` (chapter 150), `std.io` traits and drivers (chapter 151) | `Needs` and `NeedsMut` become one `Needs<'a>`. `Holds` stays by itself, since the block keeps it from the body. |
| `gen.trait.perm` (chapter 7), `ops.deref.trait` (chapter 148) | No change. A trait that only ever borrows with `&`, as `Deref` and `Index`, goes on declaring `type Needs: Fungible` and `needs(&Self::Needs)`, because the same permission may serve several steps of one expression. |
