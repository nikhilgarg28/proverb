# 49. Proposed: borrowed permissions in two modes, and `drop` with a contract (RFC 0049)

**Every rule in this chapter is proposed by
[RFC 0049](../design/rfcs/0049-drop-contracts.md). None is accepted and
none is implemented.** If the RFC is accepted, `perm.tuple.parts` moves
to chapter 8, `gen.trait.perm.modes` to chapter 7 and the `values.drop.`
rules to chapter 3, and the existing rules listed at the end of this
chapter are revised as it says.

## Borrowed permissions in two modes

r[perm.tuple.parts]
A tuple of permission types stands for its parts. As types, `(A)` is `A`,
a tuple inside a tuple is its components in place, and a `()` component
is no component; so `((), ())` is `()`. This is applied after associated
types of known implementations are reduced
([perm.lookup.normalize](08-permissions.md)).

A `needs` entry `&mut (A, B)` is discharged part by part: each part is
found by its type as a `&mut` entry written at that place would be
([fn.contract.find](18-proposed-fungible-contracts.md)). An entry with no
parts is discharged as [fn.contract.unit](18-proposed-fungible-contracts.md)
says. Over all the entries of one call, shared tuples included, a
permission that discharges a `&mut` part discharges nothing else: not a
second `&mut` part, and not a shared one. The entry stays one entry of
the block and one position of a positional `#` list, where its argument
is a parenthesized group of places, one for each part in order, or one
place of the tuple type. A place of the tuple type is lent whole only by
such an explicit argument; lookup finds parts. In the body of the
function the parts are separate permissions. Where a part's type is not
known, because it is an associated type of a type parameter, it is
discharged only by a permission of that same type that the enclosing
function holds.

r[gen.trait.perm.modes]
A trait whose method borrows permissions that each implementation chooses
declares two associated permission types, `Needs` and `NeedsMut`, and the
method has `needs(&Needs, &mut NeedsMut)`. An implementation defines
both, writing `()` for one it does not use. Its method restates the
entries as [gen.trait.contract](07-generics.md) requires, by those names
or with its own definitions in their place, and leaves none out. In its
body the parts of each are separate permissions
([perm.tuple](08-permissions.md), `perm.tuple.parts`). The standard
traits that state borrowed permissions are declared so: `Iterator`,
`Allocator`, `Drop`, and the one-method traits the library declares for
closures to implement ([fn.closure.move.trait](04-functions.md)).

```
trait Iterator {
    type Item;
    type Needs: ?Discard + Fungible;
    type NeedsMut: ?Discard + Fungible;
    fn next(&mut self) -> Option<Item> needs(&Needs, &mut NeedsMut);
}
```

A type that holds two parts combines theirs as tuples:
`type Needs = (I::Needs, F::Needs); type NeedsMut = (I::NeedsMut, F::NeedsMut);`.
By `perm.tuple.parts` such a type cannot be used where both parts borrow
one permission mutably, or one shared and the other mutably: the call
asks for two permissions where the caller has one.

## `drop` with a contract

r[values.drop.contract]
`Drop` has three associated permission types: what its method borrows
shared, what it borrows mutably, and what it gives.

```
trait Drop {
    type Needs: ?Discard + Fungible;
    type NeedsMut: ?Discard + Fungible;
    type Gives: ?Discard + Fungible;
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives);
}
```

An implementation defines all three, writing `()` for one it does not
use, and restates the contract as `gen.trait.perm.modes` says. `drop` is
not
called by name. `std::mem::drop` takes a value and lets it go:
`fn drop<T: ?Discard + Drop>(x: T) needs(&T::Needs, &mut T::NeedsMut) gives(T::Gives) {}`.

r[values.drop.call]
Wherever a value whose type implements `Drop` is dropped
([values.drop](03-values-and-places.md)), the call of its `drop` is
checked as a call written at that point: its `needs` entries are
discharged from what is in scope there, and what it gives enters scope
there, unnamed. A function in which a value is dropped where a need of its
`drop` is not met is rejected, and the error names the value, the point
and the need. What `drop` gives is then subject to the ordinary rules: a
permission that is `Discard` may go unused, and a linear one must be
consumed. `Gives` is declared `?Discard`, so where it is not known, as
`T::Gives` under a bound `T: Drop`, it must be consumed
([gen.assoc.discard](07-generics.md)); a bound `T: Drop<Gives = ()>`
leaves nothing to consume.

r[values.drop.order]
Drops happen in the order [values.drop](03-values-and-places.md) gives:
locals newest first. Permissions and proofs are not part of that order.
At the end of a scope its runtime values are dropped first, each call
finding its needs among everything in scope there, the scope's own
permission locals included; what remains of the scope's permissions and
proofs is let go afterwards, under the ordinary rules. So a permission
bound after the value whose `drop` borrows it is still found. What a
`drop` gives is in scope from the drop on, as what a call written there
gives would be: at the end of a block it belongs to the enclosing scope,
and where control joins or a loop repeats, the ordinary rules for what
each path holds apply to it.

r[values.drop.before-gives]
Where a function returns, at the end of its body or at a `return`, its
parameters and locals are dropped, as `values.drop.order` says, before
the entries of its `gives` block are found, and its remaining
permissions are let go after. So what a `drop` gives there may be what
the function gives.
This holds of a written `drop` too: the fields it leaves are dropped
before its own `gives` is found.

r[values.drop.discard]
A type is `Discard` exactly when a value of it may be dropped where
nothing is in scope:

- a struct or enum that implements `Drop` is `Discard` when its `Needs`,
  `NeedsMut` and `Gives` are each `()` (`perm.tuple.parts`);
- a struct or enum that implements no `Drop` is `Discard` when it is not
  declared `!Discard` and the type of every field is `Discard`, a field
  whose type is a parameter counting as that parameter does at the
  instantiation ([types.class.discard.param](02-types.md));
- a tuple, an array or a closure is `Discard` when every component or
  capture is, and is otherwise linear;
- a union declares `!Discard` unless every field is `Discard`.

A type that implements `Drop` and is not `Discard` is not linear either:
a value of it is dropped only where `values.drop.call` accepts the call.
Wherever a rule of this specification excludes a linear type or requires
a value not to be linear in order to let it go, it excludes every type
that is not `Discard`, unless this chapter says otherwise: an unmarked
type parameter or associated type is not instantiated with such a type,
and a static does not have one.
A `Discard` type satisfies the bound `Drop`, with all three types `()`:
through its implementation if it has one, and otherwise through one the
compiler supplies, as it supplies the classes
([types.class.derive.compiler](02-types.md)).

r[values.drop.fields]
A struct or enum with a field whose type is not `Discard` must do exactly
one of three things: declare itself `!Discard`; implement `Drop`; or
derive `Drop` ([values.drop.derive](#drop-with-a-contract)). Doing none is
an error at the declaration. A field whose type is a parameter marked
`?Discard` does not count ([types.class.discard.param](02-types.md)). The
fields that [values.drop](03-values-and-places.md) drops after a written
`drop` are those still initialized at the end of its body; they are
dropped there, once, in declaration order, each by `values.drop.call`
from what the body has in scope. So the implementation's needs cover
what its fields' drops need, and a linear field is consumed in the body
as today.

r[values.drop.derive]
`#[derive(Drop)]` on a struct or enum writes the implementation whose
`drop` has an empty body. Its `Needs` is the tuple of its fields' `Needs`
and its `NeedsMut` the tuple of its fields' `NeedsMut`, each taken over
the distinct types of its fields in order of first appearance, a
variant's fields following the previous variant's. Its `Gives` is `()`.
Each type parameter marked `?Discard` that occurs in the type of a field
gains the bound `Drop<Gives = ()>` in that implementation. The
implementation is checked as written code is: it is rejected where a
field is linear, or where what a field's `drop` gives is linear. It is
also rejected where a field's `Needs` or `NeedsMut` would mention the
type's own, as in a recursive type; such a type writes its
implementation. What a field's `drop` gives that is `Discard` goes
unused. Two fields of different types whose drops borrow one permission
mutably, or one shared and one mutably, make an implementation that
`perm.tuple.parts` leaves no caller able to satisfy; such a type writes
its implementation too, naming the permission once.

r[values.drop.param]
A type parameter or associated type marked `?Discard` and bounded by
`Drop` may be instantiated with any type that implements `Drop` or is
`Discard`. Code it scopes over may let a value of it go where its needs
are in scope, by `values.drop.call`, and otherwise treats the value as
linear ([types.param.discard](02-types.md)). An implementation of `Drop`
for a generic type may bound by `Drop` a parameter that the type marks
`?Discard`, and may constrain that parameter's `Needs`, `NeedsMut` or
`Gives` to `()` and to nothing else. It adds no other bound to what the
type declares. Every `Discard` type meets such a bound, so an instance
the implementation does not apply to has a parameter that is not
`Discard`: its values are linear, and no instance is `Discard` by its
fields while the implementation passes it by.

## Existing rules this chapter would revise

These revisions are not in force. The rules named keep their accepted text
until the owner decides the RFC.

| Rule | Revision |
|---|---|
| `values.drop.trait` | Replaced by `values.drop.contract` |
| `values.drop.discharges` | "A type that implements `Drop` is `Discard`" is replaced by `values.drop.discard`. The rest stands: its `drop` consumes every linear field, and a type declared `!Discard` cannot implement `Drop` |
| `types.class.discard`, `types.class.default` | `Discard` is defined by `values.drop.discard`. There are three cases, not two: `Discard`, droppable where its needs are met, and linear |
| `types.class.discard.fields` | Replaced by `values.drop.fields`: a field that is not `Discard` is what obliges the declaration, and deriving `Drop` is a third way to meet it |
| `types.class.derive.compiler` | `Drop` may be written in a derive list (`values.drop.derive`). It is a trait, not a class, and its implementation is written out by the compiler and checked |
| `types.class.discard.param` | Its test of a field's type is `Discard` as `values.drop.discard` defines it. A tuple or an array is linear when a component is not `Discard`. The standard `Option` and `Result` derive `Drop` |
| `gen.impl.no-blanket` | The implementation of `Drop` that the compiler supplies for a `Discard` type (`values.drop.discard`) is a second exception. A written implementation takes its place |
| The drop row of `elab.table` | A drop of a value whose type is a parameter marked `?Discard` and bounded by `Drop` is a call of the drop function passed for it, with its needs (`values.drop.param`). It is an error for a marked parameter without that bound |
| `perm.tuple.mut` | Replaced by `perm.tuple.parts`. A place of the tuple type may still be lent whole |
| `perm.tuple` | "A tuple of permissions is needed shared only" is removed |
| `gen.trait.perm` | Its example and text follow `gen.trait.perm.modes`: `type Needs` and `type NeedsMut`, and `fn total<I: Iterator<Item = u32>>(it: I) -> u32 needs(&I::Needs, &mut I::NeedsMut)` |
| `gen.std.iter` | `Iterator` is declared as in `gen.trait.perm.modes` |
| `ops.for.iter` | The call of `next` in the expansion borrows the iterator's `Needs` and `NeedsMut` |
| `fn.closure.move.needs` | The trait's method has `needs(&N, &mut M)`. A `move` closure's `M` is the tuple of the permissions its body borrows mutably and its `N` the tuple of the others it borrows; a permission the body uses both ways is in `M` only. "Shared only" is removed. A function that keeps a closure beyond the scope of any permission requires both to be `()` |
| `mem.alloc.heap` | `Allocator` declares `NeedsMut` beside `Needs`, and `alloc` has `needs(&Needs, &mut NeedsMut)`. `System` defines `Needs = Heap` and `NeedsMut = ()` |
| `types.param.discard`, `gen.assoc.discard` | An unmarked parameter or associated type cannot be instantiated with a type that is not `Discard` (`values.drop.discard`), linear or not. A marked one bounded by `Drop` may be let go where its needs are in scope (`values.drop.param`) |
| `values.drop`, `values.open.assign`, `ops.try.linear`, `types.logical.held` | "Not linear" as the condition for dropping a value reads "its type implements `Drop` or is `Discard`", and the drop is checked by `values.drop.call`. Drop order is as `values.drop.order` adds |
| `values.drop.fields-out`, `core.check.drop-def` | Unchanged in what is dropped. Each field dropped at the end of a written `drop` is a checked call (`values.drop.fields`) |
| `core.ctx.drop` | `drop` exists also for a type that implements `Drop` and is not `Discard`, and for a parameter marked `?Discard` and bounded by `Drop`; in both it is the call with its needs passed |
| `gen.trait.contract` | Unchanged, and relied on: an implementation restates `needs(&Needs, &mut NeedsMut)` exactly |
| `fn.closure.move.class` | Unchanged: a closure with a capture that is not `Discard` is `!Discard` |
| `static.class` | Unchanged, read with `values.drop.discard`: a type whose `drop` has needs is not `Discard` and cannot be the type of a static |
| `mod.prelude` | `Drop` stays where it is listed; its three associated types come with it |
| `mem.containers` and the allocator signatures of chapter 9 | Every call that may allocate borrows `&mut A::NeedsMut` beside `&A::Needs` |
