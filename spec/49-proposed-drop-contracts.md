# 49. Proposed: `drop` with a contract (RFC 0049)

**Every rule in this chapter is proposed by
[RFC 0049](../design/rfcs/0049-drop-contracts.md). None is accepted and
none is implemented.** If the RFC is accepted, these rules move to
chapter 3, and the existing rules listed at the end of this chapter are
revised as it says.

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
use. Its `drop` restates the contract as any implementation's method does
([gen.trait.perm](07-generics.md)), and may leave out an entry whose type
is `()`. `Needs` may be a tuple of permissions
([perm.tuple](08-permissions.md)). `NeedsMut` is borrowed as one place
([perm.tuple.mut](18-proposed-fungible-contracts.md)). `drop` is not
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

r[values.drop.before-gives]
Where a function returns, at the end of its body or at a `return`, its
parameters and locals are dropped before the entries of its `gives` block
are found. So what a `drop` gives there may be what the function gives.
This holds of a written `drop` too: the fields it leaves are dropped
before its own `gives` is found.

r[values.drop.discard]
A type is `Discard` exactly when a value of it may be dropped where
nothing is in scope:

- a struct or enum that implements `Drop` is `Discard` when its `Needs`,
  `NeedsMut` and `Gives` each reduce to `()` or to a tuple of such types;
- a struct or enum that implements no `Drop` is `Discard` when it is not
  declared `!Discard` and the type of every field is `Discard`, a field
  whose type is a parameter counting as that parameter does at the
  instantiation ([types.class.discard.param](02-types.md));
- a tuple, an array or a closure is `Discard` when every component or
  capture is, and is otherwise linear;
- a union declares `!Discard` unless every field is `Discard`.

A type that implements `Drop` and is not `Discard` is not linear either:
a value of it is dropped only where `values.drop.call` accepts the call.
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
`drop` has an empty body. Its `Needs` is the tuple of its fields' `Needs`,
in declaration order, a variant's fields following the previous variant's.
Its `NeedsMut` and `Gives` are `()`. Each type parameter marked `?Discard`
that is the type of a field gains the bound
`Drop<NeedsMut = (), Gives = ()>` in that implementation. The
implementation is checked as written code is: it is rejected where a
field is linear, where a field's `drop` borrows mutably, or where what a
field's `drop` gives is linear. What a field's `drop` gives that is
`Discard` goes unused.

r[values.drop.param]
A type parameter or associated type marked `?Discard` and bounded by
`Drop` may be instantiated with any type that implements `Drop` or is
`Discard`. Code it scopes over may let a value of it go where its needs
are in scope, by `values.drop.call`, and otherwise treats the value as
linear ([types.param.discard](02-types.md)). An implementation of `Drop`
for a generic type may bound by `Drop`, with or without equalities on its
associated types, a parameter that the type marks `?Discard`, and adds no
other bound to what the type declares. Where the bound does not hold, the
type does not implement `Drop`, and its values are linear unless it is
`Discard`.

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
| `types.param.discard`, `gen.assoc.discard` | A marked parameter or associated type bounded by `Drop` may be let go where its needs are in scope (`values.drop.param`) |
