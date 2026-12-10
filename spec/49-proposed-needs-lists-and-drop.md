# 49. Proposed: needs lists, and `drop` with a contract (RFC 0049)

**Every rule in this chapter is proposed by
[RFC 0049](../design/rfcs/0049-needs-lists-and-drop-contracts.md). None is
accepted and none is implemented.** If the RFC is accepted, the
`fn.needs.list` rules move to chapter 4, the `values.drop.` rules move to
chapter 3, and the existing rules listed at the end of this chapter are
revised as it says.

## Needs lists

r[fn.needs.list]
A *needs list* is a parenthesized, ordered list of entries, each one of
three things: a permission type with the mode `&` or `&mut`; a proof type
`@(P)`; or the name of another needs list. `()` is the empty list. Every
permission or proof type in it satisfies what a `needs` block requires of
an entry: it is logical and `Fungible`
([fn.contract.only](04-functions.md),
[fn.contract.fungible](18-proposed-fungible-contracts.md)). A needs list
holds no permission by value: what a function consumes is an entry of its
own `needs` block. A proposition in a list may mention only the generic
parameters and constants in scope where the list is defined.

r[fn.needs.list.member]
A trait may declare a needs list as a member: `needs N;`. It takes no
parameters. Every implementation of the trait defines it:
`needs N = (&A, &mut B);`. It is named as an associated type is (`N`
inside the trait, `Self::N`, `T::N`) and, like one, is never used to select
an implementation. A bound may constrain it equal to a list:
`F: Pred<T, Needs = ()>`. A needs list and a type may not have the same name in
one scope.

r[fn.needs.list.item]
`needs N = (..);` is also an item of a module, with a visibility as any
item has. It takes no parameters. A needs list may not name itself,
directly or through other lists.

r[fn.needs.list.entry]
An entry of a `needs` block may be the name of a needs list, written bare:
`needs(Self::N, &Abort)`. It has no mode, since each entry of the list has
its own. It is one entry of the block whatever the list holds, and it is
not allowed in a `gives` block.

r[fn.needs.list.find]
A needs list stands for a set of borrowed permissions and proofs. Every
list named in it is replaced by its entries, and entries of one
permission type are merged into one, borrowed `&mut` if any of them is
and `&` otherwise, at the position of the first. Where the list an entry
of a `needs` block names is known, the entry is discharged by discharging
each entry of that set in order: a permission is found by its type in its
mode, and a proof is discharged, as an entry written at that place in the
block would be ([fn.contract.find](18-proposed-fungible-contracts.md)),
with the same checks against the other entries of the block. A function
that needs two permissions of one type at once writes them as entries of
its own `needs` block. In the body of a function whose `needs` block
names a known list, the entries of the set are in scope as separate
permissions and proofs, and an abstract list among them is held as
`fn.needs.list.abstract` says.

r[fn.needs.list.abstract]
Where the list is not known, because it is a member of a type parameter's
bound, the entry is discharged only by the same list held by the
enclosing function: named in its `needs` block, or an entry of a known
list named there, after associated lists of known implementations are
reduced. The enclosing function may pass it on any number of times, to
one call after another or to several entries of one call, and cannot use
or name its entries. Two abstract lists a function holds may stand for
the same permissions; nothing a function may do with an abstract list
depends on their being distinct.

r[fn.needs.list.slot]
A needs list occupies one position of a positional `#` list. The argument
there is either a parenthesized group with one argument for each entry of
its set (`fn.needs.list.find`), in order, an abstract list among them
being passed by its name; or the name of the list, which passes the one
the enclosing function holds. A list entry of a `needs` block may be
given a name, and a named `#` list may then supply it. The positions of a
call are those of the declaration it selects: at a call of a trait's
member, the trait's.

r[fn.needs.list.same]
Two needs lists are the same when their sets (`fn.needs.list.find`) hold
the same types with the same modes and the same proofs. An
implementation's method restates a list of the trait either by its name
or by entries that make the same set as its definition, and may leave an
empty list out.

## `drop` with a contract

r[values.drop.contract]
`Drop` has a needs list and a result type for what its method gives:

```
trait Drop {
    needs Needs;
    type Gives: ?Discard + Fungible;
    fn drop(&mut self) needs(Needs) gives(Gives);
}
```

An implementation that needs nothing writes `needs Needs = ();`, and one
that gives nothing writes `type Gives = ();` and may leave `gives` out of
its `drop`. `drop` is not called by name. `std::mem::drop` takes a value
and lets it go:
`fn drop<T: ?Discard + Drop>(x: T) needs(T::Needs) gives(T::Gives) {}`.

r[values.drop.call]
Wherever a value whose type implements `Drop` is dropped
([values.drop](03-values-and-places.md)), the call of its `drop` is
checked as a call written at that point: its `needs` entries are
discharged from what is in scope there, and what it gives enters scope
there, unnamed. A function in which a value is dropped where a need of its
`drop` is not met is rejected, and the error names the value, the point
and the need. What `drop` gives is then subject to the ordinary rules: a
permission that is `Discard` may go unused, and a linear one must be
consumed. A `Gives` that is not known, as `T::Gives` is under a bound
`T: Drop`, is treated as linear; a bound `T: Drop<Gives = ()>` says it is
not.

r[values.drop.before-gives]
Where a function returns, at the end of its body or at a `return`, its
parameters and locals are dropped before the entries of its `gives` block
are found. So what a `drop` gives there may be what the function gives.
This holds of a written `drop` too: the fields it leaves are dropped
before its own `gives` is found.

r[values.drop.discard]
A type is `Discard` exactly when a value of it may be dropped where
nothing is in scope:

- a struct or enum that implements `Drop` is `Discard` when its `Needs`
  is the empty set after reduction and its `Gives` is `()`;
- a struct or enum that implements no `Drop` is `Discard` when it is not
  declared `!Discard` and the type of every field is `Discard`, a field
  whose type is a parameter counting as that parameter does at the
  instantiation ([types.class.discard.param](02-types.md));
- a tuple, an array or a closure is `Discard` when every component or
  capture is, and is otherwise linear;
- a union declares `!Discard` unless every field is `Discard`.

A type that implements `Drop` and is not `Discard` is not linear either:
a value of it is dropped only where `values.drop.call` accepts the call.
A `Discard` type satisfies the bound `Drop`, with `Needs = ()` and
`Gives = ()`: through its implementation if it has one, and otherwise
through one the compiler supplies, as it supplies the classes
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
from what the body has in scope. So the implementation's `Needs` covers
what its fields' drops need, and a linear field is consumed in the body
as today.

r[values.drop.derive]
`#[derive(Drop)]` on a struct or enum writes the implementation whose
`drop` has an empty body. Its `Needs` is the list of its fields' `Needs`,
in declaration order, a variant's fields following the previous variant's,
and its `Gives` is `()`. Each type parameter marked `?Discard` that is the
type of a field gains the bound `Drop<Gives = ()>` in that implementation.
The implementation is checked as written code is: it is rejected where a
field is linear, or where what a field's `drop` gives is linear. What a
field's `drop` gives that is `Discard` goes unused.

r[values.drop.param]
A type parameter or associated type marked `?Discard` and bounded by
`Drop` may be instantiated with any type that implements `Drop` or is
`Discard`. Code it scopes over may let a value of it go where its `Needs`
is in scope, by `values.drop.call`, and otherwise treats the value as
linear ([types.param.discard](02-types.md)). An implementation of `Drop`
for a generic type may bound by `Drop`, with or without `Gives = ()`, a
parameter that the type marks `?Discard`, and adds no other bound to what
the type declares. Where the bound does not hold, the type does not
implement `Drop`, and its values are linear unless it is `Discard`.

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
| `ops.for.iter` | The call of `next` in the expansion needs the iterator's list, as `gen.std.iter` is revised |
| `types.param.discard`, `gen.assoc.discard` | A marked parameter or associated type bounded by `Drop` may be let go where its `Needs` is in scope (`values.drop.param`) |
| `gen.trait.perm` | A trait states the permissions a method borrows with a needs list: `needs Needs;` and `fn next(&mut self) -> Option<Item> needs(Needs);`. An associated permission type remains for a permission that a method takes by value or gives |
| `gen.std.iter` | `Iterator` declares `needs Needs;` and `next` has `needs(Needs)`. An adapter's list names the lists of what it holds: `needs Needs = (I::Needs, F::Needs);` |
| `fn.closure.move.needs` | The trait's method has `needs(N)` for a needs list `N`, and a `move` closure's `N` lists, each by `&`, the permissions its body borrows. A function that keeps a closure beyond the scope of any permission requires `F::Needs = ()` |
| `mem.alloc.heap` | `Allocator` declares `needs Needs;` where it declares `type Needs: ?Discard + Fungible`, and `alloc` has `needs(Needs)`. `System` defines `needs Needs = (&Heap);` |
