# 82. Proposed: a sequential machine model, Corps, and the Heap (RFC 0082)

**The rules of this chapter are from
[RFC 0082](../design/rfcs/0082-machine-model.md), except that
[RFC 0107](../design/rfcs/0107-access-through-claims.md) adds `corp.claim`,
`ptr.borrow` and `ptr.offset` and changes `heap.grant`, and
[RFC 0112](../design/rfcs/0112-sizes-known-to-proofs.md) changes `mach.value`
and adds `mach.value.size`, and
[RFC 0118](../design/rfcs/0118-a-corp-says-who-owns-each-value.md) adds
`corp.owns`, and
[RFC 0166](../design/rfcs/0166-cells-record-the-exact-type.md) (proposed) adds
`mach.type` and has `mach.model` name it.** Until they are
built, chapter 9 stays in force.

r[mach.model]
The machine model has two layers. Layer 0, raw memory, is a set of blocks.
A block has a size, an alignment, whether it is live, and one abstract
byte per offset: an uninitialized byte, a data byte, or the `i`-th byte of
a pointer. Its operations read and write a run of bytes at an alignment,
copy and move a run of bytes, write a byte over a run (`write_bytes`), and
birth and retire blocks. An operation faults when its block is not live,
its range leaves the block, its address is not aligned as the operation
says, or, for a copy, its ranges overlap. Layer 0 knows no types, logical
data or Corps. Layer 1, typed memory, adds to each block the Corp it
belongs to and a ghost record holding, for each location where a value was
stored, that value's logical part and its exact type ([mach.type]); the
ghost record erases, and the records are shared by every Corp. Records are keyed by location: `Loc`
pairs an address (`mem.model`, a block and an offset) with the cell
identity a pointer carries (`mem.cell.identity`), and `p.loc` is a
pointer's location. Distinct zero-sized cells have equal addresses and
distinct locations, so distinct records. Each operation of layer 1 is one
operation of layer 0 together with a change to the ghost records. Its
operations are loading, taking and storing a value of a type, and copying,
moving and writing bytes over a run of values of a type, counted in values.
Beyond layer 0's faults, an operation faults when the bytes and ghost
record are not a value of its type. A load copies a value out and leaves
its record; it faults unless the type's ghost part holds nothing linear
and no Share. A take moves a value out and clears its record, so the
holdings in the record leave memory with the value. A store writes a
value's bytes and record. Element `i` of a run at `a` lies `i` values past
`a`, in a cell of its own. `copy` carries each source element's record to
the matching destination element and faults unless those records are
copyable; `move` carries the records and clears them at the source;
`write_bytes` gives each element the type's ghost part when the type has
no logical part, and none otherwise. The runs of a bulk operation are
aligned for its type, and on zero values it changes nothing. A write
replaces the records it hits, over its bytes or at its locations, and
faults unless each is copyable. Retiring a block loses the records left in
it, and faults unless each is copyable. Blocks are born and retired only by
the environment and the stack. Memory is sequential: one thread, no atomics. A
checked program never reaches a fault, provided the contracts of its
trusted declarations are true.

r[mach.value]
A load or a store moves a whole value. `size_of<T>()` and `align_of<T>()`
are constants of the target. Proofs see them through `Layout.size` and
`Layout.align` of `T`'s layout, a pair `(k, m)`, which unfold to `m * 2^k`
and `2^k`: the alignment is a power of two and divides the size. The
layout is `T`'s own, not its snapshot type's. It is computed by the rule
the backends lay values out with ([mach.value.size]), so two types whose
layouts are known have provably equal sizes exactly where their sizes are
equal. Three kinds of type have a layout that is not known: a type
parameter and an associated type of one, which have one layout each, equal
to that of a type the bounds fix them to; a hidden type of a trait value;
and a trait value itself, whose layout is one for the same payload type
under the same bounds. A type made of these has a layout computed from
theirs. No proof sees the order or the offsets of a type's fields. The
compiler generates for every type an encoding of its runtime part into
abstract bytes and a decoding back. A value's ghost part (the tags of its
unions, its logical and proof fields, and its `Phantom` parts) has no
bytes; decoding takes it as a second argument, and decoding an encoded
value with its own ghost part gives the value. A load takes the ghost part
from memory's ghost record, never from the permission it is made through,
so the permissions inside a stored value are held by the cell exactly
once. No other fact
about a type's bytes is available.

r[mach.type]
The *exact type* of a value is a logical value that says which type `T` of
values that run it has. A record holds it, so two records are equal only if
the exact types are. The exact types of two types are equal when both are the
same built-in form or the same declaration, with equal arguments: for an
argument that is a type of values that run, its exact types are equal; for one
that is a type of the logic, it is one type to proofs, and each bound that the
declaration puts on that parameter is given by the same implementation at equal
arguments; for one that is a value, a length among them, the values are equal
(`===`). Arguments that are proofs don't count. The parts of a tuple type and
the parameters and the result of a function pointer type are such arguments; where
a part of a tuple names an earlier part, the later ones are equal for every
value of it. The bounds, binders and body of a trait value type are arguments
too, whatever a value of it hides. No two other types have exact types that are
provably equal. A type parameter, an associated type of one and a type that a
trait value hides have an exact type that is not known, one for each, but for an
associated type that a bound fixes, which has that of the type it is fixed to. A
type made of these has one computed from theirs.

A type has an exact type if each type and each value among its arguments, at any
depth, is of an ordinary type ([logic.level]). Its fields don't matter. The types
that a type parameter takes that takes ordinary types all have one
([logic.level.arg]). `foundation::typed::copyable<T>()` is a function of `T`'s
exact type. The exact type is erased, and no program and no proof can write it.

r[mach.value.size]
A type with no run-time representation, that is a logical type or a
`Phantom` one, takes no bytes and is aligned to 1. An integer or a float
of `n` bits takes `n / 8` bytes, `bool` takes 1 and `char` takes 4. Each
has the alignment the target's C gives it, a power of two that is at most
its size: its size on most targets, but 4 for a `u64` on i686 and 8 for a
`u128` on s390x. `Ptr<T>`, a function pointer, `usize` and
`isize` have the target's pointer width, whatever `T` is. A reference to a
slice or to a `str` is a pointer and a `usize`. An array of `n` elements
takes `n` times the element's size and has its alignment, or 1 where the
size is 0. A struct and a tuple place their run-time fields in turn, each
at the next multiple of its alignment. A union places its variants, each
as a struct of its fields, in the same bytes. An enum is a `u32` tag, then
its variants placed as a union's at the next multiple of their alignment;
where no variant has bytes it is the tag alone. A struct, tuple, union or
enum is aligned to the largest alignment in it, and its size is rounded up
to a multiple of that. One kind of enum has no tag: one without a `repr`
and of exactly two variants, where one has no bytes and the other holds one `Ptr<T>` and
nothing else with bytes, has the size and alignment of that pointer, and
null stands for the variant without bytes. `Option<Ptr<T>>` is one. The
pointer may be inside structs and tuples whose other fields have no bytes.
A function pointer does not count, nor does an enum that is stored this way
itself, so `Option<Option<Ptr<T>>>` has a tag. Whether an enum such as
`Option<T>` has a tag depends on the type parameter, so its size is not
known. Where a size computed this way is over the target's
largest `isize`, the layout is instead that of a type without bytes. This
holds for each struct, tuple, array and union, and for each variant of an
enum, as a part of a larger type too, so the larger type's layout is computed
from it as from any other part. A program is not built when a run-time type
in it is over that limit or has a part that is, also where the program has
only a borrow of the type or a pointer to it. A
fact about a type parameter's size therefore holds of a type made of it
only as far as the sizes stay within that limit: `layout_size<[T; 2]>()` is
`2 * layout_size<T>()` where that product is at most the largest `isize`.

r[corp.trait]
A Corp is a type implementing `foundation::Corp`. It names the charter of
its stakes and its books: a logical relation between the memory of the
blocks tagged with it, which is all its books can see, and the join of the
stakes it has handed out. A program holds those stakes as linear claims
(`corp.claim`) at the Corp's own asset, which `create` never returns. An
implementation proves that its books accept the empty memory with the empty
stake, that any stake they accept is valid in its charter, that a birth keeps
them with the born stake (which names the block's size and alignment) added,
that a retire keeps them with that stake removed, and that books holding a
block's born stake know the block is live. It also says which stakes own the
value at a location (`corp.owns`). It need not prove that its books hold
with a stake missing. The Heap's do not, because they account for all its live
memory: the token of each live block is claimed, each byte of a live block is
claimed as raw or as part of a run of cells, and where a byte is part of a run,
all of that run is claimed as part of it, with each of its cells claimed whole.
So no exchange gives up a value stored in the Heap. At a Corp's asset, a claim
is created only by a birth, given up only by a retire, and otherwise split,
joined, or changed by an access the books allow or by an exchange that keeps
the books for every rest; `update` is refused there. `reads<C, T>(x, a, v)`
holds when `a` is in a block of `C` and, in every memory that `C`'s books
accept with `x` joined to some rest, observing a `T` at `a` gives `v`;
`writes<C, T>(x, a, v, y)` holds when `a` is in a block of `C` and
replacing the value at `a` by `v` turns every such memory into one that
`C`'s books accept with `y` and the same rest, and `y` is alone at `a` where
`corp.owns` asks for it; the old value and its
holdings go to the writer. `stores<C, T>(x, a, v, y)` says the same of a store
of `v` that takes nothing out: the store does not fault, so all that it writes
over is copyable. The three are stated with the logical `observe`,
which reads a value's bytes and ghost record without moving or copying
anything, the store, and the derived `replace`, a take followed by a store.

r[corp.owns]
A Corp says who owns each value stored in its memory: `owns(x, l)` holds when
the stake `x` is the claim to what is stored at the location `l`, or a part of
that claim. An implementation proves three laws. The empty stake owns nothing.
Where two stakes are valid together, their join owns `l` exactly when at least
one of the two does. And where the books accept a stake `x` in a memory whose
record at `l` is not copyable, `x` owns `l`. A stake `y` is *alone* at `l` when
no stake that is valid together with `y` owns `l`. Each right that a Corp gives
to put a value at a location (`stores` and `writes` of `corp.trait`, and any
other) requires, unless the value is copyable (`mach.model`), that the stake
`y` which the writer gets is alone at that location. The right to move a run of
values requires it at each location that a value moves to. So a value that may
not be lost always has an owner, and right after it was stored no value in
memory, not even itself, holds a part of the claim to it. It follows, for all
Corps of a program together, that from each such value one gets to the program
by going from a value to one that holds a part of the claim to it, and that a
program which returns with no claim has left no such value in memory. This says
nothing about a program that aborts. Here a value may be lost exactly when it
is copyable: it holds nothing linear and no Share. A value that holds a Share
may not, even if a program may drop it.

r[corp.claim]
A permission reaches a Corp's memory through a claim to a state. The
library that declares the permission chooses the state, a type `G` of
plain data, and an index type `I` for what never changes while the
permission lives, such as a location and a length. It implements
`foundation::corp::State<S, I>` for `G`: `G::holds(x, i)` is an invariant
between a state and its index, and `G::stake(x, i)` the stake of `S` they
stand for. `foundation::corp::Holding<S, K, x>` is the type of the Shares
that `corp.trait` puts at the Corp `K`'s own asset: the claim to the stake
`x` in `K`'s books. `Claim<K, I, G, i>` is the claim, in the same books, to
the stake of its field `state: Snap<G>` at `i`. Where `corp.trait`
or `env.birth` speaks of a Share at a Corp's asset, or of the stakes a Corp
has handed out, it means Holdings and Claims. Both are linear and have no bytes: neither can be copied, dropped or
built outside `foundation::corp`. A Claim's state may be read in proofs
anywhere, as a snapshot that proves nothing once the Claim is gone. Nothing
outside `foundation::corp` may assign or replace the state, or lend it
exclusively. `claim(h, x)` turns a Holding into a Claim with the state `x`,
given a proof that its stake is `G::stake(x, i)` and one of `G::holds(x,
i)`; `holding(c)` turns it back, and `valid(&c)` gives
`G::holds(c.state, i)`.

r[ptr.borrow]
A `Ptr<T>` does not implement `Deref`, so `*p` is rejected. Two trusted
functions of `foundation::corp`, generic in the Corp and the state, lend
the value a pointer leads to. `borrow(p, &c, v)` gives a `&T` that borrows
the Claim `c` and whose value is `v`. It needs
`reads<K, T>(G::stake(c.state, i), p.loc(), v)`.
`borrow_mut(p, &mut c, old, next, after)` gives a `&mut T` that borrows `c`
exclusively and whose value is `old`. It needs
`reads<K, T>(G::stake(c.state, i), p.loc(), old)` and, for every value `v`,
`G::holds(next(v), i)`,
`writes<K, T>(G::stake(c.state, i), p.loc(), v, G::stake(next(v), i))` and
`after(next(v), v)`. When the loan ends with the value `v` in the
place, `c.state` is `next(v)`, and the caller knows `after(c.state, v)`.
Nothing outside `c` changes. An access therefore needs the whole right to
it in one Claim: two Claims that hold parts of that right are joined first.

r[ptr.offset]
`offset(p, &c, n)`, of `foundation::corp`, is the pointer to the `n`-th
cell of type `T` after `p`; its location is `p.loc().elem<T>(n)`. It needs
a proof that, in every memory `K`'s books accept with `c`'s stake, the
bytes of that cell lie inside one live block of `K`.

r[heap.grant]
`Grant<T, a, f>` from `std::heap` is the right, at fraction `f`, to the cell
of type `T` at `a`. It holds a Claim (`corp.claim`) in the Heap's books.
Its slot, `g.slot()`, is `Slot::Uninit` or `Slot::Init(v)`; it may be read
in proofs anywhere, and changes only through the operations below. When
the slot is `Init(v)`, `g.get(p)` gives a `&T` to `v`, and at fraction 1
`g.get_mut(p)` a `&mut T`; the slot is `Init` of the value left when that
loan ends. Both need a proof that `p.loc()` is `a`. A Grant at fraction 1
splits into two at `HALF` that agree on the slot, and two at `HALF` with
equal slots rejoin. `init` needs an `Uninit` slot and leaves it `Init` with
the value; `take` needs an `Init` one and leaves it `Uninit`; `free` needs
the Grant at fraction 1, `Uninit`, with the allocation's `Block`. Each of
these gives its results' slots as facts. At fraction 1, `g.into_holding(slot)`
gives up the Grant for its Holding (`corp.claim`), whose stake is
`cell_of<T>(a, slot)`, and `Grant::from_holding` makes a Grant of such a
Holding. The lemmas `cell_reads` and `cell_writes` of `std::heap` say that
the stake of a cell that holds a value reads that value and writes any
other, so a user's own permission over a cell proves its access without
seeing the Heap's books.
Allocation needs the root permission `Heap`, which is the Heap Corp's type.

r[env.birth]
A trusted declaration whose results, `gives` or `&mut` parameters contain,
at any depth that `Held` counts, a `Share` at a Corp's asset is accepted
only in the module that implements `Corp` for that Corp, or a descendant;
one that so contains a value of any other sealed type (`perm.struct`) is
accepted only in the module that declares that type, or a descendant. When that value owns a Corp's Shares, the declaration's
memory is born into that Corp with the stake `born`; a declaration that
takes such Shares by value retires the block and takes back its whole
`born` stake. Its contract has to make sure that every record left in the
block is copyable.

r[mach.assign]
Every assignment `p = e` to an initialized place installs the new value
first and then drops the old one, whatever the place is: a local, a field
of one, an array element, or a place reached through a reference or
yielded by `borrow_mut`. In memory this is a replace followed by the drop, so
a Corp's books hold while the destructor runs. Assigning over a linear
value is an error, as before. `values.open.assign`, `core.check.assign`,
`core.check.replace` and chapter 14's elaboration of `p = e` follow this
order.
