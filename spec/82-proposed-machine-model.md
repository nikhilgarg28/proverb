# 82. Proposed: a sequential machine model, Corps, and the Heap (RFC 0082)

**Every rule in this chapter is from
[RFC 0082](../design/rfcs/0082-machine-model.md), a proposal the owner has not
decided. None is implemented.** Until it is accepted and built, chapter 9
stays in force.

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
stored, that value's logical part; the ghost record erases, and the
records are shared by every Corp. Records are keyed by location: `Loc`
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
faults unless each is copyable. Blocks are born and retired only by the
environment and the stack. Memory is sequential: one thread, no atomics. A
checked program never reaches a fault, provided the contracts of its
trusted declarations are true.

r[mach.value]
A load or a store moves a whole value. Layout is opaque:
`size_of<T>()` and `align_of<T>()` are constants of the target. Proofs
see them through `Layout.size` and `Layout.align` of `T`'s snapshot type,
which unfold to `m * 2^k` and `2^k` for a pair `(k, m)` the opaque
`Layout.of` gives: the alignment is a power of two and divides the size,
and nothing else about a layout is known. Runtime types with the same
snapshot type have the same layout. The
compiler generates for every type an encoding of its runtime part into
abstract bytes and a decoding back. A value's ghost part (the tags of its
unions, its logical and proof fields, and its `Phantom` parts) has no
bytes; decoding takes it as a second argument, and decoding an encoded
value with its own ghost part gives the value. A load takes the ghost part
from memory's ghost record, never from the permission it is made through,
so the permissions inside a stored value are held by the cell exactly
once. No other fact
about a type's bytes is available.

r[corp.trait]
A Corp is a type implementing `foundation::Corp`. It names the charter of
its stakes and its books: a logical relation between the memory of the
blocks tagged with it, which is all its books can see, and the join of the
stakes it has handed out. Those stakes are held as Shares at the Corp's own
asset, which `create` never returns. An implementation proves that its
books accept the empty memory with the empty stake, that any stake they
accept is valid in its charter, that they still hold when part of the stake
is dropped, that a birth keeps them with the born stake (which names the
block's size and alignment) added, that a retire keeps them with that stake
removed, and that books holding a block's born stake know the block is
live. At a Corp's asset, a Share is created only by a birth, given up
only by a retire, and otherwise split, joined, or changed by an access the
books allow or by an exchange that keeps the books for every rest; `update`
is refused there. `reads<C, T>(x, a, v)` holds when `a` is in a block of
`C` and, in every memory that `C`'s books accept with `x` joined to some
rest, observing a `T` at `a` gives `v`;
`writes<C, T>(x, a, v, y)` holds when `a` is in a block of `C` and
replacing the value at `a` by `v` turns every such memory into one that
`C`'s books accept with `y` and the same rest; the old value and its
holdings go to the writer. Both are stated with the logical `observe`,
which reads a value's bytes and ghost record without moving or copying
anything, and the derived `replace`, a take followed by a store.

r[place.trait]
`Place<T, a>` is implemented for a permission that lets its holder read a
`T` at address `a`, and `PlaceMut<T, a>` for one that lets it write. An
implementation names its Corp and gives `ready`, `value` and the proof
`load_ok`, and for `PlaceMut` also `set` and the proofs `store_ok`,
`set_ready`, `set_value` and `set_frame` (a write changes nothing outside
the Corp's own stakes), stated against `stakes<C>(self)`: the join of
the stakes of the Shares at `C`'s asset that the value owns. The compiler
computes `stakes` as it computes `Held`: through fields of runtime and
`Phantom` types and the active variant of an enum, never inside a `Snap`,
a logical field or a proof field, and never into what is stored in a cell,
which memory's ghost record holds. `frame<C>(self)` is the value with, in
each struct that has a Share at `C`'s asset as a field, that Share and the
struct's logical and proof fields replaced by placeholders; runtime fields,
other permissions and other Corps' Shares are kept.

r[ptr.via]
A `Ptr<T>` does not implement `Deref`, so `*p` is rejected. `p.via(&c)`
yields a read-only place of type `T` at `p`, and `p.via_mut(&mut c)` an
exclusive one, where `c`'s type implements `Place<T, a>` or
`PlaceMut<T, a>`. Each needs a proof that `p.loc === a` and one that `c`
is ready, and the yielded place holds `c`'s value; when an exclusive
place's use ends, `c` holds `set` of the value left in it. The place
borrows `c` while it is in use.

r[heap.grant]
`Grant<T, a, f>` from `std::heap` is the right, at fraction `f`, to the cell
of type `T` at `a`. Its state `slot: Snap<Slot<T>>` is `Slot::Uninit` or
`Slot::Init(v)`; it may be read anywhere and assigned only inside
`std::heap`. Every Grant is a `Place<T, a>`, ready when its slot is `Init`,
and a Grant at fraction 1 is a `PlaceMut<T, a>`. A Grant at fraction 1
splits into two at `HALF` that agree on the slot, and two at `HALF` with
equal slots rejoin. `init` needs a Grant that is not ready and leaves it
ready with the value; `take` needs a ready one and leaves it not ready;
`free` needs the Grant at fraction 1, not ready, with the allocation's
`Block`. Each of these gives its results' `ready` and `value` as facts.
Allocation needs the root permission `Heap`, which is the Heap Corp's type.

r[env.birth]
A trusted declaration whose results, `gives` or `&mut` parameters contain,
at any depth that `Held` counts, a `Share` at a Corp's asset is accepted
only in the module that implements `Corp` for that Corp, or a descendant;
one that so contains a value of any other sealed type (`perm.struct`) is
accepted only in the module that declares that type, or a descendant. When that value owns a Corp's Shares, the declaration's
memory is born into that Corp with the stake `born`; a declaration that
takes such Shares by value retires the block and takes back its whole
`born` stake.

r[mach.assign]
Every assignment `p = e` to an initialized place installs the new value
first and then drops the old one, whatever the place is: a local, a field
of one, an array element, or a place reached through a reference or
yielded by `via_mut`. In memory this is a replace followed by the drop, so
a Corp's books hold while the destructor runs. Assigning over a linear
value is an error, as before. This replaces the drop-first order of
`values.open.assign`, of the note under `core.check.assign`, and of
chapter 14's elaboration of `p = e`.
