# 82. Proposed: a sequential machine model, Corps, and the Heap (RFC 0082)

**Every rule in this chapter is from
[RFC 0082](../design/rfcs/0082-machine-model.md), a draft the owner has not
decided. None is implemented.** Until it is accepted and built, chapter 9
stays in force.

r[mach.model]
Memory is a set of blocks. A block has a size, an alignment, whether it is
live, the Corp it belongs to, and one abstract byte per offset: an
uninitialized byte, a data byte, or the `i`-th byte of a pointer. The
operations are loading and storing a value of a type, copying and moving a
run of bytes, and `write_bytes`. An operation faults when its block is not
live, its range leaves the block, its address is not aligned for its type,
or a load's bytes are not a value of its type. Memory is sequential: one
thread, no atomics. A checked program never reaches a fault.

r[mach.value]
A load or a store moves a whole value. Layout is opaque:
`size_of<T>()` and `align_of<T>()` are constants of the target, and the
compiler generates for every type an encoding into abstract bytes and a
decoding back, with the law that decoding an encoded value gives the
value. No other fact about a type's bytes is available.

r[corp.trait]
A Corp is a type implementing `foundation::Corp`. It names the charter of
its stakes and its books: a logical relation between the blocks tagged
with it and the stakes it has handed out as Shares. A block belongs to one
Corp, and a Corp's books mention only its own blocks. `reads<C, T>(x, a,
v)` holds when in every memory that `C`'s books accept with the stake `x`
and any compatible rest, loading a `T` at `a` does not fault and gives
`v`; `writes<C, T>(x, a, v, y)` holds when storing `v` at `a` turns
every such memory into one that `C`'s books accept with `y` and the same
rest.

r[place.trait]
`Place<T, a>` is implemented for a permission that lets its holder read a
`T` at address `a`, and `PlaceMut<T, a>` for one that lets it write. An
implementation names its Corp and gives `ready`, `value` and the proof
`load_ok`, and for `PlaceMut` also `set` and the proof `store_ok`, stated
against `held<C>(self)`: the join of the stakes of every `Share<C, _>`
among the permission's fields at any depth, which the compiler computes
from the type's declaration. An implementation without its proof is
rejected.

r[ptr.via]
A `Ptr<T>` is never dereferenced by `*`. `p.via(&c)` yields a read-only
place of type `T` at `p`, and `p.via_mut(&mut c)` an exclusive one, where
`c`'s type implements `Place<T, a>` or `PlaceMut<T, a>`. Each needs a
proof that `p.addr === a` and one that `c` is ready, and the yielded place
holds `c`'s value; when an exclusive place's use ends, `c` holds `set` of
the value left in it. The place borrows `c` while it is in use.

r[heap.grant]
`Grant<T, a, f>` from `std::heap` is the right, at fraction `f`, to the cell
of type `T` at `a`. Its state `slot: Snap<Slot<T>>` is `Slot::Uninit` or
`Slot::Init(v)`. Every Grant is a `Place<T, a>`, ready when its slot is
`Init`; a Grant at fraction 1 is a `PlaceMut<T, a>` and a
`PlaceMut<Slot<T>, a>`. A Grant at fraction 1 splits into two halves that
agree on the slot and rejoin for the same address. `init` needs a slot that
is `Uninit` and leaves `Init` of the value; `take` needs `Init` and leaves
`Uninit`; `free` needs the Grant at fraction 1 with an `Uninit` slot and
the allocation's `Block`.

r[env.birth]
A trusted declaration that gives a permission whose type is sealed
(`perm.struct`) is accepted only in the module that declares that type, or
one of its descendants. The memory such a declaration gives is born into
the Corp of that permission.
