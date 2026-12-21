# 90. Proposed: allocators feed the Heap (RFC 0090)

**Every rule in this chapter is from
[RFC 0090](../design/rfcs/0090-allocators-feed-the-heap.md), a proposal the
owner has not decided. None is implemented.** Until it is accepted and
built, `env.birth` (chapter 82) and chapter 9's `mem.alloc.trait`,
`mem.alloc.sys` and `mem.containers` keep their current text.

r[env.fresh]
`foundation::mem::Fresh<a>` is the right to a live block at `a` that no
Corp keeps: its bytes are uninitialized and it has no ghost record. Its
size, alignment and origin (the allocator it goes back to) are private,
read through logic accessors. It is sealed and linear. Every live block is
tagged by exactly one Corp or held by exactly one `Fresh`, whose size and
alignment are the block's. A trusted declaration in any module may give a
`Fresh` in its results or `gives`, and must state its size, alignment and
origin there. A trusted declaration may take a `Fresh` by value, and must
need a fact on its origin. No trusted declaration takes a `&mut Fresh`.

r[corp.adopt]
`foundation::corp::adopt<C>(f: Fresh<a>)` tags the block `C`'s and gives a
sealed linear record `Born<C, a>` of the block's size, alignment and
origin, and a Share at an asset `c` with a stake `s`, with the fact that
`c` is `corp_asset<C>()` and `s` is `C::born(a, size, align)`.
`release<C>` needs that record and a Share whose asset and stake are
exactly those, and gives back a `Fresh` with the record's size, alignment
and origin. Both are accepted only in the module that implements `Corp`
for `C`, or a descendant. They are checked, not trusted: an adoption is a
birth into `Mem<C>`, so `adopt` keeps `C`'s books by `born_ok`, and
`release` by `retire_ok` and `born_live`.

r[heap.bytes]
`std::heap::Bytes<a, n>` is the Heap's Share of `n` uninitialized bytes at
`a`, with the block's `Born` record inside; its alignment and origin are
read through logic accessors. `Heap::adopt` needs the root permission
`Heap` and turns a `Fresh` into `Bytes`; `Heap::release` turns `Bytes`
back into the `Fresh` that was adopted. `into_grant<T>` needs
`size_of<T>() === n` and `align_of<T>()` at most the block's alignment, and
gives an empty `Grant<T, a, 1>` with a `Spent<a, n>`; `from_grant` takes
an empty Grant with its `Spent` and gives the `Bytes` back.

r[fn.contract.ambient]
`foundation::marker::Ambient` is derived, and the derive is accepted only
for a public, zero-sized struct whose fields are all public, which is
`Fungible` because its snapshot is the unit value, and has no `Drop`. A
`needs` entry of type `T`, `&T` or `&mut T` with `T: Ambient`, that the
caller's scope does not hold, is filled with a value of `T` made at the
call, which ends after it. `std::alloc::Global` is ambient.

r[heap.grants]
`std::heap::Grants<T, a, n, f>` is the right to `n` consecutive cells of
`T` from `a`, at fraction `f`; its `slots`, a sequence of length `n`, say
which hold values. Cell `i` is at `a.elem<T>(i)`. `Bytes::into_grants`
turns `n` bytes into `count` empty cells when `count * size_of<T>()` is `n`
and `T`'s alignment fits the block's, leaving a `Spent`; `from_grants`
needs every cell empty and a matching carve count and element size. `split_at(g, k)` needs `k <= n` and gives the first
`k` cells and the rest at `a.elem<T>(k)`, with the sequence split at `k`;
`join` needs the second range to start where the first ends, and
concatenates. `single` and `range` turn a range of one into a `Grant` and
back. `Bytes::split_at(k)` needs `k <= n`; the right part starts at
`a.byte(k)`, with alignment the largest power of two dividing both the
block's alignment and `k`.

For two disjoint whole runs of equal length, `move_cells` requires
`count` equal to that length, an initialized source and an empty destination. It transfers each
source slot and its holdings once, leaving the source slots uninitialized.
Initialization is erased, so a loop of typed takes cannot skip holes by
inspecting the logical slots at run time. For unequal capacities
split both ranges at the live length before the move and rejoin each
suffix afterward. Zero elements leave both runs unchanged. For a
zero-sized element, locations still distinguish cells at equal addresses.
The operation imposes no copying bound on the element type.
