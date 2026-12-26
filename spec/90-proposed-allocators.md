# 90. Proposed: allocators feed the Heap (RFC 0090)

**Every rule in this chapter is from
[RFC 0090](../design/rfcs/0090-allocators-feed-the-heap.md), which the owner
accepted on 2026-12-25, and std has the allocators, the arena, `Box` and `Vec`
of it.** `env.birth` (chapter 82) and chapter 9's rules on allocators and
containers still have the text from before; RFC 0090 says how each one changes.
[RFC 0152](../design/rfcs/0152-arenas-over-any-allocator.md) revises `heap.bytes`,
`mem.alloc.arena`, `heap.grants` and `perm.fungible.held` here, and says how
`mem.alloc.id`, `mem.alloc.trait`, `mem.alloc.block`, `mem.alloc.ledger` and
`mem.containers.release` read.

r[env.fresh]
`foundation::corp::Fresh<a, n, al, from>` is the right to a live block of `n`
bytes at `a`, aligned to `al`, that no Corp keeps: its bytes are
uninitialized and it has no ghost record. `a` is the block's first byte.
`from` is the allocator it goes back to. It is sealed, linear and `Fungible`. Every live block is
tagged by exactly one Corp or held by exactly one `Fresh`. The block is at
least as large and as strictly aligned as the `Fresh` says; a backend may
round it up, as it does the storage of `MemBlock<10, 16>`, and nothing
reaches the bytes past the `n` that the `Fresh` holds. A trusted
declaration in any module may give a `Fresh` in its results or `gives`. A trusted declaration may take a `Fresh`
by value. One without a body then names its origin with a constant whose
initializer is a call of `AllocId::named`, or the name of another such
constant, in parentheses or not; `INLINE` is no such constant. No
trusted declaration takes a `&mut Fresh`.

r[mem.block]
`std::mem::MemBlock<N, ALIGN>` is `N` uninitialized bytes, aligned to
`ALIGN`, that lie in the value itself. It implements `ScopeMut`. Entering it
gives a pointer to the bytes, a new location `a` that is the pointer's, a
`Fresh<a, N, ALIGN, INLINE>`, and the proof that `a` is aligned to `ALIGN`,
that `N` is positive and that `ALIGN` is a power of two; leaving it takes a
`Fresh` of that type. No trusted C declaration takes a `Fresh` whose origin
is `INLINE`, under any name (`env.fresh`). A function whose frame is larger
than a page writes to each page of it in order before its body runs, so a
frame that does not fit reaches the guard page.

r[corp.adopt]
`foundation::corp::adopt<K>` takes a `Fresh<a, n, al, from>` and a proof that
a stake `x` is `K::born(a.start(), n, al)`, where `a.start()` is the
block's first address. It tags the block `K`'s and gives a sealed linear
record `Born<K, a, n, al, from>` and `Holding<K::Stake, K, x>`, the claim to
`x` in `K`'s books. `release<K>` takes that record, that claim, and a proof
of `clean_on_return<K>(a.start().blk, x)`, and gives the `Fresh`
back: every view and frame accepted with this stake must give a live block
of the recorded extent and alignment with no records. Release clears byte
initialization. Each is declared once, for every Corp, and any module may
call them. An adoption is a
birth into `Mem<K>`, so `adopt` keeps `K`'s books by `born_ok`, and
`release` by `retire_ok` and `born_live` together with `clean_on_return<K>`.

r[heap.bytes]
`std::heap::Bytes<a, n>` is an interval of uninitialized bytes at
`a`. Its alignment, `align`, and that of the block it is in, `block_align`,
are read through logic accessors. `Heap::adopt` needs the root permission
`Heap` and a positive-size `Fresh` whose alignment is a power of two. It gives
the interval and a sealed linear `Receipt<a, n>` holding the unsplit `Born`
record. A receipt's `issuer` says who takes the bytes back. It is
`Issuer::Direct(from)`, the source that the `Fresh` names, or
`Issuer::Ledger(k)`, an allocator written in Proverb, and never
`Issuer::Nobody`. `Heap::release<a, n, al, from>` consumes a receipt whose
issuer is `Direct(from)` and the matching whole uncarved interval, both of
block alignment `al`, to restore the `Fresh<a, n, al, from>`.
A prefix or interior interval cannot release the backing allocation.

An arena keeps its backing receipt. Lending a free positive interval
enters an exclusive loan for its exact base and length in the arena's ledger
`k`, under a number that no loan out has. The receipt for it has the issuer
`Ledger(k)`. Returning a loan consumes its receipt and uncarved interval
and clears only that entry. Loans do not overlap, because each one takes its
`Bytes` out of what the arena holds. No receipt has both kinds of issuer.
Backing release requires all loans returned and the whole interval rejoined.

`nothing` creates a fresh aligned synthetic identity with a zero-length
receipt. Its issuer is not stated, so no allocator accepts it. Only `forget_nothing` retires this
identity once the interval is uncarved. It cannot be freed, split or joined
to another interval.

`into_grant<T>` needs
`size_of<T>() === n` and `align_of<T>()` at most the block's alignment, and
gives an empty `Grant<T, a, 1>` with a `Spent<a, n>`; `from_grant` takes
an empty Grant with its matching `Spent` of count one and the same width and gives the `Bytes` back.

r[mem.alloc.arena]
`std::alloc::Arena<k, B>` is a linear allocator that owns the allocator `B`
its pages come from. Its identity is `Issuer::Ledger(k.loans)`, the ledger it
creates. `new` starts it without a page. `start_in` starts it in a
`Raw<page, room>` of its caller's, whose place, size, issuer and block
alignment are `k.page`, `k.room`, `k.source` and `k.align`; `k.room` is 0 for
an arena from `new`. When its current page cannot hold a request, it takes
another from `B` that can, and the request fails, with nothing more lent, if
`B` has none. A returned allocation is not reused before a reset. `is_unused`
tests at run time that no allocation is still out, `live() === 0`. `reset`,
`finish` and `finish_in` need that fact. `reset` keeps the current page and
the caller's, returns every other page to `B`, and lends the current page from
its start again. `finish` needs `k.room === 0`; it returns every page to `B`
and gives back `B`. `finish_in` does the same for an arena from `start_in`,
and also gives back its `Raw<page, room>` whole, with a receipt whose issuer
is `k.source` and bytes whose block alignment is `k.align`. `std::alloc::NoPages` is an allocator whose every request
fails; its identity is `Issuer::Nobody`, which no receipt names.

r[fn.contract.ambient]
`foundation::marker::Ambient` is derived, and the derive is accepted only
for a public fieldless zero-sized struct constructible in every module, which is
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
back. `Bytes::split_at(k)` needs `0 < k && k < n`. The right part starts at
`a.byte(k)`, with alignment `self.align_at(k)`, the largest power of two
dividing both the backing block's alignment and the absolute byte offset
`a.offset + k`. The left part keeps `self.align_at(0)`, the current
alignment. Byte join requires adjacent positive intervals
of one backing block, gives the whole the length its caller names, and
restores the left alignment and the alignment of the block.

For two disjoint whole runs of equal length, `move_cells` requires
`count` equal to that length, an initialized source and an empty destination. It transfers each
source slot and its holdings once, leaving the source slots uninitialized.
Initialization is erased, so a loop of typed takes cannot skip holes by
inspecting the logical slots at run time. For unequal capacities
split both ranges at the live length before the move and rejoin each
suffix afterward. Zero elements leave both runs unchanged. For a
zero-sized element, locations still distinguish cells at equal addresses.
The operation imposes no copying bound on the element type.

## Revised rule

r[perm.fungible.held]
When built, this replaces the law of `Fungible` in `fn.contract.fungible`
(chapter 80). `Fungible` has one member, `fn same(a: &Self, b: &Self) ->
@(snap!(a) === snap!(b))`: any two values of the type held at once have the
same snapshot. It is an ordinary function, neither a logic fn nor erased.
The two arguments may be one value, so an implementation that holds a Share
learns that the two stakes are equal or have a valid join
(`perm.rules.validate-two.borrowed`), and has to show the snapshots equal in
both cases.
