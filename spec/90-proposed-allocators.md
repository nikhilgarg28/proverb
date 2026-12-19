# 90. Proposed: allocators feed the Heap (RFC 0090)

**Every rule in this chapter is from
[RFC 0090](../design/rfcs/0090-allocators-feed-the-heap.md), a proposal the
owner has not decided. None is implemented.** Until it is accepted and
built, `env.birth` (chapter 82) and chapter 9's `mem.alloc.trait`,
`mem.alloc.sys` and `mem.containers` keep their current text.

r[env.fresh]
`foundation::mem::Fresh<a>` is the right to a live block at `a`, of its
logical fields `n` bytes at alignment `al`, that no Corp keeps: its bytes
are uninitialized and it has no ghost record. It is sealed and linear.
Every live block is tagged by exactly one Corp or held by exactly one
`Fresh`. A trusted declaration in any module may give a `Fresh` in its
results or `gives`, stating that the block is fresh, and may take one by
value, ending the program's right to the block.

r[corp.adopt]
`foundation::corp::adopt<C>(f: Fresh<a>)` tags the block `C`'s and gives
a Share at an asset `c` with a stake `s`, and the fact that `c` is
`corp_asset<C>()` and `s` is `C::born(a, f.n, f.al)`. `release<C>` needs
a Share whose asset and stake are exactly those, and gives back the
`Fresh`. Both are accepted only in the module that implements `Corp` for
`C`, or a descendant. They are checked, not trusted: `adopt` keeps `C`'s
books by `born_ok`, and `release` by `retire_ok` and `born_live`.

r[heap.bytes]
`std::heap::Bytes<a, n>` is the Heap's Share of `n` uninitialized bytes at
`a`. `Heap::adopt` turns a `Fresh` into `Bytes` and `Heap::release` turns
`Bytes` back into a `Fresh`. `into_grant<T>` turns `Bytes` with room
and alignment for a `T` into an empty `Grant<T, a, 1>`, and `from_grant`
turns an empty `Grant<T, a, 1>` back into `Bytes` of `size_of<T>()`.
