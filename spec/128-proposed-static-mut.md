# 128. Proposed: `static mut` for every type (RFC 0128)

**Every rule in this chapter is from
[RFC 0128](../design/rfcs/0128-static-mut-for-every-type.md), a proposal the
owner has not decided. None is implemented.** Until it is accepted and
built, `static.mut`, `static.mut.acquire`, `static.mut.release`
([chapter 3](03-values-and-places.md)) and `core.check.static-mut`
([chapter 13](13-core.md)) keep their current text.

r[static.mut.handle]
The name of a `static mut NAME: T` stands for a value of the sealed type
`std::mem::StaticMut<T>`, which can be borrowed with `&` and neither moved,
copied nor written. Its snapshot is the location of its storage, which
`NAME.loc()` gives. The storage lives for the whole run, so no other static
and no block that is live during the run has that location. Programs see only
that `NAME.loc()` is always the same value.

`acquire` needs `&Globals`. If the storage is with the static, it gives a
location `a`, a pointer to it, a `StaticCell<T, a>` and the proof that `a` is
the pointer's location and `self.loc()`. If not, it gives `None`. `release`
takes a pointer to `a`, a `StaticCell<T, a>` and the same proof, and the
storage is with the static again. It needs no root permission.

r[static.mut.cell]
`std::mem::StaticCell<T, a>` is the right to a `T` stored at `a`. It is
sealed, linear and has no bytes at run time. Its snapshot contains the model
of the value in the storage, which `value()` gives, so two of its snapshots
are equal only if the values are. The storage holds a valid `T` for as long as
it exists. `get` reads the value in place and `get_mut` gives it to change in
place, each through a pointer to `a`. `acquire` says nothing about `value()`.

r[static.mut.init]
Every `static mut NAME: T = e;` has an initial value, and `e` is a constant
expression ([const.expr](03-values-and-places.md)), as for a `const` and a
`static`. It calls no function. A type of which no constant expression is a
value cannot be the type of a `static mut`. The type need not be `Literal`
(`static.class`), since no proof knows the value.

r[mem.block.uninit]
`MemBlock<N, ALIGN>::UNINIT` is a constant for every `N` and `ALIGN`: a block
whose bytes nothing has written. A `MemBlock` holds no proof. That `N` is
positive is proved where it is needed. That `ALIGN` is a power of two, and
that the block has that alignment, are known where the bytes are lent, since
a program with a block of any other alignment is not built. `MemBlock::new()`
gives the same value and needs nothing.

r[static.mut.align]
A target states the largest alignment it guarantees for a static, which is
4096 for every target today. A program with a `static mut` whose type is
aligned to more is not built.

r[mem.block.raw]
`MemBlock::into_raw` takes a pointer to `a` and a
`StaticCell<MemBlock<N, ALIGN>, a>`, and gives a pointer to the block's first
byte, a `Fresh<a, N, ALIGN, INLINE>` and the proof that `a` is aligned to
`ALIGN` and that `ALIGN` is a power of two.
`MemBlock::from_raw` takes such a pointer and `Fresh`, with proofs that `a`
is aligned to `ALIGN` and `N` is positive, and gives the `StaticCell` and its
pointer back. Whatever the bytes hold is a valid `MemBlock`. Neither has a
run-time effect.

Both need a proof that the size of `MemBlock<N, ALIGN>` is `N`, so that the
`Fresh` covers the whole storage and no more. It is, unless `N` is not a
multiple of `ALIGN`. `from_raw` also needs a proof that its alignment is
`ALIGN`.
