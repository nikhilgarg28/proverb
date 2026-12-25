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
copied nor written. Its snapshot is its key, which no two statics share, and
`NAME.id()` is the `AllocId` made from the key. The model gives each static
an id that no other static, no allocator and no `MemBlock` lent by a `using`
block has. Programs see only that `NAME.id()` is always the same value.

`acquire<id>` needs `&Globals` and a proof of `id === self.id()`. If the
storage is with the static, it gives the storage's location `a`, a pointer
to it, a `StaticCell<T, a, id>` and the proof that the pointer's location is
`a`. If not, it gives `None`. `release` takes a pointer to `a`, a
`StaticCell<T, a, id>` and the same proof, and the storage is with the
static again. It needs no root permission.

r[static.mut.cell]
`std::mem::StaticCell<T, a, id>` is the right to the storage at `a` of the
`static mut` of `T` whose id is `id`. It is sealed, linear and has no bytes
at run time. Its snapshot contains the model of the value in the storage,
which `value()` gives, so two of its snapshots are equal only if the values
are. The storage holds a valid `T` for as long as it exists. `get` reads the value in place and `get_mut`
gives it to change in place, each through a pointer to `a`. `acquire` says
nothing about `value()`, nor that `a` is the location an earlier `acquire`
gave.

r[static.mut.init]
The initializer of a `static mut NAME: T` is checked as the body of a
function that returns `T`, has no parameters and holds no permission. It is
a constant expression ([const.expr](03-values-and-places.md)) that may also
call functions. The code it reaches is the initializer and the body of every
function that reached code calls, whether or not the call would be made;
erased code is not reached. Every function reached has a body that the
compiler checked, or is an operation the compiler supplies, such as
`size_of`. So an initializer reaches no function imported from C.

The compiler runs the initializer while it builds the program, with the
layouts and integer widths of the target, and the storage starts with the
value it returns. A run that takes more than ten million steps, 256 MiB of
values or 512 nested calls, or that cannot go on, is a compile error at the
initializer.

r[static.mut.align]
A target states the largest alignment it guarantees for a static, which is
4096 for every target today. A program with a `static mut` whose type is
aligned to more is not built.

r[mem.block.raw]
`MemBlock::into_raw` takes a pointer to `a` and a
`StaticCell<MemBlock<N, ALIGN>, a, id>`, and gives a pointer to the block's
first byte, a `Fresh<a, N, ALIGN, id>` and the proof that `a` is aligned to
`ALIGN`, that `N` is positive and that `ALIGN` is a power of two.
`MemBlock::from_raw` takes such a pointer and `Fresh`, with proofs that `a`
is aligned to `ALIGN` and `N` is positive, and gives the `StaticCell` and its
pointer back. Whatever the bytes hold is a valid `MemBlock`. Neither has a
run-time effect.

Both need a proof that the size of `MemBlock<N, ALIGN>` is `N`, so that the
`Fresh` covers the whole storage and no more. It is, unless `N` is not a
multiple of `ALIGN`. `from_raw` also needs a proof that its alignment is
`ALIGN`, as `MemBlock::new` does.
