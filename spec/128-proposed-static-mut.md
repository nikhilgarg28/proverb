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
copied nor written. `NAME.id()` is its `AllocId`. Nothing is known of it but
that it is always the same: no proof shows that it equals another id.

`acquire<id>` needs `&Globals` and a proof of `id === self.id()`. If the
storage is with the static, it gives the storage's location `a`, a pointer
to it, a `StaticCell<T, a, id>` and the proof that the pointer's location is
`a`. If not, it gives `None`. `release` takes a pointer to `a`, a
`StaticCell<T, a, id>` and the same proof, and the storage is with the
static again. It needs no root permission.

r[static.mut.cell]
`std::mem::StaticCell<T, a, id>` is the right to the storage at `a` of the
`static mut` of `T` whose id is `id`. It is sealed, linear and has no bytes
at run time. The storage holds a valid `T` for as long as it exists, and
`value()` is that value's model. `get` reads the value in place and `get_mut`
gives it to change in place, each through a pointer to `a`. `acquire` says
nothing about `value()`.

r[static.mut.init]
The initializer of a `static mut NAME: T` is checked as the body of a
function that returns `T`, has no parameters and holds no permission. It is
a constant expression ([const.expr](03-values-and-places.md)) that may also
call functions. The compiler runs it while it builds the program, and the
storage starts with the value it returns. An operation that would abort is
a compile error, as in any constant expression. A function that it reaches
must have a body that the compiler has checked: an initializer reaches no
function imported from C.

r[mem.block.raw]
`MemBlock::into_raw` takes a pointer to `a` and a
`StaticCell<MemBlock<N, ALIGN>, a, id>`, and gives a pointer to the block's
first byte, a `Fresh<a, N, ALIGN, id>` and the proof that `a` is aligned to
`ALIGN`, that `N` is positive and that `ALIGN` is a power of two.
`MemBlock::from_raw` takes such a pointer, `Fresh` and proof, and gives the
`StaticCell` and its pointer back. Whatever the bytes hold is a valid
`MemBlock`. Neither has a run-time effect.
