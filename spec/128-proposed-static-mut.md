# 128. Proposed: `static mut` for every type (RFC 0128)

**Every rule in this chapter is from
[RFC 0128](../design/rfcs/0128-static-mut-for-every-type.md), which the owner
accepted on 2026-12-25. None is implemented yet.** Until they are, `static.mut`, `static.mut.acquire`, `static.mut.release`
([chapter 3](03-values-and-places.md)) and `core.check.static-mut`
([chapter 13](13-core.md)) keep their current text.

r[static.mut.handle]
The name of a `static mut NAME: T` stands for a value of the sealed type
`std::mem::StaticMut<T>`, which can be borrowed with `&` and neither moved,
copied nor written. The value is a place of the program, like a `static`: the
storage and the mark that says whether the storage is with the static. Its
snapshot is the location of the storage, which `NAME.loc()` gives, and which is
the same at every use. (The storage lives for the whole run, so no other static
and no other block that is live during the run has that location.)

`acquire` needs `&Globals` and returns an `Option<StaticCell<T>>`. If the
storage is with the static, that is a cell whose location is `self.loc()`, a
fact that `acquire` states in `gives`. If not, it is `None`. `release` takes a
`StaticCell<T>` and needs a proof that its location is `self.loc()`. The storage
is then with the static again. `release` needs no root permission. The program
is sequential (`mach.model`), so testing and setting the mark is one step.

r[static.mut.cell]
`std::mem::StaticCell<T>` is the right to a stored `T`. It is sealed and linear,
and at run time it is the pointer to the storage. Its snapshot contains the
location of the storage, which `loc` gives, and the model of the value in it,
which `value` gives. So two snapshots are equal only if both are, and
`StaticCell` is not `Fungible`. The storage holds a valid `T` for as long as the
cell exists. `get` reads the value in place and `get_mut` gives it to change in
place, which does not change the location. `acquire` says nothing about the
value. The storage need not be a static's: `mem.block.raw` makes a cell from any block of
the right size.

r[static.mut.init]
Every `static mut NAME: T = e;` has an initial value, and `e` is a constant
expression ([const.expr](03-values-and-places.md)), as for a `const` and a
`static`. It calls no function. A type of which no constant expression is a
value cannot be the type of a `static mut`. A starting value (`static.shared`)
counts as one here, so a struct that holds an atomic can be one. The type need not be `Literal`,
since no proof knows the value, but it is `Discard` (`static.class`): what is
in the storage when the program ends is never consumed. So a linear value
cannot be kept in a `static mut`, nor can an `Option` of one.

r[mem.block.uninit]
`MemBlock<N, ALIGN>::UNINIT` is a constant for every `N` and `ALIGN`: a block
whose bytes nothing has written. `MemBlock` is `Literal` and holds no proof
about `N` and `ALIGN`. Where its bytes are handed out, by entering it or by
`into_raw`, it is known that `N` is positive, that `ALIGN` is a power of two and
that the block is aligned to it. To make this true, a program is not built if
it has an instance ([gen.recursion](17-generic-declarations.md)) that enters a block, or
calls `into_raw` on one, of which one of these is false. Whether that code can
run makes no difference. A generic function that is never used with such a block
has no such instance. The error names the block's type and the place in the
program that asks for the instance. `MemBlock::new()` still asks for the proof,
and so refuses such a block where it is made; `UNINIT` does not.

r[static.align]
A target states the largest alignment it guarantees for a static, which is
4096 for every target today. A program with a `static`, a `static mut` or a
constant placed through a `Static<T>` whose type is aligned to more is not
built. A use of any other constant copies it, and relies on no more than that
alignment of the data it copies from.

r[mem.block.raw]
`MemBlock::into_raw` takes a `StaticCell<MemBlock<N, ALIGN>>`. It returns the
cell's location `a` and a pointer to the block's first byte. In `gives` it has a
`Fresh<a, N, ALIGN, INLINE>` and the proof that `a` is the pointer's and the
cell's location and is aligned to `ALIGN`, that `N` is positive and that `ALIGN`
is a power of two. `MemBlock::from_raw` takes such a pointer. It needs the
`Fresh`, with proofs that `a` is aligned to `ALIGN` and `N` is positive, and gives
a cell whose location is `a`. Whatever the bytes hold is a valid `MemBlock`.
Neither has a run-time effect.

Both need a proof that the size of `MemBlock<N, ALIGN>` is `N`, so that the
`Fresh` covers the whole storage and no more. It is, unless `N` is not a
multiple of `ALIGN`. `from_raw` also needs a proof that its alignment is
`ALIGN`.

## Amended rules

`mod.prelude`: the table gains the row "`Literal` | `std::marker`". RFC 0052
puts `Literal` in the prelude, and this RFC's build is the first to have it.
