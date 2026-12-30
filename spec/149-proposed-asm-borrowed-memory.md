# 149. Proposed: memory behind a borrow in asm code (RFC 0149)

**Every rule in this chapter is from
[RFC 0149](../design/rfcs/0149-memory-behind-a-borrow-in-asm-code.md), which the owner accepted on
2026-12-26. It is not implemented on main yet.** [Chapter 121](121-proposed-asm-code.md) says what these operands mean in source, and
[chapter 142](142-proposed-asm-memory-operands.md) how the core writes an operand in the function's own
frame.

## The address of a pointer

r[mem.addr]
`q.addr()`, for a `Ptr` `q`, is its virtual address, a `u64` above 0. It exists in logic, and at run time
in the inputs of an asm block. For an `Option<Ptr<T>>` it is the address in `Some`, and 0 for `None`.
`q.block_addr()` is the allocation that `q` points into and the byte within it, a `BlockAddr`, and exists
in logic only. A `Loc` has the same two functions. They are related by

    q.addr() === (base(q.block_addr().blk) + q.block_addr().off) mod 2^64

where nothing is known of the logic function `base`. So pointers with equal `block_addr` have equal
addresses, and equal addresses say nothing about pointers: an address may be used again after a free, and
the end of one allocation may be the start of another.

No proof gets "above 0" for a `Loc`, which need not be where any pointer points, except for the cell of a
`Grant` in scope (`asm.mem.right`). For a `Ptr` it is a
trusted fact, as that a `Ptr` is never null is today.

## The pointer of a place

r[core.place.ptr]
`asm.mem.address` says which names have an address in source. In the core a statement names the pointer
of a place:

    s ::= .. | let q, h = address p

`q : Ptr<T>` is fresh, with `T` the type of the place `p`, or of its elements for a slice or an array.

The root of `p` is in scope. An index in `p` may be any logical term, and its bound is proved. Nothing
else is asked: `p` may be lent, moved out or without a value, and the statement is no use of it. These
places have no address, and the statement is refused for them:

- a register;
- the payload of an enum, a union or a trait value, and what lies in it;
- a type that is known to have no bytes and is no slice or array;
- a tuple of places `(p0, ..)`. Its component `(p0, ..).i` is the place `pi` in every rule here;
- a tuple, where neither a field of a struct nor an element lies on the way from the root to it, and the
  root is a parameter by `&` or `&mut` or a name that a hold or an accessor gave. Such a tuple may be a
  tuple of places that lie apart. Its components have addresses, each for itself.

*Which place.* An index in `p` counts with the value it has at the statement. `q` is *named for* the place
with those values. A later mention of a place is the same place only if its path is the same and the
contents of its indices are equal by definition. So a write to a variable that is an index makes `xs[i]`
another place, and a write to `p` or through it changes nothing here. A name that a hold of a place gave
stands for that place. A name that an accessor's call gave is a root of its own, whose scope ends where
the hold does.

*How long.* `q` is named for its place until the root's scope ends or the hold is released. A variable
that is declared again under the same name is another root. After a join, in a loop and at a label of asm
code those pointers are named that were named where it was declared, and at each jump to it, a `continue`
included, all of them must still be named. So a loop can't end a variable whose pointer it goes on
using. `h` stays true in any case, since it speaks of numbers.

`h` proves one conjunction of what is known of the address, in the order given here, where `n` is the size
of what `p` holds and `a` the alignment of its type. Pointers come in the order in which they were named:

- for every pointer `r` that is named for the same place: `q === r`;
- for every pointer `r` that is named for a place that `p` is a part of: `q.addr() === r.addr() + k`,
  where `k` is the way to `p` (`core.place.offset`). The sum has no modulus, since the whole place lies
  below 2^64;
- `0 < q.addr()` and `q.addr() + n + 4096 <= 2^64`;
- `0 < n ==> 4096 <= q.addr() && q.addr() % a === 0`. For a `Mem<T>`, `a` is 1.

For a slice or an array `n` is its length times the size of an element, and `a` the alignment of an
element. The last two are the facts that `asm.mem.address` lets `linear` use. The facts about offsets
follow (`core.place.offset`). Erasure drops the statement.

r[core.place.home]
A variable has a *home* if for any place in it, holds of it included, a run-time value `addr q` is made, a
call passes a pointer (`core.place.ptr.param`), or an operand is written with `at`. Then the whole variable
has one address from its declaration to the end of its scope, which is the one that every such use gives,
and at each such use, and at each instruction that reaches it, it holds its current value there. The same
goes for a parameter by `&` or `&mut`, and for a name that an accessor gave, until its release: the home
is the place that was passed or yielded. The variables that the accessor's call holds then have one too.

r[core.place.offset]
`k` is the sum, from the root inwards, of

- `offset[S.f]`, for the field `f` of a struct or a tuple type `S`;
- `i * size_of<T>()`, for the element `i` of a slice or an array of `T`, or a range from `i`.

`offset[S.f]` is a logical `Nat` that depends on nothing but the type and the field. It evaluates to a
number only where the program fixes the layout, as `offset_of!` will say. Until that is built nothing
evaluates it, and `mach.value` keeps its word that no proof sees the order of fields. Two facts come with
`h` for each field on the way, with `m` the size and `b` the alignment of the field's type and `n` the
size of `S`: `offset[S.f] + m <= n` and `offset[S.f] % b === 0`.

r[core.place.ptr.param]
A contract may mention `ptr x.w : Ptr<T>`, for a parameter `x` by `&` or `&mut` and a way `w` of fields
that may be empty, where `core.place.ptr` gives `x.w` an address. Its body starts with such a pointer
named for each `x.w` that the contract mentions. `w` has no elements or ranges yet. A call lends a place
`p` for `x`. A pointer `q` is named for `p.w`, and `q` stands for `ptr x.w` in the contract. The call
then passes the place and no copy. If the signature mentions no pointer of `x`, the callee may get a
copy.

Where the type of `x.w` is a type parameter, `p.w` may not be a tuple of places: it has no address, so no
pointer is named for it, and the call is refused.

r[core.rval.addr]
At run time `addr q` is a value of type `u64`, equal to the logical `q.addr()`. `q` is a pointer that is
named for a place, or a run-time value of type `Ptr<T>` or `Option<Ptr<T>>`. It is no use of the place and
gives no permission to it. The compiler writes it only for the inputs of an asm block, where source
allows an address, and the register that takes the input is `Set` to it.

## The operand

r[core.asm.mem.at]

    a ::= .. | mem p at t # h | mem &p at t # h | mem &mut p at t # h
    t ::= b | b + i * c | b + n | b + i * c + n

These are the arguments of `core.asm.mem` for a place `p` that need not be in the function's own frame:
its root may also be a parameter by `&` or `&mut`, or a name that a hold or an accessor gave, and an
index in it is as in `core.place.ptr`. `b` and `i` are registers of the block, each known to be `Set` as
for a read of it, and stand for their numbers. `c` is a scale that the architecture has: 1, 2, 4 or 8,
and on aarch64 also 16. `n` is a constant from -2^31 to 2^31 - 1, where a negative `n` counts as `2^64 +
n`. On riscv64 there is no `i * c`, and `n` is from -2048 to 2047.

A pointer `q` is named for the place `p`, and `h : @(t mod 2^64 === q.addr())`. What the call needs of
`p`, and what it does with it, is as `core.asm.mem` says, and a write needs `p` to be writable: behind a
`&`, it is not. A place of an unsigned integer type may be the operand for another unsigned type of the
same width, with the same number. Where the instruction's contract asks for the alignment of the operand,
it asks it of `t mod 2^64`.

## Revisions

r[core.asm.mem.together]
This changes `core.asm.mem.exact`, `core.asm.mem.code` and `core.asm.code`.

- An operand with `at` is the memory at `t`. The instruction reads or writes that memory when it runs, and
  a block lists no such place. It is not copied, before the block or in it.
- In `core.asm.code`, `let q, h = address p` joins the statements that may stand in asm code.
- That no two places of a block overlap holds for the operands without `at`. Operands with `at` may
  overlap each other and those.
- No place of a variable that has a home (`core.place.home`) is loaded before the block or stored after it.
  Each instruction reads and writes it where it is. A backend that can't do that refuses the block.

r[asm.mem.wrap]
This changes `asm.mem.right`: `l.elem<T>(i).addr()` is `(l.addr() + i * size_of<T>()) mod 2^64`. Where
`l.elem<T>(i)` is itself the cell of a `Grant` in scope, it is the sum without the modulus. A `Grant` for
`l` alone doesn't give that.

*Refused still*, as not built: the address of what a pattern finds in an enum; an element or a range of a
parameter in a signature, `xs[1..].ptr()`; a tuple of places lent for a type parameter whose pointer the
signature mentions, which `asm.mem.address` gives an address of its own; `lea` of a variable or of stack
data, whose address the block gets as an input instead; a `Grant` or what its `get` lends as an operand,
since the core has no statement that the lent place is where the pointer points; a static, and the name
of a frame place, as the base of an address; a place read or written as another type than its own, a
range of elements included, except as `core.asm.mem.at` says; and the forms `.post`, `.pre`, `adrp` and
`add_lo12` of aarch64.
