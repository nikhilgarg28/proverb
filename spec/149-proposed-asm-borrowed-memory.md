# 149. Proposed: memory behind a borrow in asm code (RFC 0149)

**Every rule in this chapter is proposed by
[RFC 0149](../design/rfcs/0149-memory-behind-a-borrow-in-asm-code.md), a draft. None is accepted or on
main.** [Chapter 121](121-proposed-asm-code.md) says what these operands mean in source, and
[chapter 142](142-proposed-asm-memory-operands.md) how the core writes an operand in the function's own
frame.

## The address of a pointer

r[mem.addr]
`q.addr()`, for a `Ptr` `q`, is its virtual address, a `u64`. It exists in logic, and at run time in the
inputs of an asm block. `q.block_addr()` is the allocation that `q` points into and the byte within it,
a `BlockAddr`, and exists in logic only. A `Loc` has the same `block_addr()`. The two are related by

    q.addr() === (base(q.block_addr().blk) + q.block_addr().off) mod 2^64

where nothing is known of the logic function `base`. So pointers with equal `block_addr` have equal
addresses, and equal addresses say nothing about pointers: an address may be used again after a free, and
the end of one allocation may be the start of another.

## The pointer of a place

r[core.place.ptr]
`asm.mem.address` says which names have an address in source. In the core a statement names the pointer
of a place:

    s ::= .. | let q, h = address p

`q : Ptr<T>` is fresh, with `T` the type of the place `p`, or of its elements for a slice or an array.
`h` proves the conjunction of what is known of the address, where `n` is the size of what `p` holds and
`a` the alignment of its type:

- if a pointer `r` is named for a place that `p` is or is a part of: `q.addr() === r.addr() + k`, where
  `k` adds up the way to `p`, as `core.place.offset` says. Of several, the statement takes the one that
  was named last;
- `0 < q.addr()` and `q.addr() + n + 4096 <= 2^64`;
- `0 < n ==> 4096 <= q.addr() && q.addr() % a === 0`.

For a slice or an array `n` is its length times the size of an element. The last two lines are the facts
that `asm.mem.address` lets `linear` use.

`p` may be read there, or may be given a value there, and the bounds of its indices are proved. An enum's
payload, a tuple of places, a type without bytes that is no slice or array, and a register have no
address. The statement is no use of `p`. The pointer is named for `p` until the scope of `p`'s root ends
or the paths on which it was named join others. What `h` states stays true, since it speaks of numbers.
A write to `p` or through it changes neither. Erasure drops the statement, or, where `q` is used at run
time, computes the address.

r[core.place.offset]
`k` is the sum of

- `Layout.offset` of the field, for a field of a struct or a tuple: the number that the target's layout
  gives, which computes where the layouts of the fields before it are known;
- `i * size_of<T>()`, for the element `i` of a slice or an array of `T`, or a range from `i`.

r[core.place.ptr.param]
A contract may mention `ptr x : Ptr<T>` for a parameter `x` by `&` or `&mut`. Its body starts with
`ptr x` named for `x`. A call passes `&p` or `&mut p` for such an `x`, where a pointer `q` is named for
`p`, and `q` stands for `ptr x` in the contract. Then the call passes the address of `p`. If the
signature does not mention `ptr x`, the callee may get a copy.

r[core.rval.ptr]
The value `ptr q` at run time, for a `q` that is named for a place `p`, is the address of `p`, a `Ptr<T>`
that equals the logical `q`. It stands in the inputs of an asm block only. It is no use of `p` and gives
no permission to it.

## The operand

r[core.asm.mem.at]

    a ::= .. | mem p at t # h | mem &p at t # h | mem &mut p at t # h
    t ::= b | b + i * c | b + n | b + i * c + n

These are the arguments of `core.asm.mem` for a place `p` that need not be in the function's own frame:
its root may be a parameter by `&` or `&mut`, or what an accessor lends, and an index in it may be any
logical term whose bound is proved. `b` and `i` are what two registers of the block hold, each `Set`, `c`
is 1, 2, 4 or 8, and `n` is a constant from -2^31 to 2^31 - 1.

A pointer `q` is named for `p`, and `h : @(t mod 2^64 === q.addr())`, where a negative `n` counts as
`2^64 + n`. What the call needs of `p`, and what it does with it, is as `core.asm.mem` says, and a write
needs `p` to be writable: behind a `&`, it is not.
