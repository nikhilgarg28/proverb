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
a `BlockAddr`, and exists in logic only. The two are related by

    q.addr() === (base(q.block_addr().blk) + q.block_addr().off) mod 2^64

where nothing is known of the logic function `base`. So pointers with equal `block_addr` have equal
addresses, and equal addresses say nothing about pointers: an address may be used again after a free, and
the end of one allocation may be the start of another.

## The pointer of a place

r[core.place.ptr]
`asm.mem.address` says which names have an address in source. In the core each of them is a logical
variable `ptr x : Ptr<T>`, declared with the local, the parameter by `&` or `&mut`, or the place `x` that
an accessor lends, and of which nothing is known. For a slice or an array `T` is the element's type. It
goes with the name, as `final x` does, and a write to `x` leaves it as it is. The core declares it only
where the function's signature or body mentions it, so a function without addresses has no more variables
than before.

A parameter whose type is a tuple may be places that lie apart. It has one variable for each component,
`ptr x.0`, and so on inwards, and none for the whole.

An enum's payload, a value of a type without bytes, and a local that is a register have none.

At a call, `ptr x` of a parameter that is passed `&p at q` or `&mut p at q` is replaced by `q` in the
contract, where `q` was named for `p` as below. This form is needed if the callee's signature mentions
the pointer. Then the call passes the address of `p`. Otherwise the callee may get a copy.

r[core.place.ptr.part]

    s ::= .. | let q, h = address p

The statement names the pointer of the place `p`, `q : Ptr<T>`, and what is known of its address,
`h : @(..)`. With `x` the root of `p`, and `n` and `a` the size and the alignment of the type of `p`, `h`
is the conjunction of

- `q === ptr x`, if `p` is `x` itself;
- `q.addr() === (ptr x).addr() + k`, where `k` adds up the way from `x` to `p`: the offset of a field of
  a struct or a tuple, and `i * size_of<T>()` for the element `i`, or a range from `i`, of a slice or an
  array of `T`. The offset of a field is `offset_of!` where that is defined, and otherwise an opaque
  constant of the type and the field, of which only `k + m <= size` and `k % b === 0` are known, for a
  field of `m` bytes with the alignment `b`;
- `0 < q.addr()` and `q.addr() + n + 4096 <= 2^64`;
- `0 < n ==> 4096 <= q.addr() && q.addr() % a === 0`.

For a slice or an array `n` is its length times the size of an element. The last two lines are the facts
that `asm.mem.address` lets `linear` use, and the compiler writes the statement where one is needed.

`p` may be read there, or may be given a value there, and the bounds of its indices are proved. The
statement is no use of `p`. What it states stays true when `p` ends, since it speaks of numbers. Two
statements for one place name two pointers with equal addresses. Erasure drops the statement, or, where
`q` is used at run time, computes the address.

r[core.rval.ptr]
The value `ptr q` at run time, for a `q` that `address p` named, is the address of `p`, a `Ptr<T>` that
equals the logical `q`. It stands in the inputs of an asm block only. It is no use of `p` and gives no
permission to it.

## The operand

r[core.asm.mem.at]

    a ::= .. | mem p at t # h | mem &p at t # h | mem &mut p at t # h

These are the arguments of `core.asm.mem` for a place `p` that need not be in the function's own frame:
its root may be a parameter by `&` or `&mut`, or what an accessor lends, and an index in it may be any
logical term whose bound is proved. `t` is a sum of a register that is `Set`, at most one other register
times 1, 2, 4 or 8, and a constant. `h : @(t === q.addr())` for a `q` that `address p` named with
the same root, path and index terms. What the call needs of `p`, and what it
does with it, is as `core.asm.mem` says, and a write needs `p` to be writable: behind a `&`, it is not.
