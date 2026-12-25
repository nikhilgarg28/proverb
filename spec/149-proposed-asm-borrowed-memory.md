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

For a place `p` with the root `x`, `ptr p` is

- `ptr x` for `x` itself;
- the pointer at the offset of the field, for a field of a struct or a tuple;
- the pointer `i` elements further, for the element `i` of an array or a slice, or a range from `i`.

An enum's payload, a place of a type without bytes that is no slice or array, and a local that is a
register have none. At a call, `ptr x` of a parameter that is passed `&p` or `&mut p` is replaced by
`ptr p` in the contract if the callee's signature mentions it. Then the call passes the address of `p`.
If the signature does not mention it, the callee may get a copy.

r[core.place.ptr.facts]
Where a place `p` of a type of `n` bytes and alignment `a` may be read, or may be given a value, these
hold of `x = (ptr p).addr()`: `0 < x`, `x + n + 4096 <= 2^64`, and, if `0 < n`, also `4096 <= x` and
`x % a === 0`. They are the facts that `asm.mem.address` lets `linear` use. For a
slice `n` is its length times the size of an element.

    s ::= .. | let h = address p

`let h = address p` names their conjunction `h`. It checks that `p` may be read, or may be given a value,
at that point, and is no use of `p`. The fact stays when `p` ends, since it speaks of a number. Erasure
drops the statement.

r[core.rval.ptr]
The value `ptr p` at run time is the address of `p`, a `Ptr<T>` that equals the logical `ptr p`. It
stands in the inputs of an asm block only. It is no use of `p` and gives no permission to it.

## The operand

r[core.asm.mem.at]

    a ::= .. | mem p at t # h | mem &p at t # h | mem &mut p at t # h

These are the arguments of `core.asm.mem` for a place `p` that need not be in the function's own frame:
its root may be a parameter by `&` or `&mut`, or what an accessor lends, and an index in it may be any
logical term whose bound is proved. `t` is a sum of a register that is `Set`, at most one other register
times 1, 2, 4 or 8, and a constant. `h : @(t === (ptr p).addr())`. What the call needs of `p`, and what it
does with it, is as `core.asm.mem` says, and a write needs `p` to be writable: behind a `&`, it is not.
