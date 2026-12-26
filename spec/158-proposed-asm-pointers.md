# 158. Proposed: pointers in memory and in registers (RFC 0158)

**Every rule in this chapter is proposed by
[RFC 0158](../design/rfcs/0158-pointers-in-memory-in-asm-code.md), and none is accepted yet.**
[Chapter 121](121-proposed-asm-code.md) says what loading a pointer and `rax.ptr(p)` mean in source. This
chapter says how the core writes them. [Chapter 149](149-proposed-asm-borrowed-memory.md) already has the
way from a pointer to a register, `addr q` as an input of a block.

A *pointer type* is `Ptr<T>` or `Option<Ptr<T>>`, and `q.addr()` is the address of a value `q` of one, with
0 for `None` ([mem.addr](149-proposed-asm-borrowed-memory.md)).

## From memory to a register

r[core.asm.mem.ptr]
In [core.asm.mem.at](149-proposed-asm-borrowed-memory.md), the place `p` of `mem p at t # h` and of `mem &p
at t # h` may also have a pointer type, on an architecture whose addresses have 64 bits, where the
instruction reads a `u64`. The conditions are those of that rule. With `q` what the place holds:

| Argument | The parameter |
|---|---|
| `mem p at t # h` | the `u64` `q.addr()` |
| `mem &p at t # h` | `Set(q.addr())`, of type `&Mem<u64>` |

The place keeps `q`. The parameter is a number and gives no right to the memory at that address.

`mem &mut p at t # h` is refused for such a place, and so is a place of a pointer type for an instruction
that reads another type than `u64`.

## From a register to a pointer

r[core.rval.ptr]

```
rv ::= .. | ptr Q r as q # h        the pointer that the register r holds the address of
```

It is a value of the pointer type `Q`, and its content is `q`.

- `r` is an owned local whose type is that of a general register with 64 bits. It is known to be `Set`
  and may be read, as for a copy of what it holds, `x`.
- `q` is a logical term of the snapshot type of `Q`, and `h : @(x === q.addr())`.

The statement stands outside asm code, so a block's register is read after its `end asm`. It reads `r` and
changes nothing. `r.ptr(p)` as a value that leaves a block elaborates to it, with `p` for `q`.

No other form of the core gives a pointer for a number. The value gives no right to memory, as no `Ptr`
does.

Many pointers may have one address, and `h` does not say that `q` is the one that was loaded. So a proof
about the result speaks of the `q` that the program named, and of the address alone where it asks which
pointer some other place holds.

## Revisions

r[core.asm.ptr.code]
In `core.asm.code`, a runtime argument may also be as `core.asm.mem.ptr` says. In
[core.asm.exact](140-proposed-asm-core.md) such an argument is the eight bytes of memory at `t`, like any
other operand with an address.

`ptr` emits no instruction of its own except a move. A backend has to treat its result as a pointer into
any memory whose address the program has taken, and may not conclude from how the number was made that
two pointers can't lead to the same memory.
