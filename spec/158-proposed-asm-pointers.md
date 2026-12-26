# 158. Proposed: pointers in memory and in registers (RFC 0158)

**Every rule in this chapter is from
[RFC 0158](../design/rfcs/0158-pointers-in-memory-in-asm-code.md), which the owner accepted on 2026-12-26.
It is not implemented on main yet.**
[Chapter 121](121-proposed-asm-code.md) says what loading a pointer and `rax.ptr(p)` mean in source. This
chapter says how the core writes them. [Chapter 149](149-proposed-asm-borrowed-memory.md) already has the
way from a pointer to a register, `addr q` as an input of a block.

A *pointer type* is `Ptr<T>` or `Option<Ptr<T>>`, and `q.addr()` is the address of a value `q` of one, with
0 for `None` ([mem.addr](149-proposed-asm-borrowed-memory.md)).

## From memory to a register

r[core.asm.mem.ptr]
The place `p` of an operand that is only read may also have a pointer type, on an architecture whose
addresses have 64 bits, where the instruction reads a `u64`. This holds for the operands of
[core.asm.mem](142-proposed-asm-memory-operands.md) and of
[core.asm.mem.at](149-proposed-asm-borrowed-memory.md), and all other conditions are those of these rules.
With `q` what the place holds:

| Argument | The parameter |
|---|---|
| `mem p`, `mem p at t # h` | the `u64` `q.addr()` |
| `mem &p`, `mem &p at t # h` | `Set(q.addr())`, of type `&Mem<u64>` |

The place keeps `q`. The parameter is a number and gives no right to the memory at that address.

`mem &mut p`, with or without an address, is refused for such a place. So is a place of a pointer type for an
instruction that reads another type than `u64`.

## From a register to a pointer

r[core.rval.ptr]

```
rv ::= .. | ptr Q p as q # h        the pointer whose address the register p holds
```

It is a value of the pointer type `Q`, and its content is `q`.

- `p` is what a general register holds, a `u64` `t`, and may be read as for a copy of it.
- `q` is a logical term of the snapshot type of `Q`, and `h : @(t === q.addr())`. It is erased.

The statement stands outside asm code, so a block's register is read after its `end asm`. It changes
nothing. In source it is `r.ptr(q)`, as a value that leaves a block.

No other form of the core gives a pointer for a number. The value gives no right to memory, as no `Ptr`
does.

Many pointers may have one address, and `h` does not say that `q` is the one that was loaded. So a proof
about the result speaks of the `q` that the program named, and of the address alone where it asks which
pointer some other place holds.

## Revisions

r[core.asm.ptr.code]
In `core.asm.code` and `core.asm.mem.code`, a runtime argument may also be as `core.asm.mem.ptr` says. In
[core.asm.exact](140-proposed-asm-core.md) such an argument is the eight bytes of memory at `t`, like any
other operand with an address.

`ptr` emits no instruction of its own except a move. Its result can be used for every access that a right
to `q`'s memory allows, whichever pointer the number came from. The run-time program does not say which
one `q` is, so a backend keeps two promises:

- It hides from its optimizer where the number came from, also for a register that the block only read. A
  plain conversion of the number is not enough: C compilers turn it back into the pointer that the
  number was made from.
- Each step at run time that can make something known of a pointer's address lets the memory it leads to
  *escape*: the optimizer has to expect accesses to it through pointers that it can't trace. These steps are
  `addr q`, a load as in `core.asm.mem.ptr`, and a comparison of pointers.
