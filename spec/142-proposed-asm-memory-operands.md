# 142. Proposed: memory operands of asm code in the core (RFC 0142)

**Every rule in this chapter is from
[RFC 0142](../design/rfcs/0142-memory-operands-of-asm-code-in-the-core.md), which the owner accepted on
2026-12-25. It is not implemented on main yet.** [Chapter 121](121-proposed-asm-code.md) says what an operand in memory means in source, and
[chapter 140](140-proposed-asm-core.md) how the core writes asm code. This chapter adds the operands
that are places in the function's own frame: a variable, stack data, a parameter by value, and the
parts of these.

## The arguments

r[core.asm.mem]

```
a ::= .. | mem p | mem &p | mem &mut p        the place p in memory, for an instruction
```

In asm code an argument of an instruction may have one of these three forms. A call of anything else
has none, and neither has a `branch` or a `goto`. For each:

- `p` is an owned local that is not one of the block's registers, or a part of one that is reached
  through fields and through elements at indices written as numbers. So no address is needed to say where it is:
  the compiler knows its offset in the frame.
- The type `T` of `p` is `Copy`, has a size, and is not the type of a register. A local of a
  register's type is that register (`core.asm.syntax`), also in a block that does not list it, and a
  register is not in memory.
- For `mem p` the parameter is by value and its type is `T`. For `mem &p` and `mem &mut p` the
  parameter is a `&Mem<T>` and a `&mut Mem<T>`, where `Mem` is the union that `foundation::arch`
  declares ([asm.operand.memory](121-proposed-asm-code.md)). It is known by its declaration, not by
  its name.

What the call does with `p`:

| Argument | `p` before | The parameter | `p` after |
|---|---|---|---|
| `mem p` | whole at `t`, may be read | is `t` | unchanged |
| `mem &p` | whole at `t`, may be read | is `Set(t)` | unchanged |
| `mem &mut p` | may be written: whole at `t`, or moved-out | before the call is `Set(t)`, or a fresh `Mem<T>` of which nothing is known; after it `final!(d)` is `Set(v)` | whole at `v`, a fresh variable |

So what the contract says of `final!(d)` is said of what the place holds, and a place without a value
has one after the instruction.

`mem p` reads before the instruction writes, so it takes no part in
[core.check.apart](13-core.md), like the copy of a register. `mem &p` and `mem &mut p` take part as `&p` and `&mut p` do.

Two operands of one instruction may both be in memory as far as this rule goes. Most instructions
have no encoding for that, and what refuses it is the instruction's own `no_memory(operand!(s))`
(`asm.operand.form`). Until `operand!` is built, the compiler refuses every instruction that names two.

## Revisions

r[core.asm.mem.code]
In `core.asm.code`, a runtime argument of an instruction may also be a place in memory as
`core.asm.mem` says. These have no form in the core yet, and a program that uses one is refused:

- a place behind a borrow or a permission, in a static, or at an index that is not written as a number,
  a `const` parameter included, which needs an address in registers (`asm.mem.right`);
- a place read or written as another type than its own (`transmute.value`);
- a part of a variable or of stack data that is written while the whole has no value (`asm.stack`);
- the parts of a register, and tables of labels.

r[core.asm.mem.exact]
In `core.asm.exact`, the one statement that a block becomes also lists the places that its
instructions name, each once, with whether one of them writes it. No two of them overlap: a block that
names a place and also a part of it is refused, as not built. In the text of an instruction the
operand is that place at its own address and size, both written out, and the address takes no register
that the block uses. The instruction itself reads or writes it: no copy
of the place is made in asm code. A backend that cannot name the frame of the function from inside a
block may load every listed place before the first instruction, and store those that are written after
the last. One that has to hold a place's address in a register of its own may refuse a block that
leaves it none.
