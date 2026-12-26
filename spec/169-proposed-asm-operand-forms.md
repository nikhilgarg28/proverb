# 169. Proposed: forms of operands in the core (RFC 0169)

**Every rule in this chapter is from
[RFC 0169](../design/rfcs/0169-forms-of-operands-in-the-core.md), which the owner has not accepted yet. It
is not implemented.**
[Chapter 121](121-proposed-asm-code.md) says what `operand!(s)` means in source, and
[chapter 140](140-proposed-asm-core.md) how the core writes asm code. This chapter says how the core
writes the form of an operand, and how `_` proves what an instruction asks of it.

## The form

r[core.asm.form]

```
entry of needs ::= .. | q : Operand = form x        the form of what a call passes for x
```

The `needs` of an instruction, one that jumps included, may have such entries, at most one for each
parameter `x`. The rest of the contract mentions the form as `q`, a logical value. `x` is a runtime
parameter written in parentheses, of one of these types:

- an unsigned integer type, by value;
- the type of a general, vector or mask register, by `&mut`;
- `Mem<T>`, by `&` or `&mut`.

`Operand` is the enum that `foundation::arch` declares, known by its declaration and not by its name:

```
#[derive(Logical)] pub enum Operand { Register(Nat), Memory(Nat), Constant(Nat) }
```

A call gives a term for `q`, and it has to be the same, by conversion, as the form of the argument for `x`:

| Argument | Its form |
|---|---|
| a register of the block, `&mut` of one, a copy of what one holds, or a `part` of one | `Register(n)`, with `n` its number |
| a place in memory without an `at` | `Memory(p.addr())`, for a pointer `p` that is named for the place |
| a place in memory `at t` | `Memory(t mod 2^64)` |
| a constant `c` | `Constant(c)` |

The number of a register is the one that the architecture gives it in the encoding of instructions. On
x86-64 `rax`, `rcx`, `rdx`, `rbx`, `rsp`, `rbp`, `rsi` and `rdi` are 0 to 7. Every register with a number
in its name has that number, on both architectures, and `xmm3` is 3 at every width.

A function that is no instruction has no such entry. The entry is erased.

## Revisions

r[asm.operand.form.eval]
To `asm.operand.form`: a condition of an instruction that names `operand!(s)` is read as a goal in this way.
Each call in it of a logic fn of `foundation::arch` that takes an `Operand` is opened, and a `match` on a
form is its arm for that form. This repeats until neither is left. `_` then proves what remains, as it
does any goal (`logic.hole`). Nothing else is opened. An error names the condition as the instruction
states it.

With the constant 4294967296 for `s`, `imm32(operand!(s))` reads as `4294967296 < 2147483648 ||
18446744071562067968 <= 4294967296`. With a register for `s` it reads as `true`. With a place at `a` for
`m`, `mem_aligned(operand!(m), 16)` reads as `a % 16 === 0`, which the facts in scope have to give.

In asm code `operand!(r)` of a register is the term `Register(n)`, and a goal of the program that names it
is read in the same way.

r[core.asm.form.memory]
In `core.asm.mem`, "Until `operand!` is built, the compiler refuses every instruction that names two" no
longer holds once this chapter is built. An instruction then refuses two operands in memory only by its
own contract.
