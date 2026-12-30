# 169. Proposed: forms of operands in the core (RFC 0169)

**Every rule in this chapter is from
[RFC 0169](../design/rfcs/0169-forms-of-operands-in-the-core.md), which the owner accepted on
2026-12-26. It is not implemented on main yet.**
[Chapter 121](121-proposed-asm-code.md) says what `operand!(s)` means in source, and
[chapter 140](140-proposed-asm-core.md) how the core writes asm code. This chapter says how the core
writes the form of an operand, and how an instruction states what it asks of one.

## The form

r[core.asm.form]

```
entry of needs ::= .. | q : Operand = form x        the form of what a call passes for x
```

The `needs` of an instruction, one that jumps included, may have such entries, at most one for each
parameter `x`. The rest of the contract mentions the form as `q`, a logical value. `x` is a runtime
parameter written in parentheses, of one of these types (`asm.instr.params`):

- a type that a register can be read as, by value;
- the type of a general, vector or mask register, by value or by `&mut`;
- `Mem<T>`, by `&` or `&mut`.

`Operand` is the enum that `foundation::arch` declares, known by its declaration and not by its name:

```
#[derive(Logical)] pub enum Operand { Register(Nat), Memory(Nat), Constant(Nat) }
```

A call gives a term for `q`, and it has to be the same, by conversion, as the form of the argument for `x`:

| Argument | Its form |
|---|---|
| a register of the block, `&mut` of one, a copy of what one holds, or a `part` of one | `Register(n)`, with `n` its number |
| a place in memory without an `at` | `Memory(q.addr())`, for a pointer `q` that is named for the place |
| a place in memory `at t` | `Memory(t mod 2^64)` |
| a constant expression with the value `c`, which may mention `const` parameters | `Constant(c)` |

For a constant of a type that is no unsigned integer, `c` is the number whose bits, from the lowest, are
those of its bytes in the order of memory. An argument that has no form in the core yet, such as a vector
register read as a value ([core.asm.part.code](153-proposed-asm-parts.md)), is refused as before.

The number of a register is the one that the architecture gives it in the encoding of instructions. On
x86-64 `rax`, `rcx`, `rdx`, `rbx`, `rsp`, `rbp`, `rsi` and `rdi` are 0 to 7. Every register with a number
in its name has that number on x86-64 and on aarch64, and `xmm3` is 3 at every width. On riscv64 `ra` is 1,
`t0` to `t2` are 5 to 7, `s0` and `s1` 8 and 9, `a0` to `a7` 10 to 17, `s2` to `s11` 18 to 27, and `t3` to `t6`
28 to 31. Equal numbers mean one register only within a class.

Elaboration names a pointer for the variable first and then for the place in it, so the alignment of the
whole and the distance between two parts of it are known (`core.place.ptr`).

A function that is no instruction has no such entry. The entry is erased.

r[core.asm.form.home]
An instruction *asks for the address* of `x` if its contract, with `Memory(a)` for the form of `x`, is not
the same by conversion as with `Memory(b)`, for two new variables `a` and `b` and the call's terms for the
rest. At a call of one that asks for it, a place without an `at` that is passed for `x` has a home
([core.place.home](149-proposed-asm-borrowed-memory.md)). So the instruction reaches the variable itself, and not
a copy that a backend made of it for the block. A call that asks for no address gives no home.

## Revisions

r[asm.operand.form.contract]
To `asm.operand.form`: the contract of an instruction states a condition on a form opened, with an
`unfold!` ([logic.unfold.signature](22-logical-unfolding.md)):

```
#[instruction("mul {b}")]
trusted "Intel SDM, MUL" fn mul(b: u64)
    needs(a: &mut Rax, d: &mut Rdx, .., @(unfold!(no_constant(operand!(b)))))
    gives(..);
```

A call knows the form, so what it has to prove is the arm of the `match` for that form
(`logic.hole.goal`): `true`, `false`, a comparison of two numbers, or a fact about an address. With the
constant 4294967296 for `s`, `imm32(operand!(s))` is `4294967296 < 2147483648 || 18446744071562067968 <=
4294967296`. With a place at `a` for `m`, `mem_aligned(operand!(m), 16)` is `a % 16 === 0`, which the facts
in scope have to give. Nothing is opened that no `unfold!` names. The error names the condition without the
`unfold!`, and the operand.

In asm code `operand!(s)` is the term that the table of `core.asm.form` gives for `s`, and an ordinary
logical value, as in `prove!(operand!(r9) === Operand::Register(9))`. Outside `foundation::arch` a proof there
can't open the conditions that `foundation::arch` declares ([logic.unfold.helpers](22-logical-unfolding.md)).

r[core.asm.form.memory]
In `core.asm.mem`, "Until `operand!` is built, the compiler refuses every instruction that names two" no
longer holds once this chapter is built. An instruction then refuses two operands in memory only by its
own contract.
