# Asm code for RISC-V

- **Kind:** decision
- **Status:** open
- **Blocks:** the build of `foundation::arch::riscv64`
- **Rules:** `asm.arch`, `asm.reg`, `asm.reg.read`, `asm.mem.address`, `asm.label.table`, `asm.exact`

## Question

The owner asked for RISC-V next to x86-64 and aarch64. What do the rules of RFC 0121 say for it?

1. **Register names.** The names of the calling convention (`a0`, `t0`, `s1`), or numbers (`x10`)?
   Recommended: the names, which hand-written RISC-V code uses and which disassemblers print.
2. **What every CPU has.** Which instructions ask for no `Has`? Recommended: those of `rv64gc`, which Linux
   distributions for 64-bit RISC-V build for. The bit instructions of `Zba`, `Zbb` and `Zbs` ask for `Has`.
3. **What is left out for now.** Recommended: vectors, floats, tables of labels, and the address of a static.

[RFC 0172](../design/rfcs/0172-asm-code-for-risc-v.md) has these rules. The recommendation is to accept.

## Log

- 2026-12-26: opened. The owner agreed to build the instructions from a table "and cover Risc-V as well".
