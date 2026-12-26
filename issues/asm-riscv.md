# Asm code for RISC-V

- **Kind:** decision
- **Status:** open
- **Blocks:** the build of `foundation::arch::riscv64`
- **Rules:** `asm.arch`, `asm.reg`, `asm.reg.read`, `asm.mem.address`, `asm.label.table`, `asm.exact`,
  `core.asm.form`

## Question

The owner asked for RISC-V next to x86-64 and aarch64. What do the rules of RFC 0121 say for it?

1. **Register names.** The names of the calling convention (`a0`, `t0`, `s1`), or numbers (`x10`)?
   Recommended: the names, which hand-written RISC-V code uses and which disassemblers print.
2. **What every CPU has.** Which instructions ask for no `Has`? Recommended: the base set with multiplication and
   division. The bit instructions of `Zba`, `Zbb` and `Zbs` ask for `Has`.
3. **Alignment.** Some RISC-V systems fault on a load of 8 bytes from an address that is no multiple of 8.
   Recommended: loads and stores ask for a proof of alignment, which a place of type `u64` always has.
4. **What is left out for now.** Recommended: vectors, floats, tables of labels, and the address of a static.

[RFC 0172](../design/rfcs/0172-asm-code-for-risc-v.md) has these rules. The recommendation is to accept.

## Log

- 2026-12-26: opened. The owner agreed to build the instructions from a table "and cover Risc-V as well".
- 2026-12-26: a fresh adversarial review found twelve points. Two were mistakes in the rules: the numbers of the
  registers (`core.asm.form`), and the reach of a jump, which was counted one instruction short. The others were gaps,
  among them alignment and mnemonics that the assembler writes as two instructions. All are answered in the text.
