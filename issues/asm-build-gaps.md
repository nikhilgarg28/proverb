# What the build of asm code leaves open

- **Kind:** task
- **Status:** open
- **Blocks:** all examples of RFCs 0121 and 0130 giving the result they state
- **Rules:** `asm.reg.facts`, `asm.instr.params`, `asm.jump`, `asm.label`

## Goal

Blocks with general registers, labels and jumps run from source, with proofs, through LLVM and
through C. Of the 102 examples in `litmus-packages/asm-code` that are to be accepted, 20 are. Most
others need what is not built: memory operands, parts of registers, vectors, aliases of registers,
`flags` in source, `if cfg!`, label tables and more instructions. This issue is about what is built
and falls short of a rule or an example.

## Required behavior

1. **A constant that does not fit.** `add(&mut rax, 4294967296)` passes every check. The assembler
   then refuses the line, with its own message. The rule is that the contract of `add` asks for
   `imm32(operand!(s))`, and `operand!` is not built.
2. **`by` and a read.** After `let () # (same) = mov(&mut rax, rcx);`,
   `prove!(rax === Set(rcx.get())) by same` is refused, and the same without `by same` is accepted.
   `by` compares the two propositions as written, and does not know that `rcx.get()` is what `rcx`
   was given. Example: `asm-code/instruction-names-its-fact.accept`.
3. **`Set(e)` before the register.** `prove!(Set(1) === rax)` is an error that says to write the
   register first. `asm.reg` says that `Set` alone is always the variant of a register's type.
4. **What an instruction that jumps writes.** `loop_` counts `rcx` down and may jump. A fact about
   `rcx` before it ends on both ways, which is right, and the message for one that is used at the
   label does not name `loop_` as what wrote it.
5. **Messages.** Where a register is not `Set`, RFC 0121 shows a message that names the jump that
   comes in without writing it. The compiler says only that it cannot prove that the register holds a
   value.
6. **Development builds.** Cranelift has no assembler, so a development build and `proverb test`
   refuse a block.

## Verification

The examples named above give the result they state, and `an_asm_block_is_proved_and_runs_as_written`
and `asm_code_jumps_and_loops_as_written` pass in a development build with the default backend.

## Notes for review

The contracts of the jumps on one flag state two implications, `taken ==> p` and `!taken ==> !p`,
where the RFC writes `taken === ..`. That is what a jump's two ways need, and `ja`, `jbe` and `loop_`
have the same form.

## Log

### 2026-12-25, the build of labels
Opened with the state above.
