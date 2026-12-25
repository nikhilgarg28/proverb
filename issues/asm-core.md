# Asm blocks in the core

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's choice of A on a decision card, 2026-12-25
- **Blocks:** the core and elaboration steps of the build of RFC 0121
- **Rules:** `asm.exact`, `asm.code`, `asm.reg`

## Question

RFC 0121 says that the core gains asm blocks whose registers are ordinary places of ordinary types.
It does not say how the core writes such a block. Every form below runs the same programs and gives
the same errors in source code. They differ in what the core checker sees, and so in what has to be
trusted.

## C1. How does the core write a block?

**A (recommended). Two statements, `asm x86_64 [rax = x, ..]; s` and `end asm; s`.** The core
already writes the extent of a borrow this way, with `hold` and `release`. The first statement says
which locals are which registers. Between the two, the checker allows calls of functions marked as
instructions of that architecture and statements that run nothing. Outside, it refuses a call of an
instruction. Everything else about registers (whether one holds a value, borrows, what a contract
gives) is what the core already does for locals of a union type. A label is later a `join`, and a
jump a `jump`, between the two.

**B. One statement that contains the block, `asm x86_64 [..] { body }; s`.** The extent is plain from
the form. But a core statement always ends in what comes next, so a body needs a new kind of end, and
each label needs its own.

**C. Nothing new in the core.** The compiler marks which calls form a block, and the step that
removes proofs puts them together. The checker then can't say that nothing else runs between two
instructions, so that promise rests on the compiler alone.

A costs a few cases in the checker and its Lean model. It leaves trusted only the instructions'
contracts and the step from a checked block to machine code, which RFC 0121 already lists.

## Log

- 2026-12-25: opened with the build of asm blocks in the core. The build goes on with A.
- 2026-12-25: the owner chose A, on a decision card.
- 2026-12-25: refined while planning the lowering, within the owner's
  choice. As first written, the start listed registers and the end listed
  nothing, so a flag, or a register that was no input, could carry a value
  across a block's border, which `asm.input`, `asm.reg` and `asm.block`
  rule out. Now `asm A [xs] new [ys]` says which registers are inputs, and
  nothing is known of what the others hold; `end asm [gone]` says which
  registers hold nothing after the block. A flag is never an input and is
  always gone. This is also what the lowering needs: the inputs, outputs
  and changed registers of the block.
- 2026-12-25: the step after the checker is built. A block becomes one
  statement of the runtime IR: its lines of assembler, and per register
  what is loaded before and stored after. The compiler refuses the program
  if anything else would be emitted inside. LLVM and the C compiler run
  it. Two limits for now, both errors: Cranelift has no assembler, and
  `rbp` is the frame pointer of the functions of both other backends.
- 2026-12-25: blocks from source reach the core and run. An input is set by
  ordinary code before the block, a read of a register asks search for the
  proof that it is `Set`, and what is known at the end of the instructions
  is known after the block (`asm.block.facts`). Two changes came out of
  running them:
  - An instruction may copy what a register holds and change that register,
    as `mov(&mut rax, rax)` does (`asm.operand.order`). The core checker
    refused it as an overlap (`core.check.apart`), and a copy made first is
    no instruction. Now the copies an instruction reads take no part in that
    check. `&` and `&mut` arguments still do.
  - The storage of a local that ends in the block, such as a payload's
    alias, ends after the block's one statement.
  Not built yet, each an error that says so: a variable or memory as an
  operand, a register as the block's value, reading a part of a register,
  flags from source.
- 2026-12-25: registers and flags that an instruction takes in `needs` are
  found without being named (`asm.instr.needs`), and `linear` reads what a
  register holds: `r.get()` where `r === Set(e)` is `e` (`asm.reg.facts`).
  `add`, `adc`, `sub`, `sbb`, `cmp`, `test`, `inc`, `dec` and `mul` are in
  `foundation::arch::x86_64`. A 128-bit sum with its carry is proved and
  runs. Three differences from the rules for now:
  - The range of `r.get()` and `num(b) <= 1` are stated by the
    instructions' contracts, not known to `linear` by themselves.
  - An alias of a register (`let a = &mut rax;`) can't be an operand, an
    error that says so: the core allows only the block's own locals there.
  - Flags still have no name in source.
