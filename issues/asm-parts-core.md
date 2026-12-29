# Parts of registers and addresses as arguments in the core

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's acceptance of RFC 0153 on a decision card, 2026-12-26
- **Blocks:** the build of `asm.operand` for smaller types, and of `lea`
- **Rules:** `core.asm.part`, `core.asm.addr`, `asm.instr.text`, `core.asm.part.code`, `asm.mem.address.number`, `asm.operand`, `asm.reg.read`

## Question

RFC 0140 says that the parts of a register have no form in the core. How does the core write
`rcx.u32()` as an input of an instruction, and the address that `lea` takes?

The owner chose, on a card of 2026-12-26, a new kind of argument, against instructions that take whole
registers only, and against a conversion before the instruction.

[RFC 0153](../design/rfcs/0153-parts-of-registers-and-addresses-as-arguments.md) writes that down as
rules. Are they the ones that were meant? The recommendation is to accept.

## Log

- 2026-12-26: opened, with the owner's choice of the form. RFC 0153 drafted.
- 2026-12-26: a first adversarial review found nothing unsound in the two arguments, and seven gaps in the
  wording and the examples, which are repaired.
- 2026-12-26: the owner accepted the RFC on a decision card.
