# Pointers in memory and in registers in the core

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's acceptance of RFC 0158 on a decision card, 2026-12-26
- **Blocks:** the build of loads of pointers, and of `r.ptr(p)`
- **Rules:** `core.asm.mem.ptr`, `core.rval.ptr`, `core.asm.ptr.code`, `asm.reg.read`, `asm.mem.right`

## Question

RFC 0149 refuses a place in memory that is read as another type than its own, except between unsigned
integers. How does asm code read a `bool`, a `char` or a pointer from memory?

The owner decided on 2026-12-26 that `bool` and `char` wait for `transmute` (RFC 0111), whose conversions
they would repeat, and that a pointer gets one rule: the register gets its `addr()`.

[RFC 0158](../design/rfcs/0158-pointers-in-memory-in-asm-code.md) writes that down as rules, with the way back,
`rax.ptr(q)`, which RFC 0121 has in source and the core can't write. Are they the ones that were meant? The
recommendation is to accept.

## Log

- 2026-12-26: opened, with the owner's decision. RFC 0158 drafted.
- 2026-12-26: a first adversarial review found that a backend could lose a write through such a pointer, and
  eight smaller gaps in the wording and the examples. They are repaired.
- 2026-12-26: the owner accepted the RFC on a decision card.
