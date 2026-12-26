# Forms of operands in the core

- **Kind:** decision
- **Status:** open
- **Blocks:** the build of `asm.operand.form`, and of every instruction that lacks a form for a constant or for memory, such as `popcnt` and `mulx`
- **Rules:** `core.asm.form`, `core.asm.form.home`, `asm.operand.form.contract`, `core.asm.form.memory`, `asm.operand.form`

## Question

RFC 0121 has `operand!(s)` in the contract of an instruction. How does the core write it, and how is a
condition on it proved?

[RFC 0169](../design/rfcs/0169-forms-of-operands-in-the-core.md) recommends an entry of the `needs` that a call
fills with the form of its argument, as RFC 0149 does for pointers, and contracts that state such a condition
opened with `unfold!`, so that search needs nothing new. The recommendation is to accept.

## Log

- 2026-12-26: opened, with RFC 0169 as a draft.
- 2026-12-26: a first adversarial review found one unsoundness, an address that need not be the one the
  instruction uses, and gaps in the wording and the examples, which are repaired.
