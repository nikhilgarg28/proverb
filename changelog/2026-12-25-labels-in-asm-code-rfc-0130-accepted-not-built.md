# Labels in asm code (RFC 0130, accepted, not built)

2026-12-25

- Asm code has its own rule for the token `'next` (`syntax.asm.label`). RFC 0121 took it
  from RFC 0097, which stays proposed.
- An entry of a label's `needs` may have a name, and may be an erased value that is not a
  proof, such as a permission. It moves on the way into the label (`asm.label.facts`).
- A label that nothing names is reported with a warning. Before, it was an error.
