# Forms of operands in asm code (RFC 0169, accepted, not built)

2026-12-26

- The contract of an instruction can refuse an operand that the CPU can't encode, such as a constant for `mul`. The core
  gets a form for `operand!(s)`, and contracts open such a condition with `unfold!` ([chapter 169](../spec/169-proposed-asm-operand-forms.md)).
