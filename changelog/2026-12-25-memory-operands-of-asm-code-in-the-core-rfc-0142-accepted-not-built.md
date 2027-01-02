# Memory operands of asm code in the core (RFC 0142, accepted, not built)

2026-12-25

- The core writes an instruction's operand in memory as a kind of argument of its own, for places in
  the function's own frame ([chapter 142](../spec/142-proposed-asm-memory-operands.md)). Nothing changes
  in what a source program means.
