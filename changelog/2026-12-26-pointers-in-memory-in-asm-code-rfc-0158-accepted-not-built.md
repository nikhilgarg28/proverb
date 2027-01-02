# Pointers in memory in asm code (RFC 0158, accepted, not built)

2026-12-26

- The core gets a form for loading a pointer from memory, where the register gets its `addr()`, and for
  `rax.ptr(p)`, which takes a pointer out of a register ([chapter 158](../spec/158-proposed-asm-pointers.md)).
