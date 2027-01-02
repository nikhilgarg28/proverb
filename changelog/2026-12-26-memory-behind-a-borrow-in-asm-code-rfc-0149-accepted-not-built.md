# Memory behind a borrow in asm code (RFC 0149, accepted, not built)

2026-12-26

- `p.addr()` is the virtual address of a pointer, a `u64` (`mem.addr`). The pair of allocation and offset
  that had the name becomes `p.block_addr()`, of type `BlockAddr`.
- An instruction reads and writes memory behind a borrow, as in `rdi.at(8).mem(&n)`, with a proof that
  the address is that of the place ([chapter 149](../spec/149-proposed-asm-borrowed-memory.md)).
