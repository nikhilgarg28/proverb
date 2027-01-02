# Named allocators (RFC 0139, accepted, not built)

2026-12-25

- `Malloc`, the C library's allocator, replaces `System` and `Global`, and
  needs no import. No item names an allocator for the whole program.
- `Box`, `Vec` and `Arena` always name their allocator.
- A call or variable whose type nothing says is the error `P0334`.
