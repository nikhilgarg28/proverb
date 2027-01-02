# Asm code in the core (RFC 0140, accepted, not built)

2026-12-25

- A `match` on a union by `&` or `&mut` tells what the union holds, as a `match` on an enum does
  ([chapter 140](../spec/140-proposed-asm-core.md)). Before, the arm could use the payload and knew
  nothing about the union.
- The core writes an asm block as two statements, and its labels as a group of join points.
