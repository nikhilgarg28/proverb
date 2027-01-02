# `static mut` for every type (RFC 0128, accepted, being built)

2026-12-25

- `COUNT.acquire()` returns an `Option<StaticCell<T>>`, one linear value that
  reads and writes the storage in place, and `COUNT.release(cell)` takes it back
  ([chapter 128](../spec/128-proposed-static-mut.md)). Before, `acquire` put a
  permission in scope that no program could name.
- The name of a static is a `StaticMut<T>`, so a function can take any by `&`.
- A page is a `static mut` of type `MemBlock` that starts as `MemBlock::UNINIT`,
  and `into_raw` and `from_raw` exchange its cell for a `Fresh` and back.
- An initializer is a constant expression and calls no function (P0330).
- A union may declare `Literal` if every payload has it; RFC 0052 allowed none.
- A program with a static aligned to more than 4096, or one that hands out the
  bytes of an empty `MemBlock`, is not built.
