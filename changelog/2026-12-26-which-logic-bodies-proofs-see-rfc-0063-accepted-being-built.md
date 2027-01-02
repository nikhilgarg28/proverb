# Which logic bodies proofs see (RFC 0063, accepted, being built)

2026-12-26

- `open logic fn` lets callers rely on the function's body: proof search reads a call as the body, and `unfold!` opens
  it from anywhere (`logic.fn.open`, `logic.search.bodies`). In a trait, the trait decides it.
- `Index::in_bounds` is open, so `v[i]` is proved from what the container says its bound is, and a write to one index
  keeps the others in bounds (`ops.index.bound`).
