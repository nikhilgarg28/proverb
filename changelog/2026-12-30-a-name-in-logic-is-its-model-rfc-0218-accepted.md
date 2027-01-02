# A name in logic is its model (RFC 0218, accepted)

2026-12-30

- In logical code a name is the model of its value in every position, and only `snap!` asks for the snapshot (`logic.capture.written`). The type that a
  parameter or a receiver expects no longer switches it (`logic.fn.signature`).
- A method call finds the model's logic methods too, so `v.len()` works on a `Vec` (`logic.method.lookup`).
- Where a type's snapshot method and its model's method share a name, `x.m()` now calls the model's.
