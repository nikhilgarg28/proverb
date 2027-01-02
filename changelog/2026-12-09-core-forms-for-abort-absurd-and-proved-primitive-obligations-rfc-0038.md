# Core forms for abort, absurd and proved-primitive obligations ([RFC 0038](../design/rfcs/0038-core-abort-absurd-prim-bounds.md))

2026-12-09

- `abort &k` borrows the root permission `Abort`; `absurd t` ends a path
  with a proof of `False` (`unreachable(p)`, a loop no `break` leaves).
- A proved primitive's proof parameter must have the obligation of
  `ops.by.prop`, which the core computes from the operation and operand
  types (`core.check.prim`).
