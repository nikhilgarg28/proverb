# A value changes type with a proof (RFC 0187, accepted)

2026-12-31

- `reinterpret(x, y)` turns `x` into the target value `y` when a proof says that the bytes of `x` represent `y` and that every permission and duty
  inside stays the same (`reprchange.image`, `reprchange.authority`). `view_as` and `view_mut_with` do it behind a borrow (`reprchange.shared`,
  `reprchange.write`).
- `coerce` and `transmute` keep their names and contracts. The library builds their proofs, and the core only checks them (`reprchange.derived`).
