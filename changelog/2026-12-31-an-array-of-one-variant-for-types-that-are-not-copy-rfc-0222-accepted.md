# An array of one variant, for types that are not `Copy` (RFC 0222, accepted)

2026-12-31

- `[None; N]` and `[Slot::Uninit; N]` are accepted for every element type and every length (`types.array.repeat`), also in a
  static. The core has a form of array value for a repeated variant without fields (`core.check.array.variant`).
- Proof search knows that each element of `[v; N]` is `v`, at an index and a length that are not known
  (`logic.index.list.repeated`).
