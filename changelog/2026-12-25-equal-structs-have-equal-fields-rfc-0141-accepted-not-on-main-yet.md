# Equal structs have equal fields (RFC 0141, accepted, not on main yet)

2026-12-25

- From `x === y` for two structs, `_` knows `x.f === y.f` for each field that the
  goal or a fact reads (`logic.hole.fact`). Before, that needed a written proof.
