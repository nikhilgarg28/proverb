# Equal integers have equal snapshots (RFC 0225, accepted)

2026-12-31

- `_` proves `snap!(a) === snap!(b)` where two integers, or two `char`s, are known to be equal as numbers (`types.logical.snapshot.int`,
  `logic.hole.fact`). For a type that declares its own model it still doesn't.
