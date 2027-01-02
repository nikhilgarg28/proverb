# A field read straight off a value (RFC 0100, accepted, being built)

2026-12-23

- `f()?.x` and `f().x` read a field of a value no local holds, as
  `let t = f()?; t.x` does (`values.place.fresh`). Before, no rule said what
  they mean and the compiler refused them.
