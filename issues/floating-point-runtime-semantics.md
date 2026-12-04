# Runtime floating-point arithmetic and its observable bits

- **Kind:** decision
- **Status:** open
- **Blocks:** portable semantics for floating-point arithmetic in the runtime backends
- **Rules:** `types.float.opaque`, `ops.float.bits`, `types.primitive`

## Question

`to_bits` observes the complete bit pattern of a float after arithmetic.
Which arithmetic results must agree bit for bit across targets and backends,
including which NaN a calculation produces, subnormal handling, rounding,
and whether multiplication followed by addition may be contracted?

One option specifies binary32 and binary64 operations rounded to nearest
with ties to even, preserves subnormals, forbids contraction, and specifies
a canonical arithmetic NaN. Another uses the same rounding and subnormal
rules while permitting a set of NaN payloads or contraction at explicitly
defined sites. In either case, `from_bits` and `to_bits` preserve every input
bit, including signalling NaN payloads.

## Log

### 2026-12-03, floating-point bit conversion implementation

Recorded the arithmetic questions while implementing float literals and bit
conversions.
