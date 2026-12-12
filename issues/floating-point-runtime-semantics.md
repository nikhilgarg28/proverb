# Runtime floating-point arithmetic and its observable bits

- **Kind:** decision
- **Status:** open
- **Blocks:** portable semantics for floating-point arithmetic in the runtime backends
- **Rules:** `types.float.opaque`, `ops.float.bits`, `types.primitive`, `ops.float.exact`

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

### 2026-12-11, RFC 0058

[RFC 0058](../design/rfcs/0058-const-parameters.md) proposes
`ops.float.exact`, by the owner's decision C10 in
[const-parameters](const-parameters.md): `+`, `-`, `*`, `/`, negation
and comparisons on `f32` and `f64` are exactly IEEE 754, rounded to
nearest with ties to even, with subnormals kept, no contraction and no
wider precision, whenever the result is not a NaN. That answers the
rounding, subnormal and contraction parts of this question for those
operations. Which NaN a calculation produces is not answered and stays
open here; a constant expression that would compute one is rejected.

