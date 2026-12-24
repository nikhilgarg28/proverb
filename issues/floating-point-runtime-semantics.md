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

### 2026-12-12, RFC 0060

Answered by [RFC 0060](../design/rfcs/0060-floats.md) once accepted
(decisions F2 and F3 of [floats](floats.md)): binary32 and binary64
operations round to nearest even, keep subnormals and never contract; an
operation that gives a NaN gives any NaN, chosen when it runs, and a
proof knows only that it is a NaN; `to_bits`, `from_bits`, moves and
negation keep every bit.
