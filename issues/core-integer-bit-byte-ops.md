# Integer bit and byte operations in the core and erasure

- **Kind:** decision
- **Status:** open
- **Blocks:** std `count_ones`, `rotate_left`, `to_le_bytes` and the other
  methods of `ops.int.bit-methods`, `ops.int.rotate` and `ops.int.bytes`
  on the new pipeline
- **Rules:** `core.check.prim`, `ops.int.bit-methods`, `ops.int.rotate`,
  `ops.int.bytes`

## Scope

std declares the bit and byte methods with empty bodies, and eight
pipeline programs stop at them. The operations are already rules of
chapter 6, so this is build work under RFC 0003: the core needs a
primitive for each, and erasure and the backends need to run it.

## Decisions taken without the owner (reversible, for review)

B1: the core has two primitive families. `bits` is `count_ones`,
`count_zeros`, `leading_zeros`, `trailing_zeros`, `rotate_left`,
`rotate_right` and `swap_bytes`; `bytes` is `to_le_bytes`, `to_be_bytes`,
`from_le_bytes` and `from_be_bytes`. Each is total, has no mode and no
proof parameter, and takes the shape `core.check.prim` now states. JSON:
`{"bits": {"op": "countOnes"}}`, `{"bytes": {"op": "toLe"}}`.

B2: the IR gains one operation, `count` (`ones`, `leading_zeros`,
`trailing_zeros`) on an unsigned integer, giving `u32`. Every backend has
a native or near-native form (C: portable helpers; Cranelift: `popcnt`,
`clz`, `ctz`; LLVM: `ctpop`, `ctlz`, `cttz`). The rest is expanded by
erasure on the unsigned integer of the same bits, so the backends gain no
other operation: `count_zeros` is `W - count_ones`; a rotation is
`k = n % W`, then `(u << k) | (u >> (W - k))` (shifts are mathematical, so
a shift by `W` gives zero and needs no special case); bytes are shifts and
wrapping conversions to and from `u8`; `swap_bytes` is the bytes reversed.
A signed operand is converted to the unsigned type first and back after.
Alternative: one IR operation per method. Rejected for now because it
multiplies backend work for no measured gain; a backend can still pattern
match the expansion (LLVM already recognises the rotate idiom).

B3: bytes of a 128-bit integer need 128-bit conversions, which every
backend refused, together with 128-bit complement and negation. All three
backends now have them in every mode: C over the `hi`/`lo` words both
128-bit representations share, Cranelift by extending to `I128` and
checking that converting back gives the source, LLVM as before with the
target range written out.

## Gap

The core does not yet state a result's content for these operations: a
call gives a fresh value. std's `gives` contracts over `U_W(x)` need
either prelude definitions with Lean proofs of the rules' facts, or
`count_finite`, which waits on RFC 0031 recursors.

## Log

### 2026-12-09, branch claude/project-thread-ql41c5

Built B1 and B2 in Rust and Lean: `Intrinsic::Bits`/`Bytes` with Lean
`intrinsicOk` and its Rust twin, erasure `bits_value`/`bitsValue`, IR
`Value::Count` in all three backends, 22 accept/reject core cases and 28
run fixtures at 8 to 128 bits, signed and unsigned; 128-bit `not`, `neg`
and conversions in C, Cranelift and LLVM with 15 run fixtures. Agreed with agent 3
(core intrinsics) and agent 5 (std bodies).
