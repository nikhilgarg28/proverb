# Shifts by their mathematical meaning at the source level

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance of RFC 0031; elaboration of `<<`, `>>` and the shift methods to chapter 13 primitive operations
- **Rules:** `ops.int.bits`, `ops.int.shift-methods`, `ops.split`

## Question

The owner decided on 2026-12-09 that shifts have their mathematical
meaning and that `<<` takes the same mode as `+` and `*`. The accepted
text (RFC 0005, T17-T18) says the opposite: shifts need a proof that the
count is below the width, bits are dropped silently, and the shift
methods reduce counts modulo the width. [RFC 0031](../design/rfcs/0031-shift-meaning.md)
rewrites the three rules. These choices are left to the owner:

- **S1. The count's type.** Keep `u32` for every count (recommended:
  the rule is unchanged, and the core accepts any integer anyway), or
  accept any unsigned integer type.
- **S2. Right-shift methods.** `>>` can no longer fail, so
  `checked_shr` is always `Some` and `overflowing_shr`'s flag is always
  `false`. Keep them with that meaning (recommended: code written against
  Rust's names still compiles, and a generic caller can treat shifts
  alike), or remove them.
- **S3. Wrapping right shift.** `wrapping_shr(n)` equals `x >> n`, so a
  count of `W` or more gives `0` or `-1` (recommended: the mathematical
  reading throughout), instead of Rust's `n % W`.

## Log

### 2026-12-09, RFC 0031 PR
Raised by the erasure thread after the owner's decision, which the
runtime IR, the backends and the Lean models already implement
(issues/ir-primitive-modes.md, PR #132).
