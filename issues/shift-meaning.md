# Shifts by their mathematical meaning at the source level

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner’s acceptance of RFC 0033 on 2026-12-09, recorded on PR #137
- **Blocks:** acceptance of RFC 0033; elaboration of `<<`, `>>` and the shift methods to chapter 13 primitive operations
- **Rules:** `ops.int.bits`, `ops.int.shift-methods`, `ops.split`, `ops.result-facts`, `logic.runtime-arith`

## Question

The owner decided on 2026-12-09 that shifts have their mathematical
meaning and that `<<` takes the same mode as `+` and `*`. The accepted
text (RFC 0005, T17-T18) says the opposite: shifts need a proof that the
count is below the width, bits are dropped silently, and the shift
methods reduce counts modulo the width. [RFC 0033](../design/rfcs/0033-shift-meaning.md)
rewrites the rules. These choices are left to the owner (that
`wrapping_shr` does not reduce its count follows from the decision):

- **S1. The count's type.** Today every count is `u32`. Rust's
  operators take an amount of any integer type, and only its methods take
  `u32`. Options: (a) keep `u32` everywhere; (b) let `<<` and `>>` take
  any unsigned integer type and keep `u32` for the methods (recommended:
  `x << i` with `i: usize` is common, and every unsigned amount is valid
  under the new meaning); (c) also allow signed amounts, which needs a
  rule for a negative amount (abort, or a proof that it is not negative).
  The core and runtime accept any integer type for the amount, so each
  option is cheap to build.
- **S2. Right-shift methods.** `>>` can no longer fail, so
  `checked_shr` is always `Some` and `overflowing_shr`'s flag is always
  `false`. Keep them with that meaning (recommended: code written against
  Rust's names still compiles, and a generic caller can treat shifts
  alike), or remove them.

## Log

### 2026-12-09, RFC 0033 PR
Raised by the erasure thread after the owner's decision, which the
runtime IR, the backends and the Lean models already implement
(issues/ir-primitive-modes.md, PR #132).

### 2026-12-09, RFC 0033 PR (review)
A fresh review noted that S3 (whether `wrapping_shr` reduces its count)
was not a real choice once a wrapping method reduces its result, so it is
folded into the RFC's text; S1 and S2 remain.

### 2026-12-09, project chat
The first S1 recommendation (keep `u32`) rested on a wrong account of
Rust, whose operators accept an amount of any integer type. The
recommendation is now (b).

### 2026-12-09, accepted

The owner accepted RFC 0033 with S1 (b) and S2 as recommended
(2026-12-09, 05:17 UTC): `<<` and `>>` take an amount of any unsigned
integer type, the shift methods keep `u32`, and `checked_shr` and
`overflowing_shr` stay. Its rules bind; the runtime side is built on
PR #132.
