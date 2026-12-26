# What value should a proved signed-to-unsigned cast expose to proofs?

- **Kind:** decision
- **Status:** closed
- **Closed by:** design/decisions/proved-signed-to-unsigned.md
- **Blocks:** giving signed-to-unsigned conversions in std::convert a direct value guarantee
- **Rules:** `core.check.prim`, `ops.by.prop`

## Question

Given an i32 value x and proofs that 0 <= x and x <= 255, should
`let y = x as u8` establish that the unsigned value of y, embedded in
Int, equals x?

Chapter 13 specifies a fit obligation for this cast. Its list of primitive
result equations leaves this case fresh, as does the Lean checker.
RFC 0003 requires the caller to establish fit. Neither option changes
that obligation or permits an implicit lossy conversion.

* Keep the existing rule. The library can check the range and call
  `truncate` to get the low-bits equation. Relating those bits to the
  original integer requires a separate proof.
* Give the proved cast the natural value of its nonnegative operand.
  This is the recommended choice. Derive fit from nonnegativity and
  the source bound when widening, and from the supplied upper bound
  when narrowing. Specify the equation in chapter 13 and check the same
  proof in Lean and Rust. Keep the low-bits equation for truncation.

## Log

### 2026-12-26, PR #902

The checked integer conversion implementations expose the low-bits
equation for this case. The result rule is independent of whether the
backend eliminates a range test.

### 2026-12-26, owner decision following PR #902

The owner approved the exact natural value. Chapter 13 now makes the
integer value guarantee of RFC 0003 available to proofs for this case.
The fit obligation and the semantics of truncation stay the same.
