# What discharges the fit obligation of an ordinary left shift?

- **Kind:** decision
- **Status:** open
- **Blocks:** one arithmetic contract across the two compiler paths
- **Rules:** `ops.int.bits`, `ops.int.shift-methods`, `ops.no-test`, `ops.checked.elide`

## Question

Should the caller prove that the exact product fits, or may the operator
insert a test and abort? Chapter 6 describes checked multiplication for
left shift. Chapter 18 rules out implicit tests and lists operators that
require a proof, without naming left shift explicitly. The older Core
has examples with truncation. A bound on the count alone is insufficient
for an exact shift.

I recommend making the exact product a proof obligation, as in the
Chapter 13 intrinsic. This accepts `0u8 << 100u32` and rejects
`128u8 << 1u32`. For a runtime decision, use a named checked or
assurance operation. If implicit tests remain, specify the Abort argument,
its effect on signatures and which cases can elide the check.

Right shift needs no fit obligation. At and above the width, an unsigned
or nonnegative value gives zero and a negative signed value gives minus
one. A count of `4294967296u64` must reach the width comparison before
any narrowing. Operators accept any unsigned count. The named shift
methods take a u32.

## Log

### 2026-12-13, PR #225

The shared typer had imposed the method count type on operators too.
Correcting operand typing is independent of the left shift policy.
