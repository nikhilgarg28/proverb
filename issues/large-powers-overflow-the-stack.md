# Compute `pow2` of a large literal without overflowing the stack

- **Kind:** task
- **Status:** open
- **Blocks:** nothing yet: no program or library function needs an exponent above 256
- **Rules:** `logic.hole.linear.facts`

## Goal

A program that writes `pow2(5000)` must be checked, or refused with an
error that names the exponent. Today the compiler aborts:

```
use std::logical::pow2;
fn f() gives(@(pow2(5000) >= 1)) {}
```

The kernel evaluates `pow2` by its recursion on the exponent, a few stack
frames for each unit, so an exponent of a few thousand uses up a worker
thread's stack. Two ways out, neither taken here:

- The kernel computes `pow2` of a numeral directly, as it does `+`, `*`,
  `/` and `%`. That adds one operation to the trusted set, which needs an
  accepted record.
- The kernel counts its depth and gives up with an error past a limit.
  Every deep evaluation then ends in a message, not only this one.

A larger thread stack only moves the exponent at which it happens.

## Verification

The program above is checked or refused, in the driver's tests, with the
default stack size.

## Log

### 2026-12-23, fixing the overflow on a nested loop

Proof search used to compute such powers by itself, for any literal in
scope beside a power of two. It no longer does. What remains is a power
the program writes.
