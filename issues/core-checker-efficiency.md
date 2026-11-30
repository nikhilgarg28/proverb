# The core checker copies its state at every statement

- **Kind:** task
- **Status:** open
- **Blocks:** M2 onward: later stages should not be written in the image of the present one

## Goal

The compiler's core checker was written to mirror the Lean model function for function, and passes its state by value. Rewrite it with interned terms and types, state changed in place with an undo log, and functions checked in parallel.

## Required behavior

- `cargo xtask diff-core` still reports no disagreement, on the exported programs and on random programs.
- Checking a program's functions uses every core.
- The compile-time log shows the before and after.

## Verification

The comparison with the model is the test that the rewrite means the same. Weakened rules must still be detected.

## Log

### 2026-11-30, conversation with the owner

Raised by the owner.

### 2026-11-30, the compile-time record accepted

The owner accepted decisions T1 to T5 of [design/performance.md](../design/performance.md). This task is to be done before milestone M1.
