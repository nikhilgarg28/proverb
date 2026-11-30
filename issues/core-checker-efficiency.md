# The core checker copies its state at every statement

- **Kind:** task
- **Status:** closed
- **Closed by:** the pull request that added `proverb_core::check`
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

### 2026-11-30, the rewrite

The compiler's core checker is `proverb_core::check`, with names as numbers, terms and types stored once, one state changed in place, and functions checked on every core. The checker it replaces is kept as `proverb_core::reference`.

Measured on one machine with two cores (`perf/log.jsonl`):

| Program | Reference | Rewrite, one thread | Rewrite, two threads |
|---|---|---|---|
| 100 functions of about 75 statements | 1.2 million statements a second | 6.5 million | 8.9 million |
| 10,000 such functions | 1.0 million | 4.4 million | 8.2 million |
| 20 functions of about 1,500 statements | 20 thousand | 5.5 million | 8.3 million |
| the same with no local going out of scope | 14 thousand | 2.2 million | 2.8 million |

`cargo xtask diff-core --fuzz 20000`: 50 exported programs and 20,000 random programs, no disagreement between the model, the reference and the rewrite. Weakened one at a time in the rewrite: the join of branches (1 exported program and 394 random programs then disagree), the proof obligation of division (2 and 562), the check on a lent local (3 and 28), dropping facts where branches meet (1 and 56), forgetting a loop's changed locals at its entry (1 and 0, after a program was added to the model: before that, nothing noticed), choosing the first rejected function across threads (a test fails), and two parts of the proof search's bookkeeping (a test fails; the comparison with the model does not notice, since its programs know few facts).

Three things differ from what this issue asked for or what the compile-time record says, each with an issue of its own:

- The state is copied where control divides, with no undo log: [core-state-copied-where-control-divides](core-state-copied-where-control-divides.md).
- Finding a local is a scan of the live locals: [core-lookups-scan-the-live-locals](core-lookups-scan-the-live-locals.md).
- The reference was kept: [two-core-checkers-in-the-compiler](two-core-checkers-in-the-compiler.md).

Found on the way, and not corrected here: [core-continue-to-an-outer-loop](core-continue-to-an-outer-loop.md).
