# Recover the proposition of an applied call guarantee inside a match

- **Kind:** task
- **Status:** open
- **Blocks:** using decoder evidence without restating its full type
- **Rules:** `fn.contract.return`, `logic.match.refine`, `logic.capture`

## Reproducer

In the [LZ4 decoder client](https://github.com/nikhilgarg28/proverb/blob/b21f5a35f/crucible/lz4/DIARY.md#where-the-language-helped-and-got-in-the-way),
bind the quantified guarantee with `#`, match the option and use the
application as an inferred proof inside a proof expression. The observed
P0300 was “a proof of a fact a call returned here”. Giving the guarantee
a typed local before the match worked. Simply binding the proof or
applying a result-independent bound inside an arm passed in isolation.

## Done when

Isolate the smallest failing case at the ApplyProof result lookup in
`from_typed/logic.rs`. Preserve original snapshots and the option arm.
Test that the wrong arm and a later mutated buffer cannot supply the fact.
If the exact pattern already works, keep a positive regression and record
which reduction removed the failure.

## Log

### 2026-12-28, PR #952

Found while writing the [five examples](https://github.com/nikhilgarg28/proverb/pull/952) with the driver from `6537054ed`.
