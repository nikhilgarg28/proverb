# How does a program prove a fact about every index of a short array?

- **Kind:** decision
- **Status:** closed
- **Closed by:** RFC 0256, accepted 2027-01-02
- **Blocks:** the array examples of RFC 0216
- **Rules:** `logic.strategy.unroll`, `logic.strategy.unroll.hint`

## Question

After `a[2].write(7)`, `a[0].write(5)` and `a[1].write(6)`, `_` proves each slot filled, but not that all three are. Who puts the cases together?

## Options

1. **A strategy that the program names, `unroll` (chosen by Nikhil).** `_` stays cheap and predictable.
2. `_` tries each number when nothing else works, up to a length of 64.

[RFC 0256](../design/rfcs/0256-unroll.md) has the rules.

## Log

### 2027-01-02, project thread on `Partible` and partial values

Found in the build of `finish` for arrays (PR 1359). Nikhil asked what the strategy does exactly and for a better name than `each_index`, and then
chose `unroll`: "Yes unroll is a good name - let's go for it".

### 2027-01-02, review of the draft

`a.finish() by unroll` is an error under `ops.by.ops`: `by` follows built-in operations, and a call takes its proof with `#`. The RFC now says
`a.finish() # (prove!(_) by unroll)`. A `by` after calls would be a change of its own.

### 2027-01-02, accepted

Nikhil accepted RFC 0256 with the spelling `a.finish() # (prove!(_) by unroll)` and the two changed examples: "yep go for it" (05:21Z).
