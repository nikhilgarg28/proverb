# How does a program prove a fact about every index of a short array?

- **Kind:** decision
- **Status:** open
- **Blocks:** the array examples of RFC 0216
- **Rules:** `logic.strategy.unroll`, `logic.strategy.unroll.hint`

## Question

After `a[2].write(7)`, `a[0].write(5)` and `a[1].write(6)`, `_` proves each slot filled, but not that all three are. Who puts the cases together?

## Options

1. **A strategy that the program names, `a.finish() by unroll` (chosen by Nikhil).** `_` stays cheap and predictable.
2. `_` tries each number when nothing else works, up to a length of 64.

[RFC 0256](../design/rfcs/0256-unroll.md) has the rules. What is open is the text of the RFC.

## Log

### 2027-01-02, project thread on `Partible` and partial values

Found in the build of `finish` for arrays (PR 1359). Nikhil asked what the strategy does exactly and for a better name than `each_index`, and then
chose `unroll`: "Yes unroll is a good name - let's go for it".
