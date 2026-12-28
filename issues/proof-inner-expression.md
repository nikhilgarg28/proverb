# Point at the first failing step inside a proof

- **Kind:** task
- **Status:** open
- **Blocks:** repairing quantified scanner and decoder invariants
- **Rules:** `logic.prove`, `logic.hole`

## Reproducer

In [the scanner proof](https://github.com/nikhilgarg28/proverb/blob/b21f5a35f/crucible/bplus/src/impl.prvb)
forward the result of `prior(j, p, q)` directly in `push` instead of
binding it and searching. P0200 pointed at the enclosing closure.
In the LZ4 decoder, masking the match nibble with 7 instead of 15
produced P0312 at the whole function.

## Done when

For both programs keep the innermost available failing span and show
the expected proposition and actual evidence in source terms. Assert the
text and JSON coordinates, including after a preceding line is inserted.
Keep the enclosing obligation as context. Do not change the verdict.

## Log

### 2026-12-28, PR #952

Found while writing the [five examples](https://github.com/nikhilgarg28/proverb/pull/952) with the driver from `6537054ed`.
