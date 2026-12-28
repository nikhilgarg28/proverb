# Explain loss of bounds at a control-flow join

- **Kind:** task
- **Status:** open
- **Blocks:** moving a common proof step out of two branches
- **Rules:** `logic.kept`, `logic.version`

## Reproducer

In [descend](https://github.com/nikhilgarg28/proverb/blob/b21f5a35f/crucible/bplus/src/index.prvb#L18-L37)
move the identical `bounds = _;` out of the two arms to immediately
after the join. The joined form failed with P0312.

## Done when

Pin down which input facts are visible at the join. If a proof has to
be established in each branch, explain that at the join and suggest the
working placement. Keep the negative case where one arm breaks the bound.
No change to implicit case splitting.

## Log

### 2026-12-28, PR #952

Found while writing the [five examples](https://github.com/nikhilgarg28/proverb/pull/952) with the driver from `6537054ed`.
