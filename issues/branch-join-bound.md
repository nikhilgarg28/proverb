# Explain loss of bounds at a control-flow join

- **Kind:** task
- **Status:** closed
- **Closed by:** PR #973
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

### 2026-12-28, PR #973

The common-fact pass compares facts in the vocabulary of the join.
It keeps the same fact on every incoming path. It does not derive a
common consequence by searching each arm. A binding local to an arm
goes out of scope there. Assigning `bounds` on both paths explicitly
checks the same template against two different pairs of current values.

The P0312 diagnostic for `bounds = _;` immediately after a two-sided
`if` or a `match` points back to the choice and suggests moving this
assignment into each continuing arm after the last write. This is advice
about proof placement. The set of facts retained is unchanged.

`explain_a_kept_proof_immediately_after_a_branch` checks the locations
before and after a line shift, the working placement, a broken lower arm
and recovery. The full B+ tree gives the same results. Setting `lo = hi`
fails inside the arm without the placement hint.
