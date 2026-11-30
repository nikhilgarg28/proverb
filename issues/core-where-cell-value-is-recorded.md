# Where the value in a cell is recorded

- **Kind:** decision
- **Status:** open

## Question

Where the value in a cell is recorded. For a caller to learn what
`read` returns, the permission has to say what the cell holds. The model
writes it as a second index, `PointsTo(p, v)`, and `read` has a logical
parameter `v` found by matching the permission passed. The specification
has it as state of the permission (`.value`). Both work; the index form
needed no notion of permission state in the checker.

## Where it was found

The Lean model of the core ([lean/LOG.md](../lean/LOG.md), entry 10).

## Log

### 2026-11-30, restructure

Moved here from the list of open questions.
