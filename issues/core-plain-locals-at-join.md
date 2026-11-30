# Whether a plain local may differ across a join

- **Kind:** decision
- **Status:** open
- **Rules:** `core.check.join`, `values.open.join`

## Question

Whether a plain local may differ across a join. `core.check.join`
and `values.open.join` require the states of all places to agree. The model
applies this to plain locals too: one branch leaving a `u32` moved-out and
the other leaving it whole is rejected. The text does not say whether plain
places are exempt. They could be, since a moved-out plain place can be
ended either way.

## Where it was found

The Lean model of the core ([lean/LOG.md](../lean/LOG.md), entry 5).

## Log

### 2026-11-30, restructure

Moved here from the list of open questions.
