# Values written by `init` must not contain an empty cell

- **Kind:** decision
- **Status:** open

## Question

Values written by `init` must not contain an empty cell. The proof
that `init` gives `PointsTo` needs it. It holds because an operand is read
from a whole place, but the specification has no stated invariant that a
whole place has no empty cell. It will be needed as a lemma.

## Where it was found

The Lean model of the core ([lean/LOG.md](../lean/LOG.md), entry 7).

## Log

### 2026-11-30, restructure

Moved here from the list of open questions.
