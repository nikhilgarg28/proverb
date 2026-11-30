# Use after move is not undefined behaviour by itself

- **Kind:** decision
- **Status:** open

## Question

Use after move is not undefined behaviour by itself. By
`core.dyn.steps`, `move` reads cells and changes nothing, so the
interpreter happily reads a moved-out local. That is as specified; the
harm comes later (a second free). It means the dynamic semantics cannot be
used alone to test the move rules, which is why the random tests plant
frees and reads through pointers.

## Where it was found

The Lean model of the core ([lean/LOG.md](../lean/LOG.md), entry 8).

## Log

### 2026-11-30, restructure

Moved here from the list of open questions.
