# The invariant on tokens needs a base case

- **Kind:** decision
- **Status:** open
- **Rules:** `perm.invariant`, `perm.resource`

## Question

The invariant on tokens needs a base case. `perm.invariant` says the
join of all tokens at a location is valid. With no tokens the join is
`empty`, and `valid(empty)` is not one of the laws of `Resource`. The model
states the invariant over locations that have at least one token. The
alternative is a fifth law. (It follows from the other four whenever any
valid value exists.)

## Where it was found

The Lean model of the core ([lean/LOG.md](../lean/LOG.md), entry 3).

## Log

### 2026-11-30, restructure

Moved here from the list of open questions.
