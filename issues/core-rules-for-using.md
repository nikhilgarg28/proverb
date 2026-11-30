# The core chapter has no rules for `using`

- **Kind:** decision
- **Status:** open
- **Rules:** `ops.using`

## Question

The core chapter has no rules for `using`. Chapter 6 defines it,
and chapter 13 was not extended. The model adds two statements: `lend`,
which makes a fresh lifetime, binds a reference to a local, puts the token
`Alive(k)` in `L`, and marks the local as lent; and `unlend`, which
consumes the token and releases the local. A lent local can be read if lent
shared and cannot be moved, assigned, borrowed by `&mut`, opened or ended.
The surface `using` is `lend` at the start of its block and `unlend` before
each exit. Chapter 13 needs these as rules, and a content form for "lent
for a lifetime" beside the existing `lent(M)` of parameters.

## Where it was found

The Lean model of the core ([lean/LOG.md](../lean/LOG.md), entry 11).

## Log

### 2026-11-30, restructure

Moved here from the list of open questions.
