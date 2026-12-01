# The core chapter has no rules for `using`

- **Kind:** decision
- **Status:** closed
- **Closed by:** the accepted record [design/core-contents.md](../design/core-contents.md)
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

### 2026-12-01, core revision

Decided: the core gets no lending statement and no content state for a
lifetime. A `using` is a hold of its place (`hold`, `release`) and an
`enter` statement, and the token `enter` gives is pinned to the hold until
it is passed to `exit` (`core.check.hold`, `core.check.enter`,
`core.check.enter.token`). Lending is a trusted declaration of the
lifetime library, checked from its signature.
