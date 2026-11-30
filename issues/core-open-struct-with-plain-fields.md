# An open struct with plain fields left in it

- **Kind:** decision
- **Status:** open
- **Rules:** `core.check.end`, `core.check.return`, `core.check.drop-def`

## Question

An open struct with plain fields left in it. `core.check.end` and
`core.check.return` need a local to be moved-out or of plain type, and
`core.check.drop-def` adds that an open place with every field moved-out is
moved-out. A function that takes a struct apart, moves out the fields that
matter and leaves a `u32` field in place is then rejected: the struct's
type is not plain and one field is still whole. The model accepts an open
place whose every field is moved-out or of plain type. The specification
should say this.

## Where it was found

The Lean model of the core ([lean/LOG.md](../lean/LOG.md), entry 9).

## Log

### 2026-11-30, restructure

Moved here from the list of open questions.
