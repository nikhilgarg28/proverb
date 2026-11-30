# `put` into a field checks a type that is not yet fixed

- **Kind:** decision
- **Status:** open
- **Rules:** `core.check.put`

## Question

`put` into a field checks a type that is not yet fixed.
`core.check.put` requires the permission's type to equal the place's type.
For a field, that type mentions sibling fields, which may be unset or may
change before `pack`, and `pack` checks the equality again. The model
checks a field only at `pack`, and a local of permission type at `put`.
The rule should say which is meant.

## Where it was found

The Lean model of the core ([lean/LOG.md](../lean/LOG.md), entry 2).

## Log

### 2026-11-30, restructure

Moved here from the list of open questions.
