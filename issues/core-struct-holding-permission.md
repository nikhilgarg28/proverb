# No rule builds a struct that holds a permission

- **Kind:** decision
- **Status:** open
- **Rules:** `core.check.put`, `core.check.drop-def`

## Question

No rule builds a struct that holds a permission. A struct literal
takes operands, and a permission place is never an operand
(`core.check.put`). So `Box { p, own }` cannot be written in the core. The
model treats a moved-out struct local as open with every field moved-out,
which generalizes one sentence of `core.check.drop-def`. A value is then
built by assigning its runtime fields, `put`ting its permissions, and
`pack`. The specification should say this, or give the literal a
permission part.

## Where it was found

The Lean model of the core ([lean/LOG.md](../lean/LOG.md), entry 1).

## Log

### 2026-11-30, restructure

Moved here from the list of open questions.
