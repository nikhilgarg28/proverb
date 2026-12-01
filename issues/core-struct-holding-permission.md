# No rule builds a struct that holds a permission

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's C5 decision in the core-semantics review on 2026-12-01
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

## Decision

Construct a struct field by field in an initially moved-out place, treated
as open with every field moved out: assign runtime fields, `put` permission
fields, then `pack` the complete struct. Surface struct literals elaborate
to these operations. A separate permission-bearing core constructor is
not needed. The timing of dependent-field type checks remains C6's choice.

Permission transfers and packing are erased bookkeeping. This core
representation must not itself force an extra allocation, aggregate copy
or runtime ownership state. Erasure and lowering should preserve direct
construction into the destination, while preserving evaluation order and
effects. Inspect the lowered IR/C and representative generated code during
the deferred implementation work rather than assume an optimizer will
remove redundant work.

The coordinated work is tracked in
[core-semantics-reconciliation](core-semantics-reconciliation.md).

## Log

### 2026-11-30, restructure

Moved here from the list of open questions.

### 2026-12-01, owner, core-semantics review (C5)

The owner accepted field-by-field construction followed by `pack` and
asked to confirm that it introduces no inherent overhead in lowered C or
native code. Recorded the decision and the requirement to preserve that
efficiency in erasure and lowering. All implementation and validation
remain deferred until the end of the section.
