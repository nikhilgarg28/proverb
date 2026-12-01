# An open struct with plain fields left in it

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's C8 decision in the core-semantics review on 2026-12-01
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

## Decision

An enclosing struct's explicit `!Discard` obligation must be consumed or
transferred independently of the obligations in its fields. Opening the
struct, including automatically for a mutable field borrow, does not
consume that obligation. Ending an unconsumed `!Discard` struct is
rejected even if all remaining fields are plain or the struct has no
fields. Field emptiness alone is not evidence of consumption.

Explicit by-value destructuring, where the fields are visible, consumes
the enclosing struct; its linear fields must then be consumed or
transferred in their own right. Moving or returning the enclosing value
transfers its obligation. After explicit consumption, plain-field cleanup
may be erased bookkeeping. Nonplain fields still require their cleanup,
the enclosing type's `Drop` requirements still apply, and borrowed
structs must still be restored for their owners.

Thus the model's blanket acceptance of an open place whose remaining
fields are plain is not the desired rule. Track the enclosing obligation
explicitly, consistently with C3. The implementation and validation work
is deferred to [core-semantics-reconciliation](core-semantics-reconciliation.md).

## Log

### 2026-11-30, restructure

Moved here from the list of open questions.

### 2026-12-01, owner, core-semantics review (C8)

The owner rejected the proposed unconditional plain-field exception
because it could silently discard a struct explicitly declared
`!Discard`. The owner accepted the stricter rule: the enclosing linear
obligation must be explicitly discharged; plain remaining fields never
discharge it automatically. Opening for mutation and explicit by-value
destructuring must be distinguished. Record now; implement and validate
at the end of the section.
