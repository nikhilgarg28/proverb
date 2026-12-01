# Values written by `init` must not contain an empty cell

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's C10 decision in the core-semantics review on 2026-12-01

## Question

Values written by `init` must not contain an empty cell. The proof
that `init` gives `PointsTo` needs it. It holds because an operand is read
from a whole place, but the specification has no stated invariant that a
whole place has no empty cell. It will be needed as a lemma.

## Where it was found

The Lean model of the core ([lean/LOG.md](../lean/LOG.md), entry 7).

## Decision

State a general well-formedness invariant: every whole value has all the
initialized components required by its type and active variant. Establish
and preserve this invariant across the checking and execution model, so
that operands obtained from whole places supply the initialization
guarantee needed by `init`, calls, returns and other whole-value uses.
Do not add a separate initialization requirement only at `init`.

A partially constructed aggregate with a missing required field remains
open and cannot be passed as a whole value. This does not require padding,
inactive variant storage or memory reached through pointers to be
initialized. A complete vector may own explicitly uninitialized spare
capacity, and a payload-free `Slot::Empty` is a complete value. The
invariant concerns required value components, not every byte of storage.

The compiler establishes the property statically and the Lean model
checks the corresponding reasoning. This decision introduces no runtime
initialization checks or zero-filling.

Reconcile the specification, model and compiler at the end of the section
through [core-semantics-reconciliation](core-semantics-reconciliation.md).

## Log

### 2026-11-30, restructure

Moved here from the list of open questions.

### 2026-12-01, owner, core-semantics review (C10)

The owner accepted the general whole-value initialization invariant,
including the explicit boundaries for padding, inactive variants and
pointed-to storage. Record only now; implementation and validation are
deferred until the section is complete.
