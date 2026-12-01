# Whether a plain local may differ across a join

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's C9 decision in the core-semantics review on 2026-12-01
- **Rules:** `core.check.join`, `values.open.join`

## Question

Whether a plain local may differ across a join. `core.check.join`
and `values.open.join` require the states of all places to agree. The model
applies this to plain locals too: one branch leaving a `u32` moved-out and
the other leaving it whole is rejected. The text does not say whether plain
places are exempt. They could be, since a moved-out plain place can be
ended either way.

## Where it was found

The Lean model of the core ([lean/LOG.md](../lean/LOG.md), entry 5).

## Decision

An owned plain local with no outstanding borrow may be whole on one
incoming path and moved out on another. Merge that mismatch as
unavailable: subsequent reads, borrows and by-value uses are rejected
unless the local is initialized again on every reaching path, subject to
the ordinary assignment rules. Ending the unavailable plain local is
allowed. This introduces no runtime availability or drop flags.

The exemption is limited to genuinely plain locals: no permission,
destructor or `!Discard` obligation. A move-only struct of plain fields
may qualify; a struct explicitly declared `!Discard` does not, even if its
fields are all plain or absent. Nonplain and borrowed places retain their
existing state-agreement requirements. This does not weaken C8's separate
accounting for the enclosing linear obligation.

Reconcile the specification, model and compiler at the end of the section
through [core-semantics-reconciliation](core-semantics-reconciliation.md).

## Log

### 2026-11-30, restructure

Moved here from the list of open questions.

### 2026-12-01, owner, core-semantics review (C9)

The owner accepted the narrow relaxation for owned plain locals with no
outstanding borrow, conservatively unavailable after a whole/moved-out
join. Linear values and values needing destruction retain strict state
agreement. Record only now; implementation and validation are deferred.
