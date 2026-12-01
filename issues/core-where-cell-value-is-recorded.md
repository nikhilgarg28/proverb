# Where the value in a cell is recorded

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's C11 decision in the core-semantics review on 2026-12-01

## Question

Where the value in a cell is recorded. For a caller to learn what
`read` returns, the permission has to say what the cell holds. The model
writes it as a second index, `PointsTo(p, v)`, and `read` has a logical
parameter `v` found by matching the permission passed. The specification
has it as state of the permission (`.value`). Both work; the index form
needed no notion of permission state in the checker.

## Where it was found

The Lean model of the core ([lean/LOG.md](../lean/LOG.md), entry 10).

## Decision

Retain the specification's state-based representation of changeable
permission contents, and bring the Lean model and Rust pipeline into
agreement. Stable indices remain in the permission's type; the stored
value is logical state. A write may change `cell.value` through an
exclusive borrow while retaining the type `PointsTo<T>(a, 1)`, with
contracts relating entry state and `final(cell).value`.

Do not make the current stored value an additional public type index as
in the simplified model's `PointsTo(p, v)`. That representation would
require replacing a permission's type on each write and a different
protocol for ordinary borrowed mutation.

The state field alone grants no authority. The permission's underlying
token depends on the state, and valid operations must preserve their
agreement with memory. Coordinate this with C6 and C7: track actual
dependent contents while open, restore the invariant before whole use,
and retain proofs about old state only at their old versions. An old
proof cannot silently establish a fact about new cell contents.

Permission state and proofs are erased. This decision introduces no
runtime bookkeeping in generated C or native code.

Reconcile the specification, model and compiler at the end of the section
through [core-semantics-reconciliation](core-semantics-reconciliation.md).

## Log

### 2026-11-30, restructure

Moved here from the list of open questions.

### 2026-12-01, owner, core-semantics review (C11)

The owner accepted retaining changeable contents as permission state,
with stable type indices, and reconciling the simplified Lean model with
that design. Record only now; implementation and validation are deferred.
