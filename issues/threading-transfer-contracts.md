# Operation contracts or structural thread-transfer classes

- **Kind:** decision
- **Status:** open
- **Blocks:** The concurrent interpretation of ordinary values and shared borrows
- **Rules:** `values.modes`, `perm.value`, `perm.fields`, `mem.frac`, `mem.cell.owns`, `mem.lend`, `fn.accessor.origin`, `trust.import.state`

## Question

Should thread safety be enforced by operation contracts alone, or by
structural transfer/sharing classes in addition?

[threading study](../design/threading.md#shared-borrows-remain-read-only)
preserves ordinary shared places as read-only while specifying the storage
boundary that the operation-contract approach must maintain.

## Options

1. Operation contracts, with owner checks or an execution-bound witness for
   truly affine operations. Recommended direction: it supports moving an
   exclusive access group and its handles as a unit.
2. Structural classes restricting transfer and shared access. This requires
   transitive checking through fields, permissions, and hidden resources.

## Obligations

Transferring a value preserves its ownership interpretation; this is not
permission to ignore an operation's owner condition. Shared accesses may
run concurrently when their remaining requirements coexist. Every trusted
operation and foreign binding must satisfy both conditions, including
cleanup, caches, lifetime operations, and returned references. Audit the
rules; absence of a class is not evidence that old imports already comply.

Shared-mutable targets must be separate from the borrowed handle's own
bytes. Deposit full storage authority from owned allocation or an exclusive
with_cell/with_raw hold before creating shared handles; no ordinary read
fraction of a changing word may remain. An inline MutexStorage is shared
through handles during that exclusive hold, not by locking &MutexStorage.
The protocol owns full payload authority while free and transfers it to
one guard while locked. Trust-first lock contracts must specify this same
placement and restoration, including all returning failure paths.

Use AccessCell for the proposed access-group handle, avoiding the existing
Cell<T>(addr) lending permission. New trusted primitives must preserve
snapshot stability, fractional agreement, and the ownership of stored values.

The threading study consolidates the contract boundaries without claiming
a complete first native-thread admission RFC. That slice needs exact
spawn/join ownership, startup rollback, publication, chosen storage cleanup,
root/service supply, foreign/static safety, and paired cases. Fibers are not
admitted, so their integration is not a first-slice prerequisite.
Generalized stores, graph groups, and remote fiber ownership do not gate it.

A native-thread admission RFC still needs exact primitive contracts,
proposed spec text, rule/example traceability, and the required review.

## Log

### 2026-12-01, threading review

Recorded this question separately after reviewing the threading proposal.
No normative rule or trust entry changes here.

### 2026-12-01, storage and owner-lifetime review

Linked RFC 0001 and recorded the read-only place and storage-deposit boundary.
Kept the legacy threading record in place under the newly adopted RFC process.

### 2026-12-02, scope and library simplification review

Corrected the preceding log's migration interpretation: threading.md never
existed on main and did not qualify as a preserved legacy proposal. Changed
it to an updated study and identified the missing first-slice deliverable.
No owner decision or normative rule is recorded by this correction.

### 2026-12-02, structural consolidation

Folded the unaccepted RFC 0001 draft into the threading study. Its contents
were contract requirements without proposed rules or registered fixtures;
adding generic read-only/deposit wording would not complete a primitive
contract. This PR now adds no numbered RFC and has no RFC-number collision.
The future native-thread admission RFC remains the deliverable above.

### 2026-12-02, first-slice review

Removed fiber gating and fixed join/storage policy from the native-thread
brief. The study now lists seven recommendations together, leaving owner
decisions open and keeping later synchronization/fiber work separate.
