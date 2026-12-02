# Operation contracts or structural thread-transfer classes

- **Kind:** decision
- **Status:** open
- **Blocks:** The concurrent interpretation of ordinary values and shared borrows
- **Rules:** `values.modes`, `perm.value`, `perm.fields`, `mem.frac`, `mem.cell.owns`, `mem.lend`, `fn.accessor.origin`, `trust.import.state`

## Question

Should thread safety be enforced by operation contracts alone, or by
structural transfer/sharing classes in addition?

[Draft RFC 0001](../design/rfcs/0001-threading-storage-and-lifetimes.md)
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

The RFC remains draft until its selected primitive contracts have exact
proposed spec text, rule/example traceability, and the required review.

## Log

### 2026-12-01, threading review

Recorded this question separately after reviewing the threading proposal.
No normative rule or trust entry changes here.

### 2026-12-01, storage and owner-lifetime review

Linked RFC 0001 and recorded the read-only place and storage-deposit boundary.
Kept the legacy threading record in place under the newly adopted RFC process.
