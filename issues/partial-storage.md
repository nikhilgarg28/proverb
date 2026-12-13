# Heap storage as a range of slots

- **Kind:** decision
- **Status:** closed
- **Closed by:** owner approval of RFC 0076
- **Rules:** `partial.storage`, `partial.cell`

## Decision

Use Storage and StorageRange behind the public records. Split and append
partition the ordered slot list and the same identity interval. UninitRange
uses repeat(Empty, length) and Range uses map(Full, values). Their wrappers
must reprove the public state equations at restoration. Recheck fungibility
by common-identity agreement rather than assuming a unit snapshot for Uninit.
The charter in the RFC 0061 draft must account for the typed empty state
and the stored holdings. A change of type consumes exclusive authority.
Public init and take use slot access. The allocator still owns its ledger.

## Alternatives

Duplicating the two states as separate primitive families cannot express
a mixed range directly. Using deep companions everywhere couples ordinary
allocation to structural derivation. Fractional retyping conflicts with
agreement on one stored logical type.

## Log

### 2026-12-13

The owner approved the slot-first design with designated companions and
no implicit loss of linear or destruction obligations. The structural
trait is named Partible. See [RFC 0076](../design/rfcs/0076-partial-storage.md).
