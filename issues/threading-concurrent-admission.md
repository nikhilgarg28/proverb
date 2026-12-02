# The atomic proof step and shared invariant interpretation

- **Kind:** decision
- **Status:** open
- **Blocks:** generic invariant-backed atomic APIs and checked derivations of synchronization
- **Rules:** `perm.rules`, `mem.cell.owns`, `mod.std.trusted`, `logic.fn.kinds`, `logic.fn.opaque`

## Question

What exact language mechanism passes an erased, resource-owning proof step
to a runtime atomic primitive, and what shared-invariant interpretation
makes that operation sound?

The full contract proposal is in [threading](../design/threading.md).

## Proof-step mechanism

Runtime closures and named logic functions do not specify a first-class
logical callback. Compare a statically selected interface proof method
with a dedicated erased-step parameter. Either must define actual-outcome
binding, ownership inputs/outputs, termination, erasure, and prevention of
recursive opening. No standalone logic operation may open an invariant.
Pure duplicable knowledge is a proposition; liveness comes from an owned
handle or scope share and is not implied by knowing the invariant's name.

## Invariant interpretation

The underlying cell-store representation is shared with the
[storage decision](threading-erased-ledger.md), as proposed by
[threading study](../design/threading.md#one-storage-representation-distinct-protocols). This issue
owns the atomic protocol and proof-step mechanism, not a second independent
choice of heterogeneous storage representation. A common store must not
grant an atomic lease by the borrow-only rule used for AccessCell.

Recommend investigating a restricted syntax of resource-owning bodies and
protocol states. Define its interpretation and accepted nesting/recursive
cases before admitting generic shared graphs. Ownership of a type can
itself refer to an invariant, so using that phrase is not a solution to
circularity.

Alternatives include a stratified model with explicit expressiveness limits
or a more general guarded semantic construction. No option is selected as
a proved rule here. Creation, branch-specific atomic transitions, liveness,
and retirement must be specified together; a duplicable invariant name
cannot justify access to reclaimed storage.

## Admission and tests

Before choosing the mechanism, provide one complete worked spinlock with
declarations and signatures, not only prose: invariant body and knowledge,
live storage ownership, CAS, success/failure proof steps, acquire, release,
and retirement. Reject gaining success authority on a failed CAS, a nested
open, a runtime callback, stale-current-value reasoning, and access after
retirement. State the actual syntax/typing extension used by that example.

Choose which primitive contracts are initially assumed and which are proved,
with exact trust-inventory entries. Litmus/model tests support but do not
replace those arguments. No trusted declaration is added by this proposal.

Owned spawn/join does not depend on this decision. Separately assumed lock
and count contracts are an option in [primitive admission](threading-primitive-admission.md).
Root authority, transfer contracts, memory ordering, fiber affinity, leak
capability/payloads, reclamation, and foreign admission have separate issues
linked in the record's decisions table.

## Log

### 2026-12-01, threading proposal

Recorded policy recommendations and semantic admission questions explicitly,
without changing the trust inventory or accepting the full model.

### 2026-12-01, threading review

Narrowed this issue to invariant semantics and its proof-step mechanism.
Separated independently answerable policy choices and recorded the missing
spinlock derivation as a required deliverable, not an implemented facility.

### 2026-12-01, storage and owner-lifetime review

Linked the common representation decision and retained the separate actual-
outcome, non-reentrancy, framing, and retirement obligations for atomics.
