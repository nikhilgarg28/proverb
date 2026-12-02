# Shared-owner reclamation and group-lifetime graphs

- **Kind:** decision
- **Status:** open
- **Blocks:** Rc/Arc and join-storage cleanup APIs; optional group-lifetime graph storage
- **Rules:** `mem.alloc.guarantees`, `mem.containers.release`, `values.drop.discharges`, `types.logical.held`, `perm.fields`

## Question

Should final release require an explicitly supplied allocator of the
allocation's identity, store that authority in each owner, or return a
retirement package for deferred cleanup? For a graph with one known end,
should a separate group-lifetime handle avoid reference counting entirely?

## Options

1. Explicit allocator identity and capability at release. Recommended
   underlying contract, matching allocation-taking APIs. A unique allocator
   may have to travel to the final releaser.
2. Store usable allocator authority in a cleanup wrapper. Easier automatic
   Drop, but the wrapper must own every capability its cleanup needs.
3. Return a linear retirement package for an authorized reclaimer. Supports
   allocator-local cleanup but adds queues, lifetime, and termination duties.
4. Add a separate GraphGroup<a, d, g> with Copy GroupPtr<g, T> handles and
   explicit whole-group retirement. Recommend considering this for graph
   workloads alongside counted ownership for independent object lifetimes.
   A handle owns no payload fraction; every access borrows the live group
   and Access(d), retaining them through the accessor. Cycles add no handle
   count, but nodes live until group end and every read borrows the group.

## Group retirement

[RFC 0001](../design/rfcs/0001-threading-storage-and-lifetimes.md) separates
this optional runtime allocation/lifetime facility from erased Access(d).
Access alone does not keep a particular group alive. Stale Copy handles
are inert after retirement; address reuse does not recreate the group key.
Private constructors tie each handle's cell identity and type to its group.

A private bulk-allocation domain permits reclamation without traversing an
erased ledger. A runtime registry is another possible storage mechanism;
an arbitrary allocator with neither facility is insufficient. Reset must
not free unrelated allocations with the same AllocId. Discard alone permits
Drop and linear fields; it is not a no-cleanup bound. Bulk-only retirement
needs a genuine erased discharge, such as Copy payloads or Dissolve under
its allocator and payload restrictions. Otherwise runtime enumeration or
typed draining must consume the payload holdings. Allocation and payload
permissions must actually be discharged, not just their bytes returned.

## Required cases

Wrong allocator identity; two concurrently usable handles with one identity;
a unique arena sent to a child; missing allocator on final release; explicit
completion-storage cleanup. AllocId alone proves neither concurrency safety
nor execution affinity. No ambient allocator is inferred for Drop.
For groups: cyclic handles, stale dereference, a live accessor at retirement,
undrained linear payload, wrong allocator/domain, and unrelated live storage.
Include a Discard wrapper with a linear field consumed by Drop: bulk-freeing
its bytes without invoking or otherwise discharging that cleanup must fail.

## Log

### 2026-12-01, threading review

Recorded this question separately after reviewing the threading proposal.
No normative rule or trust entry changes here.

### 2026-12-01, storage and owner-lifetime review

Added group-lifetime Copy handles as an independent graph option. Recorded
their explicit live-group requirement, bulk-domain constraints, and cleanup
costs without recoupling the Access permission to allocation.

Fresh RFC review corrected the proposed Discard shortcut: it can hide linear
fields behind a checked Drop implementation, so payload discharge and bulk
storage reclamation need separate contracts.
