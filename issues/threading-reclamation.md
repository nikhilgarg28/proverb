# Shared-owner reclamation and group-lifetime graphs

- **Kind:** decision
- **Status:** open
- **Blocks:** Rc/Arc cleanup and optional allocator-backed join/graph APIs
- **Rules:** `mem.alloc.guarantees`, `mem.containers.release`, `values.drop.discharges`, `types.logical.held`, `perm.fields`

## Question

Should final release require an explicitly supplied allocator of the
allocation's identity, store that authority in each owner, or return a
retirement package for deferred cleanup? For graphs, what use case requires
more than a homogeneous owner-borrowed container with inert node IDs?

## Options

1. Explicit allocator identity and capability at release. Recommended
   underlying contract, matching allocation-taking APIs. A unique allocator
   may have to travel to the final releaser.
2. Store usable allocator authority in a cleanup wrapper. Easier automatic
   Drop, but the wrapper must own every capability its cleanup needs.
3. Return a linear retirement package for an authorized reclaimer. Supports
   allocator-local cleanup but adds queues, lifetime, and termination duties.
4. Use Graph<a, T> over an owned homogeneous container as the graph baseline.
   Access uses &Graph or &mut Graph; indices carry no ownership. This needs
   neither Access(d) nor a heterogeneous store. A later GraphGroup<a, d, g>
   with typed pointers is justified only by a separate use case for shared
   access authority across independently retired heterogeneous groups.

## Native completion storage is a separate choice

The first thread API may use runtime-owned stack/result bookkeeping and
Join<J>, with no caller allocator on spawn/join. Its runtime contract must
supply allocation/OS authority and retain each result until collection.
A slot in a stack mapping works only if that mapping remains owned and
accessible through result extraction. Caller-allocated Join<a, J> is another
option; matching-allocator cleanup is required only for that variant.
This policy does not change allocator identity on Rc/Arc or block the
runtime-owned thread variant.

## Group retirement

[threading study](../design/threading.md#homogeneous-graphs-as-the-library-baseline) describes
an ordinary homogeneous container owning all nodes. Copy indices can form
cycles without cyclic ownership. Live accessors borrow the owner; it cannot
be mutated or retired while they live. Runtime draining enumerates nodes,
runs required destructors, and moves linear payloads out for explicit
consumption before empty-container deinit through allocator a.

An unbranded index is relative to the supplied graph. Bounds checks/proofs
provide memory safety, not intended-graph identity. Use an optional fresh
brand or checked runtime identity for that stronger guarantee. Append-only
indices avoid slot reuse until draining; removal/reuse needs generations
or another validity contract. These are library choices, not dependencies
of the native-thread slice. No checked graph implementation is claimed here.

The optional generalized form needs both liveness of g and Access(d); Access
alone does not keep independently retired groups alive. It needs private
membership/type contracts and a runtime enumeration mechanism or a private
bulk-allocation domain. Reset must not free unrelated allocations with the
same AllocId. No such representation is required by the homogeneous form.

Discard allows Drop to consume linear fields and is not a no-cleanup bound.
Bulk-only retirement needs a genuine erased discharge, such as Copy or
Dissolve under its allocator/payload restrictions. Otherwise runtime cleanup
must consume the actual holdings. Returning bytes is not enough.

## Required cases

Wrong allocator identity; two concurrently usable handles with one identity;
a unique arena sent to a child; missing allocator on final release; explicit
completion-storage cleanup. AllocId alone proves neither concurrency safety
nor execution affinity. No ambient allocator is inferred for Drop.

For homogeneous graphs: cyclic IDs, bounds and optional graph-identity checks,
a live accessor at mutation/deinit, undrained linear payloads, and stale IDs
when removal/reuse is offered. Include a Discard wrapper whose Drop consumes
a linear field: freeing its bytes without discharging that cleanup must fail.
The generalized form additionally tests group liveness and private-domain
reclamation without freeing unrelated allocations.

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

### 2026-12-02, scope and library simplification review

Replaced the three-identity/two-borrow graph as the baseline with an ordinary
homogeneous owned container. Kept identity validation, payload draining, and
the distinction from concurrent interior mutation explicit. The generalized
group remains optional and does not gate threads or the simple library.

### 2026-12-02, first-slice review

Distinguished runtime-owned native completion storage from the optional
caller-allocated variant. The first slice need not inherit Rc/Arc allocator
arguments or a general deferred-reclamation design.
