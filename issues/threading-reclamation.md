# Explicit allocator authority at shared-owner reclamation

- **Kind:** decision
- **Status:** open
- **Blocks:** Rc/Arc and join-storage cleanup APIs
- **Rules:** `mem.alloc.guarantees`, `perm.fields`

## Question

Should final release require an explicitly supplied allocator of the
allocation's identity, store that authority in each owner, or return a
retirement package for deferred cleanup?

## Options

1. Explicit allocator identity and capability at release. Recommended
   underlying contract, matching allocation-taking APIs. A unique allocator
   may have to travel to the final releaser.
2. Store usable allocator authority in a cleanup wrapper. Easier automatic
   Drop, but the wrapper must own every capability its cleanup needs.
3. Return a linear retirement package for an authorized reclaimer. Supports
   allocator-local cleanup but adds queues, lifetime, and termination duties.

## Required cases

Wrong allocator identity; two concurrently usable handles with one identity;
a unique arena sent to a child; missing allocator on final release; explicit
completion-storage cleanup. AllocId alone proves neither concurrency safety
nor execution affinity. No ambient allocator is inferred for Drop.

## Log

### 2026-12-01, threading review

Recorded this question separately after reviewing the threading proposal.
No normative rule or trust entry changes here.
