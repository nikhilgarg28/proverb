# Admitting existing C imports under concurrency

- **Kind:** decision
- **Status:** open
- **Blocks:** Safe native-thread use of foreign bindings
- **Rules:** `trust.import.all-trusted`, `trust.import.state`, `static.mut.acquire`

## Question

What explicit concurrency contract must a foreign import provide before it
is admitted to a threaded program?

## Options

1. Require a declared concurrency policy and its authority/reason for each
   import. Recommend explicit admission rather than treating silence as
   thread safety. Independent calls, serialized state, and owner-thread
   restrictions are different policies.
2. Default unclassified imports to one process-wide exclusive permission,
   with explicit opt-in to concurrent calls. Conservative for shared hidden
   state, but may introduce reentrancy/deadlock costs and cannot alone make
   an owner-thread-only API transferable.
3. Extend the meaning of every existing trusted contract and audit them all
   without a new declaration field. Small surface change, easy omissions.

## Required mechanism and tests

Conflicting functions must share a protection domain; a distinct token per
function is insufficient. Static-result protection lasts through its use,
not just the C call. Include getenv/setenv, localtime, strtok, hidden caches,
callbacks/reentrancy, owner-affine handles, and errno capture before yielding.
The trusted frame covers every thread's storage. A reason string documents
an assumption; it does not perform synchronization.

On acceptance update assumed.c-contracts and trusted.statics in TRUST.md.
Under the capability proposal acquire needs &Globals and still needs atomic
exclusion/publication. Current immutable static restrictions remain intact.

## Log

### 2026-12-01, threading review

Recorded this question separately after reviewing the threading proposal.
No normative rule or trust entry changes here.
