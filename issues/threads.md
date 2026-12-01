# Native threads

- **Kind:** design
- **Status:** open

## Question

Native threads with explicit ownership handoff, synchronized sharing, and
local-fiber integration. The proposed model separates allocator identity
from erased access authority and uses runtime owner checks for fiber resume.

The full contract proposal is in [threading](../design/threading.md).

Implementation is blocked on the [erased ledger](threading-erased-ledger.md),
[scope exit contract](threading-scope-exit-condition.md), and
[concurrent admission](threading-concurrent-admission.md). The proposal
includes library contracts, implementation order, and acceptance checks.
Threads remain deferred in the normative specification until acceptance.

## Where

`spec/12-deferred.md`

## Log

### 2026-11-30, restructure

Moved here from the list of open questions.

### 2026-12-01, threading proposal

Added the full proposed model and open ledger probes. Recorded unresolved
choices separately; no native-thread or shared-invariant rule is admitted.
