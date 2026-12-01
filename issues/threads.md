# Native threads

- **Kind:** design
- **Status:** later

## Question

Native threads with explicit ownership handoff, synchronized sharing, and
local-fiber integration. The proposed model separates allocator identity
from erased access authority and uses runtime owner checks for fiber resume.

The full contract proposal is in [threading](../design/threading.md).

Owned spawn/join and read-fraction handoff can proceed independently of the
[erased ledger](threading-erased-ledger.md),
[scope alternatives](threading-scope-exit-condition.md), and
[invariant interpretation](threading-concurrent-admission.md). Their first
admission instead needs the transfer, root-authority, foreign, and static-mut
contracts listed in the proposal, plus the concurrent model and checks.
Threads remain deferred in the normative specification until acceptance.

## Where

`spec/12-deferred.md`

## Log

### 2026-11-30, restructure

Moved here from the list of open questions.

### 2026-12-01, threading proposal

Added the full proposed model and open ledger probes. Recorded unresolved
choices separately; no native-thread or shared-invariant rule is admitted.

### 2026-12-01, threading review

Restored later: writing a proposal does not schedule implementation. The
original question asked for a type-level way to keep a value on its thread
and an atomic static-mut flag. The proposal retains the atomic flag and
offers runtime owner checks instead of a structural transfer marker; a
confined execution witness remains an explicit alternative. Corrected the
claim that all implementation waits on ledger/scope/invariant research.
