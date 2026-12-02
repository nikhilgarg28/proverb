# Native threads

- **Kind:** design
- **Status:** later

## Question

Native threads with explicit ownership handoff, synchronized sharing, and
local-fiber integration. The proposed model separates allocator identity
from erased access authority and uses runtime owner checks for fiber resume.

The [threading study](../design/threading.md) consolidates the background
and current boundary requirements. The first native-thread admission
RFC, with exact proposed rules and registered examples, remains to be written.

Owned spawn/join and read-fraction handoff can proceed independently of the
[erased ledger](threading-erased-ledger.md),
[scope alternatives](threading-scope-exit-condition.md), and
[invariant interpretation](threading-concurrent-admission.md). Their first
admission instead needs the transfer, root-authority, foreign, and static-mut
contracts and the concurrent model/checks. Fibers remain proposed; their
integration belongs to whichever feature is admitted second.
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

### 2026-12-02, scope and library simplification review

Corrected the background record to study status and made the missing
native-thread admission RFC explicit. Local scheduler ownership and simple
homogeneous graphs narrow later work without claiming new confinement rules.

### 2026-12-02, first-slice review

Recorded the minimal first-slice brief and removed the nonexistent fiber
constructor gating dependency. The seven owner recommendations are grouped
in the study; no semantics or implementation schedule is accepted here.
