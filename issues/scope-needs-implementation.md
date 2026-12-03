# Implement call-scoped Scope Needs

- **Kind:** task
- **Status:** open
- **Blocks:** block timer and allocation-counter prototypes
- **Rules:** `ops.using.needs`, `ops.using.storage`, `perm.tuple`, `core.check.enter`, `core.check.enter.token`

## Goal

Implement the Scope Needs companion of RFC 0006 after the rules are accepted.
This PR changes the specification and paper cases, not executable support.
The owner requested the change separately, without a second RFC.

## Required behavior

Normalize and discharge the associated mutable permission at entry and every
implicit exit. Borrow it only for the call; preserve ordinary receiver holds,
pinned tokens, permission snapshots and exact lookup. Empty Needs=() needs no
argument. Nonempty tuple permissions do not gain mutable decomposition.
Model the explicit enter needs arguments and exit checking first; then update
the compiler checker and frontend. No trust or unsupported-case bypass.

## Verification

Run accepted/rejected cases for missing/shared/consumed authority, nested
reborrows, return/break/continue/?, empty lending and held receivers. Mutate
enter/exit checking to ensure wrong programs fail; compare model/compiler.
Run effectful enter/exit through erasure/backends to detect accidentally
removed calls. The repository artifact checker does not establish these facts.

Then build only BlockTimer and TrackingAllocator counter scopes: runtime
snapshots in stable separately owned storage, real clock/allocator adapters,
post-exit owned reports, nested inclusive deltas and allocation failure/count
semantics. Check held descriptor mutation and a missing permission at exit are
rejected. Broader benchmark harness, hardware counters, profiling and Drop/
cleanup redesign are out of scope.

## Log

### 2026-12-02, owner request

Added the separate Scope Needs spec patch and implementation contract.
No collector implementation, clock trust or runtime observation is claimed.
