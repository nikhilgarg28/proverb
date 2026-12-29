# Prove completeness of HashMap probes

- **Kind:** task
- **Status:** open
- **Blocks:** inferring logical absence from a fast lookup miss
- **Rules:** `gen.std.map`

## Goal

For every reachable HashMap, prove that two equivalent key models
cannot occupy different dense indices. Every dense entry must be
reachable from its hash through a probe sequence without an intervening
empty slot. The directory filter must never exclude a stored key and
the resident fingerprint must agree with its cached full hash.

Connect the hash to the stored key's logical trace and the table seed.
Use equivalence and the Borrow laws to transfer that fact to a query.
Prove preservation through empty construction, replacement, failed
allocation, directory growth, insertion, moving the final entry, closing
a probe gap and clearing. Include the wrap from the final slot to zero
and the 32-bit layout where some filter bits may be disabled.

## Verification

A generic client should prove the same absence fact from a fast
`get` miss as from `get_checked`. A successful fresh insertion should
prove absence in the old view. Removing a key should prove absence in
the new view. Prove that all other bindings survive both operations.
Reject a variant that forgets the moved entry's link or a home filter bit.
Preserve bounded probing and avoid a dense scan in the fast operations.

## Log

### 2026-12-29, collections spec

The checked projection records exact dense edits and matches positive
observations by key equivalence. The model alone permits repeated keys.
`get_checked` independently checks the dense entries on a miss and
proves universal exclusion. This leaves the directory proof separate
from the cost of ordinary lookup.

### 2026-12-29, public API work

The owner deferred internal proof coverage. Include reservation and
directory growth on an already populated map, mutable value access,
and clearing or detaching storage. Keep the checked entry lookup as an
independent reference until the directory proves the same absence
guarantee. See also [runtime performance](hash-map-performance.md).
