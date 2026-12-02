# Root authority for a native-thread entry

- **Kind:** decision
- **Status:** open
- **Blocks:** Sharing root capabilities between parent and child threads
- **Rules:** `fn.closure.move.capture`, `fn.closure.move.needs`, `perm.value`

## Question

How may a child obtain Abort, Heap, Host, or Globals while its parent retains
authority? The capability proposal grants roots at main and foreign entries;
ordinary shared borrows cannot be captured by an unscoped job.

## Options

1. A restricted native-thread entry grant. The parent explicitly authorizes
   a subset of roots it can reach; the child obtains that subset only.
   Recommend investigating this for stateless roots. It is a new trusted
   boundary, not an ordinary function that can mint roots.
2. Indexed fractional roots, split and transferred with the job. This adds
   sharing/restoration machinery and changes existing root contract types.
3. Owned transfer only. No new grant rule, but moving Abort or Heap leaves
   the parent without it, and borrowing Host to spawn cannot simultaneously
   move that same owner into the job.

## Scoped use and implementation order

A synchronous closure scope can borrow root authority through Needs for
the full call, without choosing a new child-entry grant. Its lifetime,
concurrent shared-use, and child/result confinement contract still needs
admission. This is a scoped alternative, not a way to keep the borrowed
root in an unscoped job. It does not create exclusive access to shared
allocator/runtime values whose own methods require &mut.

The owned-thread slice includes this decision and the reach theorem if it
promises simultaneous root use by parent and child. Without that promise,
owned rootless work with proved operations, or owned transfer of a root,
is still meaningful. [threading study](../design/threading.md#implementation-dependencies)
makes these dependencies explicit so a closure-scoped implementation may
proceed first without implicitly settling unscoped root grants.

## Admission

Specify the subset request, parent evidence, child grant, startup rollback,
nested spawn, and the reach theorem including foreign entries and later
messages. No operation gains authority merely by running on a new thread.
Test a worker without each root and attempts to authorize an absent root.

Coordinate with [capabilities PR #37](https://github.com/nikhilgarg28/proverb/pull/37);
whichever design is accepted second must use the first's decided boundary.

## Log

### 2026-12-01, threading review

Recorded this question separately after reviewing the threading proposal.
No normative rule or trust entry changes here.

### 2026-12-01, storage and owner-lifetime review

Distinguished shared Needs within a synchronous scope from unscoped root
creation/transfer. Retained explicit root admission for the conventional
unscoped worker API while acknowledging useful rootless owned jobs.
