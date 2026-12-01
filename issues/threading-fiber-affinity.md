# Enforcing a fiber's execution owner

- **Kind:** decision
- **Status:** open
- **Blocks:** Safe fiber resume after native threads are introduced
- **Rules:** `core.check.enter.token`, `fn.closure.move.needs`, `ops.abort`

## Question

Should fiber resume dynamically check its execution owner, or require a
statically confined execution witness?

## Options

1. Transferable inert handles; resume checks a non-reusable thread identity
   and aborts before switching on mismatch. Recommended v1 direction.
   Under the capability proposal this needs &Abort. A fallible try_resume
   is an alternative wrapper contract that returns the unchanged handle.
2. Fiber<t> plus OnThread(t), tied to actual execution. No runtime comparison,
   but a new confinement rule must exclude access through job Needs,
   first-class references, existential packages, and foreign callbacks.

## Boundaries

A pinned using token cannot be moved into a job, but its borrow may still
reach that job. Pinning alone therefore does not implement option 2.
The runtime check is an explicit exception to a proved-precondition policy;
it is not already entailed by arithmetic's checked mode. Neither option
permits simultaneous or reentrant resume. Completed finish remains governed
by its own result, allocator, and cleanup contracts.

Test wrong owner before switching, thread-ID reuse, borrowed-witness escape,
recursive resume, and absence of Abort for the aborting operation.

## Log

### 2026-12-01, threading review

Recorded this question separately after reviewing the threading proposal.
No normative rule or trust entry changes here.
