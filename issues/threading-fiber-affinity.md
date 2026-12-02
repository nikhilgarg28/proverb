# Enforcing a fiber's execution owner and owner lifetime

- **Kind:** decision
- **Status:** open
- **Blocks:** Safe fiber resume after native threads are introduced
- **Rules:** `core.check.enter.token`, `fn.closure.move.needs`, `ops.abort`

## Question

Should fiber resume dynamically check its execution owner, or require a
statically confined execution witness, and what prevents that owner thread
from exiting while a fiber or cleanup obligation remains outstanding?

## Options

1. Transferable inert handles; resume checks a non-reusable thread identity
   and aborts before switching on mismatch. Recommended v1 direction.
   Under the capability proposal this needs &Abort. A fallible try_resume
   is an alternative wrapper contract that returns the unchanged handle.
2. Fiber<t> plus OnThread(t), tied to actual execution. No runtime comparison,
   but a new confinement rule must exclude access through job Needs,
   first-class references, existential packages, and foreign callbacks.

## Boundaries

[RFC 0001](../design/rfcs/0001-threading-storage-and-lifetimes.md) adds a
candidate authoritative Worker root. Each fiber owns a lease against a fresh
owner identity. Creation increments it; retirement returns the lease after
actual completion and cleanup. A fresh ThreadJob entry must return its
Worker with zero outstanding fibers. Moving a handle away or returning it
as Out cannot satisfy this obligation. The root is not a count of locally
visible handles, and its validity must connect it to all outstanding leases.

The same root must return; replacing Worker with an empty one is not enough.
All fiber registrations for the executing thread belong to its exit authority.
Wake handles, queued notifications, and in-flight delivery must either retain
that authority or use an independently live endpoint that closes safely and
rejects retired/reused targets. Zero fibers alone cannot authorize exit while
a late wake can still touch Worker storage.

Off-thread finish, if admitted, preserves a linear receipt until the owner
acknowledges it; the root remains outstanding and its endpoint remains live.
Reject duplicate/wrong-owner acknowledgement and treating body completion
alone as stack retirement. Registration for a foreign thread needs the
same owner-lifetime boundary. Nested helpers may preserve a nonzero count;
zero/zero is a fresh-entry contract, not every Worker method's contract.

A pinned using token cannot be moved into a job, but its borrow may still
reach that job. Pinning alone therefore does not implement option 2.
The runtime check is an explicit exception to a proved-precondition policy;
it is not already entailed by arithmetic's checked mode. Neither option
permits simultaneous or reentrant resume. Completed finish remains governed
by its own result, allocator, and cleanup contracts.

Test wrong owner before switching, thread-ID reuse, borrowed-witness escape,
recursive resume, and absence of Abort for the aborting operation.
Also test a handle parked on another thread when its owner tries to exit,
an unretired handle in the job result, a returned retirement receipt, and
local scheduler teardown under the static-confinement alternative. Neither
affinity policy by itself guarantees progress or drains queued fibers.
Include a delayed wake after the final cleanup receipt, swapped Worker roots,
detached registrations, and fibers registered under another thread's borrowed
Worker. Runtime generation checks do not replace endpoint storage lifetime.

## Log

### 2026-12-01, threading review

Recorded this question separately after reviewing the threading proposal.
No normative rule or trust entry changes here.

### 2026-12-01, storage and owner-lifetime review

Recorded owner-lifetime accounting separately from the resume-owner check.
The previous inert-handle policy lacked the normal thread-exit obligation;
the Worker-root and static-confinement alternatives now both address teardown.

Fresh RFC review added endpoint/wakeup lifetime and same-root restoration to
the required teardown cases; these are not implied by the fiber count alone.
