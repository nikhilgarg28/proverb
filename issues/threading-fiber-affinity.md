# Enforcing a fiber's execution owner and owner lifetime

- **Kind:** decision
- **Status:** open
- **Blocks:** Future integration of fibers with native threads; not native-thread admission
- **Rules:** `core.check.enter.token`, `ops.using.key`, `fn.closure.move.needs`, `ops.abort`

## Question

Can a scoped local scheduler retain all owning fiber state while exporting
only wake handles? How is confinement enforced through borrowed scheduler
access and whole-owner moves, how does local teardown discharge obligations,
and what checks that resume executes on the actual owner thread?

Fibers are only a proposal in design/async.md, with no constructors in
spec/ or std. Whichever feature is admitted second must define their
interaction. No fiber gate or Worker is required by the first thread slice.

## Options

1. A local scheduler owns stacks, handles, results, and cleanup; remote code
   gets notification handles only. Recommended first integration target.
   The API must prove its confinement/restoration boundary, including Needs
   and first-class references. Ordinary ownership or a pinned token alone
   does not establish thread affinity. The future integration must define
   registration, execution-owner checks, and teardown for whatever fiber
   operations it exposes.
2. Movable inert owning handles plus authoritative owner-lifetime accounting.
   Resume checks its owner; teardown waits for every fiber lease and cleanup
   receipt. Defer this extension until a use case justifies its extra protocol.
3. An execution-bound OnThread(t) witness with structural confinement. This
   can avoid runtime owner checks, but needs a new rule covering borrowed
   access, dependent packages, and foreign callbacks. It is distinct from
   proving only that a scope's shares return before that scope ends.

## Shared boundaries

[threading study](../design/threading.md#fibers-and-shared-io-services) states one
restoration requirement for scopes, inline mutex holds, and local schedulers.
Local teardown must retire each stack and result, restore the same owner,
and cover every registration. Body completion is not stack retirement;
replacing the scheduler with an empty one cannot erase its holdings.
Linearity can witness this through owned protocol state; an authoritative
count is an option, not a new root required for every ThreadJob.

Wake handles, queued notifications, and in-flight delivery must either retain
their scoped endpoint or use an independently live endpoint that closes safely
and rejects retired/reused targets. A generation check does not replace
endpoint storage lifetime. A wake queues notification; it never resumes a
foreign fiber inline. This obligation remains with local owning handles.

Dynamic resume checks use a fresh non-reusable owner identity and abort before
switching on mismatch. Under the capability proposal, this needs &Abort;
a fallible try_resume may instead return the unchanged handle. This runtime
check is an explicit policy choice, not something already implied by checked
arithmetic. Both policies forbid simultaneous and reentrant resume.

## Conditional movable-handle extension

If option 2 is offered, a fresh authoritative Worker root covers all fiber
registrations for that executing thread. Every fiber owns a matching lease.
Moving a handle, completing its body, or storing it elsewhere does not remove
the obligation. Normal teardown requires zero outstanding obligations and
restoration of the same root, not a swapped-in empty Worker. All registrations
must be charged there; another thread's borrowed Worker is not an escape.

Off-thread finish preserves a linear receipt until the owner acknowledges
actual cleanup. The root stays outstanding and the receipt endpoint stays
live until then. Neither a runtime done flag nor a count of locally visible
handles justifies decrementing the root. A fresh entry has a zero/zero
contract; nested helpers may preserve nonzero counts. Foreign registration
needs the same lifetime guarantee. This extension is not part of the base
native-thread job contract.

## Required cases

Local scheduler drain, unfinished cleanup at exit, whole-scheduler movement,
borrowed scheduler access from a child, wrong-thread resume before switching,
thread-ID reuse, recursive resume, and missing Abort. Show how the selected
API prevents foreign ownership, rather than only asserting it. Separately
test notification after scheduler close, in-flight delivery, and reused slots.

For option 2 also test a handle parked remotely during owner exit, an
unretired fiber in Out, wrong/duplicate receipt acknowledgement, detached
registrations, and a swapped owner root. No option proves progress or
freedom from deadlock. The common scope-key nonescape argument remains open
in [scoped retirement](threading-scope-exit-condition.md).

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

### 2026-12-02, scope and library simplification review

Moved movable owning handles and remote cleanup receipts to a conditional
extension. Recommended the smaller local-scheduler/wake-only API target,
while keeping borrowed-path confinement, fiber registration gating, owner
execution checks, teardown, and late-wake lifetime explicit and unresolved.

### 2026-12-02, first-slice review

Verified that fibers remain proposed and absent from spec/std. Removed
fiber gating as a dependency of native-thread admission; retained the
lifetime and execution requirements for whichever proposal lands second.
