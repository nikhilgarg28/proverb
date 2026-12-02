# RFC 0001: Threading storage and owner lifetimes

- **Status:** draft
- **Issue:** issues/threading-transfer-contracts.md
- **Supersedes:** none
- **Predecessor:** [threading proposal](../threading.md)

## Summary

Refine the threading proposal in five places: preserve read-only shared
places; distinguish mutex storage from its handles; keep a fiber's owner
thread alive until its obligations return; offer group-lifetime graph
handles as a separate reclamation option; and investigate one typed storage
representation with distinct exclusive-access and atomic protocols.

This draft states library contract requirements and alternatives. It does
not admit threads, a shared-store primitive, or an atomic proof callback.
No accepted language rule changes here. Exact primitive contracts and
paired executable boundary cases remain admission work identified below;
this RFC is not ready for promotion to proposed. The predecessor's path and
status are preserved, and this document carries the substantive revisions.

## Motivation

An inline lock cannot mutate an ordinary shared-borrowed value's lock word.
The storage must first be lent exclusively and its permissions deposited
in a protocol. The following is API sketch syntax, not a checked program:

```proverb
with_mutex(&mut storage, |handle| {
    // handle points to held storage; it is not &storage.
    // Scoped workers receive handles and return every guard/share.
    use_shared_lock(handle);
});
// The storage permission has returned; storage can now move again.
```

A fiber handle sent to another thread creates a different problem. An
owner check can reject foreign resume, but cannot keep the original thread
alive. Its normal exit must require all created fibers to be retired.

A graph whose nodes all live until one explicit group end need not pay a
reference-count update for every handle copy. Copyable pointer handles can
refer to that graph if every dereference separately borrows its live group
and access authority.

## Design

### Shared borrows remain read-only

The proposed contract requirement is that an ordinary & borrow continues
to protect the borrowed place and its value from writes. No library may
turn &value into permission to alter value's own bytes. Existing snapshot
stability, fractional agreement, and mem.cell.owns remain intact.
This includes erased permission fields and the holdings reached through a
shared-borrowed value. Moving a payload out of line does not make it mutable
while an ordinary &Box or its still-owned read authority freezes that payload.

Shared-mutable storage is reached through a pointer handle, with actual
memory authority deposited separately. It originates either from owned
allocated storage or from a place exclusively held by with_cell/with_raw
or an equivalent admitted borrowing API. The original place is inaccessible
for the entire hold; merely copying its address does not establish this.
In particular no ordinary read fraction of a changing lock word or count
may survive its deposit. Immutable payload fractions are separate and may
remain with Rc/Arc handles where the protocol justifies them.

An operation taking &handle may mutate pointed-to storage only under its
separate access or protocol authority. It cannot mutate the handle itself.
An accessor into the target must retain every required borrow for the
result's whole use. A backend may treat the shared-borrowed handle's own
bytes as stable; it may not infer that all memory reachable through its
pointer is frozen independently of the target's permissions.

The proposed keyed cell is named AccessCell<d, T>. It is a handle to such
storage. It is not chapter 9's Cell<T>(addr) lending permission. Its write
contract needs &mut Access(d); read access needs &Access(d). If it is backed
by inline storage, the containing place is held exclusively during sharing.
The exclusive borrow of Access still blocks other group operations while
an exclusive target accessor is live.

These requirements preserve the read-only-place argument in chapter 12.
The deferred-feature list will change when features are admitted; enabling
threads does not by itself weaken ordinary & or mem.frac. Foreign contracts
and newly admitted primitives must respect this same boundary.

### Mutex storage and handles

Distinguish MutexStorage<T>, which can be inline, from a MutexHandle<T> used
by workers. The names are proposed library names, not core-recognized types.

For inline sharing, with_mutex exclusively holds MutexStorage<T>, obtains
its pointer and full storage authority through the lending discipline,
deposits that authority, and hands out protocol handles. It returns only
after all handles, guards, waiters, and in-flight accesses are discharged
and the complete current storage permission is restored. Its returning
paths, including errors, must satisfy that condition. The hold makes the
storage stationary; a shared borrow of the original storage does not.

A heap-backed constructor instead consumes the allocated storage authority
and retains the matching allocator/liveness obligations. The heap and inline
forms may share the access protocol while differing at creation/retirement.

| Protocol state | Where actual authority is |
|---|---|
| Before sharing | Ordinary exclusive owner of lock storage and payload |
| Unlocked | Protocol owns lock-word authority, full payload authority, and retirement obligations |
| Locked | Protocol owns the word and records the unique outstanding guard; guard holds full payload access and its return ticket |
| After unlock | Payload authority and ticket have returned to the protocol |
| Retired | No handle/guard/waiter can access the storage; complete current authority returns to the lender or allocator owner |

An outstanding guard does not leave a second payload permission behind.
The protocol's locked state records an obligation, not a duplicate of the
guard's authority. A handle carries appropriate liveness, not an ordinary
fraction that asserts the changing lock word has a fixed value.

Assuming lock/unlock first must state the same deposit, lease, restoration,
and retirement contracts. A trusted operation cannot conceal a write to
an ordinary shared-borrowed MutexStorage. RwLock has the same boundary,
substituting compatible reader fractions or one writer for the mutex guard.

### Fiber owner lifetime

Execution affinity and owner lifetime are separate obligations. Keep the
candidate where inert handles may travel and resume checks its owner, but
add an authoritative accounting root to each fiber-capable Worker.

The root has a fresh owner identity and cannot be removed or replaced while
the entry's Worker borrow must be restored. Each created fiber contributes
one outstanding obligation identified by both owner and fiber. Sending the
handle, suspending, completing its body, and placing it in a queue do not
erase that obligation. Pending stack cleanup still counts.

For a fresh thread entry, the candidate job contract includes:

```proverb
fn run(self, worker: &mut Worker) -> (out: Out)
    needs(@(worker.live_fibers === 0))
    gives(@(Self::post(snap(self), snap(out))),
          @(final(worker).live_fibers === 0));
```

live_fibers denotes an observation of an authoritative resource, not a
user-writable integer or a count of locally visible handles. Creation and
retirement contracts maintain it. Entering with zero and returning with zero
does not suffice without conservation linking that root to every lease.
Final thread teardown additionally requires restored Worker authority.
The restored root must be the same owner root, not a swapped-in empty
Worker. Every fiber registration for that executing thread must be charged
to its exit authority; creating a detached registration or using another
thread's borrowed Worker cannot evade the obligation.

Finishing on the owner returns the lease exactly once after completion and
cleanup. If a completed fiber can be finished elsewhere, that operation
must preserve a linear retirement receipt until the owner receives and
acknowledges it. The root remains outstanding until then. Receipt delivery
also retains the owner's completion endpoint; it cannot send to reclaimed
worker state. A root can decrease only using the matching returned lease
or receipt, never merely on observing a runtime 'done' flag.

Wake handles, queued notifications, and in-flight wake delivery need their
own lifetime contract. Either they retain the owner's exit authority until
returned/drained, or they use an independently retained endpoint that can
close and safely reject retired targets without touching the old Worker.
The latter needs synchronization of endpoint closure with delivery and a
stale-generation check for reused targets. Zero live_fibers is therefore
necessary but not by itself sufficient: the entry/teardown contract must
also prove the chosen endpoint protocol has made normal exit safe.

Consequently a worker cannot return a live or unretired fiber in its result,
or exit while its handle/receipt is on another thread. Owner checks alone
do not enforce this. Quiescence is a normal-return obligation; process abort
is separate. The protocol does not guarantee that a lost handle returns,
that a remote thread makes progress, or that teardown cannot deadlock.

The same requirement applies to main and to any foreign-thread registration
that enables fibers. A foreign caller must keep its registered thread alive
under the boundary contract. Nested ordinary calls may inherit outstanding
fibers and need a preservation contract; the zero/zero sketch is for a fresh
entry, not every helper taking &mut Worker.

Static confinement of handles remains an alternative. It also needs a
normal-exit obligation for fibers retained in local queues; keeping handles
local does not by itself drain the scheduler. A pinned execution witness
still needs restrictions on borrowed escape, as in the predecessor.

### Group-lifetime graphs without per-handle counts

Offer this as a separate library candidate alongside counted ownership:

- GraphGroup<a, d, g> owns the lifetime/retirement obligation for a fresh g
  and uses a private bulk-allocation domain of allocator identity a.
- GroupPtr<g, T> is Copy, contains a pointer and erased identity, and carries
  no payload fraction or permission to access memory by itself.
- Reading borrows both the matching live group and &Access(d). Writing
  borrows the live group and &mut Access(d). Returned target references keep
  those borrows held, so neither retirement nor conflicting writes can occur.

Representative accessor shapes are:

```proverb
fn group_get<a: AllocId, d: AccessId, g: GroupId, T: ?Discard>(
    group: &GraphGroup<a, d, g>, p: GroupPtr<g, T>
) -> &T needs(&Access(d));

fn group_get_mut<a: AllocId, d: AccessId, g: GroupId, T: ?Discard>(
    group: &GraphGroup<a, d, g>, p: GroupPtr<g, T>
) -> &mut T needs(&mut Access(d));
```

Their private construction/membership contract ties the pointer's cell
identity and T to that group. Access(d) alone does not prove g is still live:
one access group may cover several allocation groups. GroupPtr copies may
remain after retirement as inert data; lacking the live group, they cannot
be dereferenced. Reusing a physical address or allocator does not recreate g.

Explicit retirement consumes the live group, requires no active access,
discharges its actual storage/element authority, and releases only that
group's allocation domain through allocator a. It may not reset unrelated
live allocations sharing the same allocator identity. The payload admission
and retirement strategy must be chosen together. Discard alone is not enough
for cleanup without runtime traversal: values.drop.discharges permits a
Discard wrapper with linear fields whose Drop consumes them, and its Held
may still be linear. Dropping, leaking, and releasing bytes are different
operations.

A bulk-only form must require an actual no-runtime-cleanup discharge, such
as Copy payloads or the existing Dissolve<a> contract where its restrictions
and allocator rules apply. A form accepting arbitrary Discard payloads
needs runtime cleanup enumeration or explicit typed draining. Linear payloads
also require their holdings to be consumed before retirement. Accessors can
remain generic in ?Discard; the creation and retirement contracts enforce
the chosen payload strategy. Bulk release alone cannot satisfy it.

Cycles of GroupPtr do not create outstanding handle obligations. All nodes
live until the explicit group end; this does not collect unreachable nodes
early. No erased list is traversed at runtime. Storage reclamation needs a
bulk domain or a runtime registry able to enumerate allocations; payload
cleanup separately needs the discharge strategy above. A bulk allocator
does not eliminate a required destructor traversal. An arbitrary allocator
plus an erased ledger is not enough to implement bulk retirement.

The costs are retained nodes until group end, a group borrow for every read,
and group-wide exclusion for live mutable accessors. Rc remains appropriate
for trees, bounded sharing, and independent per-object lifetime. The Access
permission remains erased and independent of allocation; GraphGroup is an
optional runtime lifetime/allocation facility, not its replacement.

### One storage representation, distinct protocols

Investigate a common typed deposit/lease/retirement model for AccessCell and
atomic-backed shared ownership. A typed handle retains T and cell identity;
actual cell and payload authority resides in an interpreted store rather
than in a source-level existential collection of arbitrary payload types.

| Operation obligation | Access-controlled protocol | Atomic protocol |
|---|---|---|
| Deposit | Consume exclusive cell authority and establish the access-group membership | Consume exclusive cell authority and establish the invariant state |
| Obtain access | Borrow matching Access shared or exclusive and retain that borrow | Use the actual atomic result to justify the permitted branch transfer |
| Restore | Return the lease before the controlling borrow ends | Restore the closed invariant before the atomic step returns; long guard leases are recorded in its state |
| Retire | End all access, discharge membership and return real authority | Prove no handle, waiter, guard, or step can access it, then return real authority |

This can unify representation without making opening rules interchangeable.
In particular, the atomic case must not expose a standalone logical
withdraw operation. A proof that the word was unlocked earlier cannot grant
the payload, and a failing CAS cannot return the successful branch's lease.
The store's interpretation still must address recursive payloads, nested
ownership, framing, and lifetime. Keeping T at a pointer avoids one source
representation problem; it does not prove the semantic model sound.

Recommend specifying this common representation first while retaining two
protocol derivations and their acceptance criteria. The checked erased
ledger is an alternative implementation or later discharge experiment, not
a prerequisite for owned threads. Track the representation in the existing
ledger issue and atomic opening in its existing issue, with this dependency
explicit rather than duplicating the storage question.

### Implementation dependencies

The owned-thread slice includes the root-authority decision and reach
theorem if it promises that parent and child retain Abort/Heap/Host/Globals.
Without that decision, a closed job can still compute with owned data and
proved operations or receive an owned root at its parent's expense. It
cannot silently acquire the conventional checked-arithmetic/allocation/OS
bundle. A raw pointer to a borrowed root does not solve its lifetime.

A synchronous closure scope may instead supply shared context through
Needs, including root authority, while the outer call holds those borrows.
It needs no child-root grant for that case, but must account for concurrent
borrow use, every child's completion, and result/handle confinement. Only
shared-safe uses of that context are allowed; this does not create an
exclusive borrow of a shared allocator or runtime object.

Thus scoped work can be the first useful library slice without waiting for
new root-grant machinery. The owned and scoped entry designs can progress
independently; neither requires accepting the general shared-store or
atomic-callback model. The root-authority and scope issues retain the choice.

### Boundary examples to register on admission

These are paper acceptance criteria, not executed programs or normative
litmus outcomes. The required primitive interfaces and lifetime encoding
must be fixed before adding decided fixtures; do not use unknown library
names as the intended rejection reason.

| Boundary | Expected acceptance | Expected rejection |
|---|---|---|
| Read-only place | Borrow a pointer handle and mutate its target with separate exclusive authority | Mutate a lock word inside ordinary &MutexStorage |
| Deposit | Transfer full authority from a heap block or an exclusive inline hold | Keep an ordinary read fraction while depositing the changing cell |
| Inline retirement | Return all handles/guards/waiters and restore complete storage | Move or access the original storage during sharing; exit before restoration |
| Fiber exit | Retire every fiber and acknowledge each remote receipt | Return with a fiber in another worker's queue; return an unretired fiber as Out |
| Fiber receipts | Return one matching receipt after actual cleanup | Double acknowledgement, wrong owner/fiber, or decrement on body completion only |
| Worker identity | Restore the same owner root and cover every registration | Swap in an empty Worker; register against another thread's borrowed root |
| Late wake | Retain owner authority or close an independently live endpoint before exit | Deliver a delayed wake into retired Worker state or a reused fiber slot |
| Graph lifetime | Copy cyclic handles, end access, retire the entire private domain | Dereference a stale handle; retire during a live accessor; reset unrelated storage |
| Group payload | Erased discharge under a valid bound, or actual runtime draining | Bulk-free a Discard wrapper whose Drop still owes consumption of a linear field |
| Storage protocols | Shared representation with separate valid lease rules | Logic-only atomic withdrawal, stale observation, or success authority from failed CAS |
| Root borrowing | Scope holds shared Needs until all child use ends | Use that borrowed root from an unscoped job after its lender returns |

## Rules

No normative rules are added or changed by this draft. It preserves
values.modes, mem.frac, mem.cell.owns, mem.lend, and fn.accessor.origin.
It proposes requirements on future library/primitive contracts rather
than declaring those contracts admitted. This is not a process-only RFC.

Before promotion, the selected interfaces and their proposed spec text must
be supplied with rule IDs and registered acceptance/rejection fixtures for
the boundaries above. The traceability table is therefore intentionally
not yet populated. No passing repository check should be read as completion
of that semantic work or permission to implement an unaccepted primitive.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Separate storage from handles; AccessCell avoids the existing Cell permission name; Copy graph handles carry no authority |
| Contracts, logic and proofs | Same-root fiber-count conservation plus endpoint teardown; group access requires liveness; atomic opening still needs a mechanism |
| Ownership and permissions | Deposit consumes actual authority; no concurrent ordinary fraction of changing cells; immutable payload fractions remain valid |
| Erasure and runtime behavior | Access and accounting may erase; inline holds and real synchronization still constrain generated code; graph bulk storage is runtime |
| Modules, compilation and caching | Root/lease fields are private; public observations and contract facts must suffice across modules without unfolding opaque logic bodies |
| C interoperability | Foreign thread registration carries owner-lifetime obligations; imported operations cannot mutate ordinary shared-held storage |
| Diagnostics | Report missing fiber/receipt, active group accessor, or unreturned inline permission at the user's exit or call |
| Trust model and Lean model | No new trust entry here; a typed store requires one representation model and distinct protocol/lifetime arguments |

## Alternatives

Keep only the erased heterogeneous ledger; it avoids a new storage rule if
expressible, but arbitrary type hiding and recursive ownership remain open.
Use separate typed stores; simpler local interfaces at the cost of duplicated
representation obligations. Unifying all access through an unrestricted
withdraw primitive is excluded because it would bypass atomicity.

Keep fibers' handles local by a static confinement rule instead of movable
handles plus owner accounting. This still needs orderly local teardown.
Keep only counted graph ownership; this avoids a bulk-storage API but does
not provide cheap copyable handles for a graph with one known lifetime.
Keep child roots transfer-only; useful but narrower than shared root use.

## Prior art

The immediate basis is Proverb's accepted exclusive lending, fractional
memory, accessor-origin, and move-closure Needs rules, plus the unaccepted
threading, capability, and scope proposals linked from the predecessor.
No result about a different language is treated as a proof of these rules.

## Unresolved questions

| Decision | What it blocks |
|---|---|
| [Transfer/read-only storage](../../issues/threading-transfer-contracts.md) | Exact storage-to-handle API and concurrent interpretation |
| [Typed representation](../../issues/threading-erased-ledger.md) | Deposit/lease/retirement model, checked ledger alternative, recursive payloads |
| [Atomic proof step](../../issues/threading-concurrent-admission.md) | Atomic opening mechanism and complete spinlock derivation |
| [Fiber affinity and owner lifetime](../../issues/threading-fiber-affinity.md) | Handle policy, authoritative worker root, cleanup receipt and exit contracts |
| [Reclamation](../../issues/threading-reclamation.md) | Optional GraphGroup API, private bulk domain, and payload discharge/drain strategy |
| [Leak-mode payloads](../../issues/threading-leak-payloads.md) | No false inference from Discard to permission to skip Drop or abandon linear holdings |
| [Worker roots](../../issues/threading-root-authority.md) | Unscoped simultaneous root use by parent and child |
| [Scoped work](../../issues/threading-scope-exit-condition.md) | Closure-held Needs and structured completion/confinement |
| [Primitive admission](../../issues/threading-primitive-admission.md) | Which concrete synchronization/storage contracts may initially be assumed |

Validation for this revision is repository structure/link checking and a
fresh adversarial review. Existing ledger probes retain their recorded
compiler limitations; these paper contracts have no compiler, runtime, or
Lean validation. Keep draft status until the selected spec text, fixtures,
and unresolved mechanism requirements are ready for an owner decision.
