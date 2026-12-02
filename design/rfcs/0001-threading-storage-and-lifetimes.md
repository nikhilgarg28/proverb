# RFC 0001: Threading storage and owner lifetimes

- **Status:** draft
- **Issue:** issues/threading-transfer-contracts.md
- **Supersedes:** none
- **Background:** [threading study](../threading.md)

## Summary

Specify the boundaries that later threading slices must preserve: read-only
shared places, explicit deposit of shared-mutable storage, retirement before
lenders or owners end, and distinct exclusive-access and atomic protocols.
Recommend local scheduler ownership of fiber stacks and transferable wake
handles. Homogeneous owner-borrowed graphs are an ordinary library baseline;
they do not depend on shared storage or threading machinery.

This draft does not admit threads, a shared-store primitive, or an atomic
proof callback. It contains contract requirements and alternatives, not a
complete first thread-slice RFC. Exact primitive contracts, proposed spec
text, and registered boundary examples are still missing. It is not ready
for promotion to proposed. The background document has study status and no
authority independent of the specification or the eventual per-slice RFCs.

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

A local scheduler can keep its fiber stacks and cleanup obligations while
other threads send wake notifications. This does not require movable fiber
ownership or remote cleanup receipts. It does require safe local teardown
and an endpoint that remains safe in the presence of delayed notifications.

A homogeneous graph can own all of its nodes, store edges as copyable IDs,
and lend a node through a borrow of the graph. Cyclic IDs do not create
cyclic ownership: the graph remains the one owner of the node collection.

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

### One retirement requirement, several possible witnesses

The common requirement is: before an enclosing owner or lending hold ends,
all authority temporarily issued from it must be restored or validly
retired, and no outstanding operation may still access its storage. This
is an ownership-conservation and lifetime requirement, not three proposed
core mechanisms. Completion is additional where work may still be running.

| Use | Authority to restore | Additional condition before return |
|---|---|---|
| Scoped threads | Every lent payload/context permission | Every child has terminated and its result/completion obligation is handled |
| Inline mutex sharing | Complete current word and payload authority | Handles, guards, waiters, and in-flight operations can no longer use storage |
| Local scheduler | Owned stacks, results, and scheduler storage | Fibers are retired and notification delivery cannot reach freed state |

A synchronous closure can hold the lender until its owned protocol state is
consumed and the original authority returns. A counted root plus an exit
predicate is another possible witness. Neither is automatically supplied by
naming a function with_mutex or by an integer field called live_fibers.
Each admitted API must give its actual restoration/exit contract.

Key-branded linear shares could be a common library encoding if a complete
nonescape argument is established. ops.using.key rejects visible key escape;
core.check.enter.token forbids packing the pinned token itself. They do not
by themselves settle movable fragments whose key is hidden in a dependent
field, stored behind an opaque wrapper, or sealed in an invariant. In the
schematic package { key: Lifetime, share: Share<key> }, the outer type need
not visibly mention the local key. This is a required boundary case, not a
claim that such a package is currently accepted or rejected. A Discard
wrapper with linear fields and checked Drop must also preserve the relevant
restoration obligation; leak authority cannot bypass a live lender.

A value being consumed by value is not necessarily its authority returning
to the lender: it may have moved into another owner. A sufficient theorem
must track reachable holdings and all eventual retirement paths. Test it
with direct escape, dependent packaging, invariant storage, foreign calls,
leak-capable wrappers, and early return/?. Keep the pinned-token tests and
ordinary owned packages valid; do not globally ban dependent fields.

Even a successful scope-nonescape theorem would not prove OS-thread affinity:
a share can visit a child thread and return before the scope ends. Likewise,
returning borrowed access does not prove a child has terminated. Those are
separate operation/completion contracts. The existing scope decision tracks
this common proof question; no new no-escape rule is assumed here.

### Mutex storage and handles

Distinguish MutexStorage<T>, which can be inline, from a MutexHandle<T> used
by workers. The names are proposed library names, not core-recognized types.

For inline sharing, with_mutex exclusively holds MutexStorage<T>, obtains
its pointer and full storage authority through the lending discipline,
deposits that authority, and hands out protocol handles. It returns only
after all handles, guards, waiters, and in-flight accesses are discharged
and the complete current storage permission is restored. This instantiates
the common retirement requirement above; it does not yet choose a branded
share or counted-root implementation. Its returning paths, including errors,
must satisfy that condition. The hold makes the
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

### Local fibers and transferable notifications

Recommend a local-scheduler API for the first fiber/thread integration:
stacks, resume authority, results, and cleanup remain owned by the scheduler;
other threads receive wake handles only. Cross-thread movement of owning
fiber handles and off-thread finish are not requirements of this slice.
There is no demonstrated use case here that justifies making remote
retirement receipts part of every ThreadJob contract.

This is an API and proof target, not a new static !Send class or a claim that
an ordinary permission confines execution. A public first-class reference
to the scheduler or its permission may still reach a child through Needs.
The concrete API must account for those borrowed paths and moving the whole
scheduler, as well as individual handles. Until that confinement argument
exists, do not expose an unrestricted movable owner and label it local.
A dynamic owner check rejects execution on the wrong thread but does not
prove that ownership or cleanup stayed there.

The local run/close operation must restore the same scheduler ownership,
retire every stack and handle every result before normal return. Body
completion alone is not stack retirement. Any operation charged to this
owner must be covered by that teardown; a detached registration or a swapped
empty scheduler cannot erase an outstanding obligation. A closure hold or
explicit owned-state restoration can witness this contract. An authoritative
count is one possible implementation if needed, not a mandatory new root
for every native thread. Locality alone does not drain a queue or guarantee
progress, termination, or freedom from deadlock.

Resume must execute on the creating thread. Runtime checking of a fresh,
non-reusable owner identity remains a candidate, with Abort authority for
an aborting wrapper or a fallible operation returning unchanged ownership.
Static execution confinement is a separate alternative. Both also need
exclusive resume authority and rejection of reentrant resume.

Wake handles do not own a stack and cannot resume one inline. They either
retain a scoped endpoint until all senders and notifications are drained,
or use an independently live endpoint whose closure synchronizes with
in-flight delivery. The latter rejects retired targets and reused slots
without touching reclaimed Worker storage. Generation checks distinguish
targets; they do not by themselves keep endpoint storage alive. This wake
lifetime problem remains even when all owning fiber handles stay local.

An optional later API may allow owning fiber handles to travel. That API
needs the stronger accounting candidate recorded in the affinity issue:
a fresh authoritative owner root covering every registration, a lease per
fiber, and zero outstanding obligations before the same owner root can be
retired. Remote finish would additionally retain a linear cleanup receipt
and a live endpoint until acknowledgement. Do not infer zero obligations
from a runtime done flag or from counting only locally visible handles.
Foreign-thread registration needs the same boundary. These are conditional
requirements of that extension, not dependencies of owned spawn/join.

### Homogeneous graphs as the library baseline

A single-node-type graph needs no heterogeneous store or separate Access:
Graph<a, T>: !Discard owns a VecIn<a, T> (or another homogeneous container), and edges
are inert Copy node IDs. Access borrows the graph owner itself. For example,
these paper signatures require a validated index before lending:

```proverb
// Methods of Graph<a, T>, with T: ?Discard.
fn get(&self, node: usize) -> &T needs(@(node < self.len()));
fn get_mut(&mut self, node: usize) -> &mut T needs(@(node < self.len()));
fn drain_one(&mut self) -> Option<T>;
fn deinit<A: Allocator<a>>(self, allocator: &mut A)
    needs(@(self.len() === 0));
```

A concrete minimal version uses append-only indices until final draining,
so vector reallocation moves storage without invalidating stored IDs. A
returned borrow keeps the owner borrowed, preventing mutation, draining,
or deinit while it is live. An ID carries no permission and cannot be
used after the graph owner is consumed. An unbranded index from a different
graph is interpreted as an index in the supplied graph; validated bounds make
that memory-safe but do not prove intended graph identity. If that stronger
API guarantee is wanted, add a fresh graph brand or a checked runtime graph
ID. Removal/reuse while edges remain needs generations or another validity
protocol. Those are library contract choices, not new threading primitives.

The container owns all nodes regardless of cycles among their IDs. It can
therefore enumerate and drain nodes at runtime. For Discard payloads a
clear operation may actually run their destructors. Linear payloads must
be moved out and consumed before empty-container deinit. Discard does not
mean that cleanup may be skipped: a checked Drop can consume linear fields.
Returning bytes without running required cleanup remains invalid. A special
bulk-only form instead needs a real no-runtime-cleanup discharge, such as
Copy or Dissolve<a> under its existing restrictions.

This baseline needs one owner borrow per read and no Access identity. It
keeps nodes until group end, supports one payload type, and serializes
mutation through &mut Graph. It does not offer concurrent mutation while an
ordinary &Graph is held. A node enum can cover a finite family of payloads.
These are ordinary ownership/container techniques, not a compiler-checked
implementation supplied by this RFC.

If a later use case needs one access group to govern multiple independently
retired heterogeneous allocation groups, GraphGroup<a, d, g> with
GroupPtr<g, T> is an extension to consider. Its live-group borrow and Access
borrow serve distinct purposes; dropping either without replacing its role
would be unsound. That extension depends on storage/lifetime decisions.
It is not needed for the homogeneous graph or the first threading slice,
and must not recouple erased Access(d) to allocation as its default model.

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

### The next promotable slice

Write the native-thread admission RFC separately, starting with owned
spawn/join and disjoint/read-fraction handoff. A closure-scoped front end is
an option when useful root access can be borrowed through Needs. It must
specify, rather than inherit from this study:

1. Job/result ownership, fresh completion identity, startup failure, join
   failure, exactly-once completion, and matching-allocator cleanup.
2. Publication on spawn/join, the concurrent frame, treatment of existing
   foreign calls and static mutation, and the precise trusted boundaries.
3. Root/service supply: owned transfer for the minimal unscoped form, or
   held shared Needs and completed children for a scoped form. No default
   root grants and no fiber-capable Worker are implied by thread creation.
4. Proposed spec rule IDs and paired registered examples, including
   cross-module use of result facts and failures returning actual ownership.

A base thread API that excludes fiber integration must say how existing
fiber constructors and foreign registration are gated; merely omitting
Worker from a signature is not a confinement proof. The affinity decision
must provide that admission boundary before claiming fibers remain safe.
Do not hold the thread slice for generalized storage, heterogeneous graphs,
remote fiber cleanup, or a new Scope exit predicate. Do not call it complete
until its own remaining contracts and trust choices are specified and reviewed.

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
| Scope confinement | Restore authority after local or scoped-child use | Hide an outstanding share in a dependent package, invariant, or leak wrapper and end its lender |
| Local fiber exit | Drain owned stacks/results and restore scheduler ownership | End the scheduler with unfinished cleanup or bypass locality through a borrowed scheduler |
| Optional remote fiber extension | Return the matching lease/receipt to the same owner root | Lose an exported handle, acknowledge twice, swap roots, or count body completion as cleanup |
| Late wake | Retain owner authority or close an independently live endpoint before exit | Deliver a delayed wake into retired Worker state or a reused fiber slot |
| Graph lifetime | Copy cyclic indices, borrow the owner, drain nodes, deinit with its allocator | Keep an accessor across mutation/deinit; dereference without a live owner; reuse stale IDs without validation |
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
| Contracts, logic and proofs | Common restoration requirement; confinement theorem remains open; local scheduler and wake endpoint teardown; atomic opening still needs a mechanism |
| Ownership and permissions | Deposit consumes actual authority; no concurrent ordinary fraction of changing cells; immutable payload fractions remain valid |
| Erasure and runtime behavior | Access and accounting may erase; inline holds and real synchronization still constrain generated code; homogeneous graph storage is runtime |
| Modules, compilation and caching | Hidden keys/holdings must be covered by confinement; public contracts must suffice without unfolding opaque logic bodies |
| C interoperability | Foreign thread registration carries owner-lifetime obligations; imported operations cannot mutate ordinary shared-held storage |
| Diagnostics | Report unfinished local cleanup, active graph accessor, or unreturned inline permission at the user's exit or call |
| Trust model and Lean model | No new trust entry here; a typed store requires one representation model and distinct protocol/lifetime arguments |

## Alternatives

Keep only the erased heterogeneous ledger; it avoids a new storage rule if
expressible, but arbitrary type hiding and recursive ownership remain open.
Use separate typed stores; simpler local interfaces at the cost of duplicated
representation obligations. Unifying all access through an unrestricted
withdraw primitive is excluded because it would bypass atomicity.

Allow owning fiber handles to travel with the extra owner/receipt protocol;
defer this until there is a use case and complete contracts. Prove a shared
key-confinement theorem instead of counted exit conditions; hidden holdings
and leak boundaries remain to be settled. Keep only counted graph ownership
for independent node lifetimes; use a homogeneous owned container where all
nodes have one lifetime. A heterogeneous access-controlled group is a later
extension, not the baseline.
Keep child roots transfer-only; useful but narrower than shared root use.

## Prior art

The immediate basis is Proverb's accepted exclusive lending, fractional
memory, accessor-origin, and move-closure Needs rules, plus the unaccepted
threading alternatives and capability/scope proposals linked from the study.
No result about a different language is treated as a proof of these rules.

## Unresolved questions

| Decision | What it blocks |
|---|---|
| [Transfer/read-only storage](../../issues/threading-transfer-contracts.md) | Exact storage-to-handle API and concurrent interpretation |
| [Typed representation](../../issues/threading-erased-ledger.md) | Deposit/lease/retirement model, checked ledger alternative, recursive payloads |
| [Atomic proof step](../../issues/threading-concurrent-admission.md) | Atomic opening mechanism and complete spinlock derivation |
| [Fiber affinity and owner lifetime](../../issues/threading-fiber-affinity.md) | Local API and borrowed-path confinement, safe teardown/wakes; optional remote ownership accounting |
| [Reclamation](../../issues/threading-reclamation.md) | Homogeneous graph baseline; optional heterogeneous/access-controlled extension and cleanup strategy |
| [Leak-mode payloads](../../issues/threading-leak-payloads.md) | No false inference from Discard to permission to skip Drop or abandon linear holdings |
| [Worker roots](../../issues/threading-root-authority.md) | Unscoped simultaneous root use by parent and child |
| [Scoped work](../../issues/threading-scope-exit-condition.md) | Common retirement requirement, hidden-key nonescape, closure-held Needs, and separate child completion |
| [Primitive admission](../../issues/threading-primitive-admission.md) | Which concrete synchronization/storage contracts may initially be assumed |

Validation for this revision is repository structure/link checking and a
fresh adversarial review. Existing ledger probes retain their recorded
compiler limitations; these paper contracts have no compiler, runtime, or
Lean validation. Keep draft status until the selected spec text, fixtures,
and unresolved mechanism requirements are ready for an owner decision.
