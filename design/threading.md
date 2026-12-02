# Threads, access permissions, and shared ownership

- **Status:** study
- **Tracks:** [native threads](../issues/threads.md)
- **Open decisions:** listed separately in [Options and decisions](#options-and-decisions)

This study inventories design options, contract boundaries, open questions,
and implementation obligations for future per-slice RFCs. It is not a
native-thread admission RFC and introduces no rules or trusted declarations.
Each admission slice needs exact proposed rules and registered boundary
examples. The [next promotable slice](#the-next-promotable-slice) identifies
the first such deliverable.

## Problem and scope

Two workers should be able to process separate parts of a buffer, read the
same immutable data, or update a shared queue without duplicating memory
authority. A local fiber scheduler also needs notifications from other
threads without allowing those threads to resume its stacks.

The study separates storage allocation, access authority, execution
affinity, and retirement. The following sketch illustrates the boundary;
the APIs in this record are proposed contracts, not implemented declarations.

```proverb
let job = ProcessBuffer { buffer };
let started = try_spawn(&threads, &mut allocator, job);
// Ok(handle) owns the completion obligation; Err(failure) returns the job.
// After Ok, the caller no longer owns buffer.
// try_join(&threads, &mut allocator, handle) returns the worker's result
// or an error containing the still-owned join handle.
```

The complete API must handle startup failure by returning the original job.
Examples below omit routine error handling only where it is not the point
being illustrated.

ProcessBuffer is a named ThreadJob implementation, not an implicit closure
adapter. ThreadRuntime is an explicit, concurrently callable native-thread
service value. Its own contract supplies OS authority; it is not one global
mutable scheduler borrowed until every child completes.

This study surveys a native-thread model, candidate library contracts,
and the work needed to admit each slice. It specifies no coroutine
transformation, suspension effect, Migration capability, or general Pin
facility. Fibers execute only on their creating OS thread. Transferable
stackless computations remain separate future work.

Nothing here adds a trusted declaration or changes an accepted rule. The
current specification remains authoritative. In particular, the erased
ledger, concurrent invariant interpretation, and scoped-work alternatives
must be resolved before their respective implementations are claimed sound.
They do not block designing owned spawn/join or read-fraction handoff. Each
admission RFC must identify its slice, exact contracts, trust
entries, and its rule/example changes. Accepting the native-thread slice
does not accept an unspecified invariant callback or heterogeneous ledger.

## Execution model

A process has independently scheduled native threads sharing one address
space. Each thread has a call stack and an owned resource context. That
context includes erased permissions and the holdings of runtime values.
The global ownership accounting also includes heap cells, queued messages,
completed jobs, suspended fibers, and resources sealed in invariants.

A handoff transfers an actual ownership package exactly once. A pure
snapshot describes that package but does not carry its authority. Copying
a pointer or a logical identity does not grant memory access.

Thread creation publishes its initialized entry package. Completion and
successful join publish the worker's writes and return its actual result.
Channel send/receive and lock transitions provide analogous synchronization.
An erased permission move alone establishes no machine visibility.

The initial model is sequentially consistent (SC) interleaving with checked
race freedom. Conflicting ordinary accesses must be excluded by ownership
or by an admitted synchronization protocol. Fair scheduling, termination,
deadlock freedom, and lock freedom are not general guarantees. Abort is
process-wide; there is no thread unwinding or forced cancellation.

### Capabilities instead of automatic transfer classes

The proposed surface does not introduce built-in Send/Sync classes. A value
may travel to another thread, but an operation is permitted only when its
contract's authority is available there. Ordinary exclusive ownership,
read fractions, access permissions, and synchronized protocols account for
all access. A genuinely thread-affine operation additionally checks its
execution owner at runtime.

Two obligations replace structural transfer classes. Transfer must preserve
the meaning and ownership of every moved value on the receiving thread;
it does not prove a thread-affine operation's owner condition. Operations
whose access to the same object is through shared borrows must be safe to
run concurrently whenever all their other requirements can coexist.
Hidden caches, native owner restrictions, and cleanup are part of those
obligations. A shared borrow is not evidence that foreign code is read-only.

This is a proposed soundness argument, not a claim that an arbitrary
existing library becomes thread-safe unchanged. Every trusted operation,
accessor, cleanup path, and foreign binding must respect this discipline.
Moving a reference still requires its backing storage to remain alive.
Thread safety cannot be obtained by erasing a hidden obligation.

### Shared borrows remain read-only

Existing values.modes.meaning and the ownership rules require an ordinary &
borrow to protect the borrowed place and its value from writes. No library may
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

### Root authority and runtime services

The [contracts/capability proposal](https://github.com/nikhilgarg28/proverb/pull/46)
defines Abort, Heap, Host, and Globals as stateless roots. It remains
draft. One service sketch has ThreadRuntime own Host; allocating completion
storage requires the supplied allocator's associated Needs (Heap for the
system allocator). Globals gates static-mut acquisition but does not provide
exclusion. An aborting operation requires reachable Abort authority. The
root/service construction is still under review in #46; these sketches must
be reconciled with its selected contracts, not treated as implicit grants.

A worker receives no root merely because an OS thread was created. An owned
root packaged in the job transfers in the ordinary way, leaving its sender
without that root. An ordinary borrowed root cannot be captured into an
unscoped job. Useful parent/child sharing therefore needs a separate
[root-authority decision](../issues/threading-root-authority.md): restricted
child-entry grants, transferable indexed shares, or ownership transfer only.
The candidate child-entry rule grants only roots explicitly authorized by
the parent's reachable authority, never a fresh default bundle. It must
account for onward transfer and foreign entries in the reach theorem.

Worker is a local execution/service context, not a source of implicit roots.
Recursive fork/join is allowed when the job owns or is explicitly granted
the required service and allocation authority. ThreadRuntime may have
several usable handles only under the chosen root and concurrency contracts.
No worker holds a global runtime exclusively for its entire execution.

Fallible count increments and thread operations return ownership-preserving
errors. Convenience wrappers that abort on overflow, self-join, or a native
error additionally need &Abort. The proposed owner-checking fiber resume
also needs &Abort; this is an explicit checked-affinity policy choice.
Capability admission and threading admission must be reconciled whichever
record lands second; neither silently changes the other.

## Allocation and access are independent

Use two erased identities:

```proverb
Rc<a, d, T>      // a: AllocId; d: access-group identity
Arc<a, T>       // a: AllocId; count transitions are synchronized
```

The allocator identity says which allocation domain must reclaim the
storage. The access identity says which authority permits non-atomic
operations. One allocator can serve several access groups; one group may
cover allocations from several allocators.

Allocation-taking constructors receive an allocator value. Release requires
an allocator implementing Allocator<a>, backed by the matching Block(a, ...)
permission. Two arenas of the same implementation type can have different
identities. Several handles may name one allocator identity only where the
allocator's contracts justify their use, including concurrent use.

The identity is erased. No runtime allocator-ID comparison is required.
Allocator identity alone proves neither thread safety nor thread affinity.
A uniquely owned allocator may move when its borrowing and foreign-resource
obligations permit it.

## Erased access groups

Access(d) is a linear, erased permission. It controls a ledger of memory
authority for non-atomic counts and group-controlled interior mutation. It
is not an allocator, an OS-thread witness, or permission to free all the
group's objects.

Its proposed lifecycle contracts are resource steps, not pure terms:

```proverb
logic fn access_new() -> (d: AccessId)
    gives(a: Access(d), @(a.live === empty));

logic fn access_retire<d: AccessId>()
    needs(a: Access(d), @(a.live === empty));
```

Every creation obtains a fresh identity through resource Create, including
repeated calls at one source location. The resource's validity forbids two
authoritative Access(d) values from coexisting. It has no split, fractional,
or duplication operation. Several shared borrows are allowed while the one
owner is held; that does not create several owners. Retirement consumes the
owner only after every ledger entry and dependent obligation is discharged.
The representation must make the stated empty condition sufficient, not
merely set an accounting field to zero while retaining real permissions.

The ledger's intended construction has two parts:

- A user-defined resource with an authoritative map of live control blocks,
  counts, and outstanding fractions. Handles own compatible fragments.
- A linear logical collection of real permissions: the full count-cell
  authority, a positive payload reserve fraction, allocation and layout
  authority, and a proof relating these entries to the accounting map.

A borrowed fragment can establish membership only through the applicable
resource validation rule and its distinctness conditions. A map of
snapshots is not a collection of actual memory permissions.

Entries are passed explicitly as collection data. An entry's hidden indices
are unpacked and related to the selected handle before using its indexed
memory permissions. Implicit lookup of an existential Entry is not the
selection operation. Today multiple permissions of exactly one type make
implicit lookup ambiguous; the checker does not choose one arbitrarily.

Under &mut Access(d), an operation extracts the matching entry, uses the
handle's runtime pointer with the real permission, performs its runtime
work, and restores the entry and accounting before the borrow ends. No
runtime write occurs in a logic function. Logical extraction and restoration
erase; a runtime count, pointer, or allocation does not.

The construction must support recursive linear logical collections and
heterogeneous entries that hide allocator identities, cell identities,
addresses, fractions, and payload types. Existing permission fields and
dependent value fields are evidence for parts of this representation, not
a proof of the whole. The [ledger probes](../issues/threading-erased-ledger.md)
separate these requirements. A new trusted permission-pool rule is not
assumed as a shortcut.

A second candidate uses a typed AccessCell<d, T> handle to separately
deposited storage authority. The handle does not retain ordinary ownership
that would freeze the target through &handle. Borrowing it together with
Access(d) yields temporary shared or exclusive target access under a keyed
rule. An interpreted typed store could avoid a source-level heterogeneous
permission collection, at the cost of a new trusted rule and its lifetime,
cleanup, and fraction contracts. A model of another type system would not
establish this rule here. General logical packaging also raises positivity
and universe/recursive-type questions; neither an impossibility theorem nor
a completed library construction is claimed. These alternatives belong to
the [ledger decision](../issues/threading-erased-ledger.md).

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

### Non-atomic reference counting

Each Rc handle owns a positive payload read fraction and a count fragment.
The ledger retains a positive reserve fraction. Their fractions sum to the
whole payload authority, and the runtime count agrees with the number of
live handles, including handles in queues or other cells.

Write the count fragment as Share(d, block, q), with its positive fraction q
in the type, not hidden mutable state. A handle may package that index
internally, but must unpack it before operations on the fragment. Here block
is a logical control-block identity, not a reusable numeric address. Moving q
into an index alone does not prove agreement of any other state it contains.

```proverb
// Proposed methods of Rc<a, d, T>, with T: ?Discard.
fn get(&self) -> &T;

fn try_clone(&self) -> Result<Self, CountOverflow>
    needs(&mut Access(d));

fn clone(&self) -> (other: Self)
    needs(&mut Access(d), &Abort)
    gives(@(other.identity === self.identity));

fn release<A: Allocator<a>>(self, allocator: &mut A) -> Option<T>
    needs(&mut Access(d));
```

get borrows the handle's payload authority. Its result keeps that handle
borrowed, so it cannot be released while the reference is live. It does not
borrow Access(d). This avoids blocking unrelated count operations while a
payload is read.

Successful try_clone obtains the new fraction from the ledger's reserve;
it does not mutate or duplicate the fraction in its shared-borrowed receiver. It
increments the runtime count and creates exactly one matching fragment.
release consumes a handle, returns its fraction, and decrements the count.
The final release assembles full payload authority, takes and returns the
actual T, and reclaims the control allocation using allocator a. A nonfinal
release returns None. No release silently discards a linear T.

Count overflow returns an error with receiver, ledger, and counts unchanged.
The clone wrapper may abort under &Abort before publishing an invalid state.

### Interior mutation

```proverb
// Proposed methods of AccessCell<d, T>.
fn get(&self) -> T where T: Copy
    needs(&Access(d));

fn replace(&self, value: T) -> T
    needs(&mut Access(d));
```

An accessor returning a reference into the mutable cell keeps its access
permission borrowed for that reference's entire use. Replacing or freeing
the referent while that borrow is live must fail to check. Rc::get does not
remove the requirements of interior-mutable objects stored inside T.

An exclusive accessor borrows the entire group: while its &mut T is live,
no other cell in d may be accessed through Access(d), and no Rc in d may be
cloned or released. Short replace operations or distinct groups avoid that
restriction. Types storing an Rc must carry or explicitly package both a
and d; erased indices still affect API types.

The access permission can move in a job or channel message. The handoff
publishes preceding writes. Handles left behind cannot perform operations
requiring the moved permission; their independent payload read fractions
remain valid. The group is not tied to one thread.

## Threads, contracts, and join storage

A job owns its entry values and requirements. Base jobs do not capture
ordinary borrowed places or receive an implicit caller world. A named job
can expose its functional contract through an associated predicate:

```proverb
interface ThreadJob {
    type Out: ?Discard;
    logic fn post(before: Snap<Self>, after: Snap<Out>) -> Prop;
    fn run(self, worker: &mut Worker) -> (out: Out)
        gives(@(Self::post(snap(self), snap(out))));
}
```

The worker is an explicit runtime service context, not automatic admission
to fiber registration. A borrowed service cannot
escape its call as an ordinary stored borrow. Thread-affine operations on
it retain their owner checks even if a first-class reference reaches it.

The named-job boundary has these candidate signatures:

```proverb
fn try_spawn<a: AllocId, J: ThreadJob, A: Allocator<a>>(
    runtime: &ThreadRuntime, allocator: &mut A, job: J
) -> Result<Join<a, J>, SpawnFailure<J>>
    needs(&A::Needs);

fn try_join<a: AllocId, J: ThreadJob, A: Allocator<a>>(
    runtime: &ThreadRuntime, allocator: &mut A, handle: Join<a, J>
) -> (r: Result<J::Out, JoinFailure<a, J>>)
    gives(@(match r {
        Ok(out) => J::post(handle.entry, snap(out)),
        Err(_) => true,
    }));
```

Join packages a fresh thread identity t, the entry snapshot, and the unique
JoinRight(t). No two completion rights for one t may coexist; two jobs of
the same J have different t. The actual completion storage and result stay
owned until successful join. SpawnFailure contains the original J and an
error; JoinFailure contains the original handle and an error. Both retain
any linear holdings. The branch conditions and storage cleanup are part of
these proposed trusted contracts, not inferred from the Result spelling.

These signatures assume the allocator Needs interface proposed by the
capability record. Concrete result packaging, public observations, and a
closure adapter must be fixed before admission. In particular ThreadJob
has a logic member as well as run, so the current one-method move-closure
rule does not supply post automatically. A dependent associated Out carrying
proofs about the entry is a viable alternative to post, tracked in the
[job-contract decision](../issues/threading-job-contracts.md). A post body
is opaque outside its defining file; callers need exported lemmas or result
proofs, not an assumption that it unfolds automatically.

try_spawn(runtime, allocator, job) returns either a linear Join<a, J> or the
complete original job on startup failure. The allocator supplies completion
storage; a caller-provided-storage variant may be added separately. No
ambient System allocator is assumed.

Successful try_join consumes completion authority and returns J::Out with
J::post applied to the entry snapshot and result. It also reclaims join storage through an
allocator of identity a. Postconditions written only on a concrete run
method are insufficient unless the job's public post predicate exposes
them. Owning closures need an adapter preserving these contracts.

Startup must install storage and ownership before the child can run. If
spawn returns the job as an error, no worker may still access it. Completion
before spawn returns is valid and must preserve the same accounting.

Join is !Discard and permits one successful join. Recoverable native errors
must return the handle; otherwise the adapter aborts. Self-join has a
defined error or abort policy, never a fabricated successful result.
There is no ordinary detach operation. Explicitly leak-permitting ownership
is the documented exception to mandatory reclamation, not an implicit
cleanup path.

Typed spawn does not by itself implement a heterogeneous worker queue.
A first implementation may use an application enum. A general pool needs
an existential job package preserving entry, output, and cleanup authority;
changing the spelling of Join to hide J does not implement that package.

### Four ownership patterns

1. **Owned transfer.** Move a VecIn<a, u8> and its allocation/element
   permissions into a job; return it through join. A zeroing job defines
   post to assert unchanged length and all returned elements equal zero.
   Allocation or deallocation still needs allocator a; using existing
   storage need not.
2. **Disjoint writes.** Split a full Range into two disjoint intervals;
   transfer one with its pointer to a worker, mutate the other locally,
   then join and merge. The allocation remains live until all pieces
   return. No mutex is needed.
3. **Shared reads.** Split read authority into compatible fractions.
   Each worker returns its fraction with any observations. Reassemble the
   whole before writing or reclaiming. The values' holdings stay in their
   cells; a read fraction does not duplicate nested mutable authority.
4. **Shared mutation.** Give workers independent ownership handles to a
   mutex. Each acquisition transfers full temporary payload access;
   release returns it to the lock protocol and publishes writes.

For the two range patterns, representative helper contracts are:

```proverb
fn zero_range(p: Ptr<u8>, lo: usize, hi: usize)
    needs(r: &mut Range<u8>(p.addr, lo, hi, 1), @(lo <= hi))
    gives(@(forall |i: Nat| i < hi - lo
        ==> final(r).values[i] === snap(0u8)));

fn all_zero(p: Ptr<u8>, n: usize) -> (yes: bool)
    needs(r: &Range<u8>(p.addr, 0, n, f))
    gives(@(yes == (forall |i: Nat| i < n
        ==> r.values[i] === snap(0u8))));
```

These use Chapter 9's abbreviated address notation. All operations preserve
logical cell identity, including zero-sized slots, reused addresses, and
retyped views. Equal addresses alone never justify merging authority.

The inferred positive fraction f follows range_at's convention. If two
matching fractions are in scope after join, pass r explicitly with
`# {r: &left}` or `# {r: &right}` and pass both explicitly when merging.
No automatic selection between agreeing permissions is assumed; that
possible general extension is tracked in
[contracts/fungibility PR #46](https://github.com/nikhilgarg28/proverb/pull/46),
with [threading integration](../issues/permission-interchangeability.md)
tracked separately. Until accepted, explicit selection remains the baseline.

## Scoped work and retirement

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
not visibly mention the local key. The
[hidden-key probes](threading-confinement/README.md) exercise this shape and
its controls; they do not yet establish an ownership verdict. A Discard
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

### Scope API alternatives

One candidate for direct using-based sharing has a root tied to its hold.
The core already pins the token: it may be borrowed, but only the matching exit may consume
it, and it cannot be stored in a value. An ordinary movable retirement token
would be insufficient because it could be hidden in its own shared graph.

The proposed root owns the authoritative component of a counted-shares
resource. Minting and returning movable fragments borrows that root by
&mut and updates its outstanding-count state. The pinned token itself is
never split or passed by value. A share justifies continued lifetime only
through the admitted resource/lifetime interpretation; it does not grant
access to arbitrary memory.

Use stateless unit-weight Share(k) values for this candidate, or put any
weight in the type. The outstanding count is state of the unique root,
not independent state in two shares of the same type.

This candidate extends the interface with an exit predicate, sketched as:

```proverb
interface Scope {
    type Key: Logical;
    type Inside<k: Key>;
    type Token<k: Key>;
    logic fn can_exit<k: Key>(token: Snap<Token<k>>) -> Prop;
    fn enter(&self) -> (k: Key, x: Inside<k>) gives(Token<k>);
    fn exit<k: Key>(&self)
        needs(token: Token<k>, @(Self::can_exit(snap(token))));
}
```

Existing scopes would implement the predicate as true; this alone does not
make generated exits check. logic.fn.opaque hides that body across files,
and a proof hole does not discover a lemma. Admission must specify either
an explicit exit-evidence channel or a narrow reduction rule for the known
implementation; unrestricted logic-function transparency is not implied.
This also does not assume default interface method bodies. Such a sharing
scope requires zero outstanding shares and its other restoration obligations.
Every generated exit, including return, break, continue, and ?, must prove the
predicate. Compiler interface recognition and generated-call plumbing need
updating; the core must continue enforcing the existing pinned-token rule.
The exact generic contract and model change are an open decision.

The [using lowering proposal](https://github.com/nikhilgarg28/proverb/pull/35)
currently generates exit with only the token. Its existing lowering can
land first; an exit-predicate extension must subsequently update generated
calls, core checking, and source locations together. A failure at return or
? must point to that source exit and describe outstanding obligations, not
blame a synthetic call. Dynamic spawn/join loops need invariants that carry
the outstanding count; the predicate does not infer graph or loop accounting.

An early ? with outstanding shares is rejected unless its path first
restores them. Returning borrowed access and terminating a thread are
different: Join separately accounts for completion and the result. A scope
must not use a zero access count as evidence that an OS thread has exited.

Two alternatives remain open:

- A synchronous closure scope borrows N for its entire call, using a job
  interface with needs(&N) as permitted by fn.closure.move.needs. An admitted
  scoped spawn/join protocol guarantees that every child, in-flight access,
  and borrowed result is finished or restored before the enclosing borrow
  ends, including on errors. It need not split Alive or introduce owned
  liveness shares. This still requires a concurrent interpretation of those
  borrows and confinement of child handles. return/? leave the closure.
- Key-branded linear shares may enforce restoration without an exit
  predicate if every escape route is excluded. Type mention and !Discard
  alone are insufficient: prove that existential packaging, invariant
  storage, foreign calls, and leak-capable wrappers cannot hide a live
  share. A generic ban on leaking linear payloads helps but does not by
  itself prove the remaining confinement property.

Prefer investigating the closure form for the first scoped implementation.
The predicate is a candidate for direct using syntax and authoritative
retirement accounting, not a prerequisite for all scoped threads. It keeps
exit blocked even if a share becomes inaccessible while its count remains;
it does not make early storage reclamation safe or promise program progress.

### Cycles and the leak boundary

Handle-held payload fractions keep reads independent of Access(d). Lost
handles in a cycle also prevent recovering full authority. Ordinary
Access(d) retirement therefore requires an empty, fully discharged ledger.
A temporary cycle is allowed only if the program breaks it and satisfies
retirement before exiting. No general cycle-freedom theorem is claimed.

Unscoped reference counting permits cycles to retain resources. Entry into
that ownership mode requires an explicit leak capability, proposed as
AllowLeak, and allocator-taking construction. This must not allow borrowed
storage to expire while it remains accessible. A leak exception may abandon
cleanup obligations but cannot manufacture the permissions needed to free
live referenced storage.

The admissible payload is a separate
[decision](../issues/threading-leak-payloads.md). T: Discard is not sufficient
to exclude mandatory linear holdings: a Discard wrapper may own such fields
and consume them in Drop. Skipping that destructor can abandon obligations.
The library's allocation authority and the payload's holdings therefore
need a precise leak-admission contract; neither Discard nor arbitrary
?Discard admits that contract by itself. No global weakening of linearity
is justified by this study.

The payload bound and handle class must be chosen together. A node storing
a !Discard handle must itself be !Discard or implement a checked Drop that
consumes it. That destructor may make the node Discard, but does not authorize
skipping its cleanup in a leakable cycle. A separate leak-admitted handle
needs its own ownership/abandonment contract covering the actual holdings.

Scoped ownership cannot have its mandatory root laundered through the leak
path. Precisely which obligations may be admitted into leak-permitting
ownership is part of the leak-capability and leak-payload decisions.

For Access-backed objects, the unscoped mode must define a consuming,
explicitly leak-authorized abandonment path for a nonempty ledger. Normal
retirement always requires the ledger empty. Merely authorizing construction
must not silently make every Access(d) discardable.

For dynamic graphs, proving an empty ledger can require graph invariants;
it is not automatically discharged by syntax. Leak-permitting ownership
trades that reclamation proof for explicit capability use and possible
retention. Ordinary non-leaking Rc remains useful for trees and sharing
whose handles can be returned and counted. Both costs belong in API design.

An erased ledger cannot drive runtime traversal of unknown allocations.
Bulk allocation or a runtime registry could support other reclamation
strategies; neither is the access model. Freeing a region's bytes does not
consume arbitrary linear payloads, revoke live read authority, or correctly
finish suspended fibers. Automatic cycle reclamation is excluded from v1.

## Homogeneous graphs as the library baseline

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
implementation supplied by this study.

If a later use case needs one access group to govern multiple independently
retired heterogeneous allocation groups, GraphGroup<a, d, g> with
GroupPtr<g, T> is an extension to consider. Its live-group borrow and Access
borrow serve distinct purposes; dropping either without replacing its role
would be unsound. That extension depends on storage/lifetime decisions.
It is not needed for the homogeneous graph or the first threading slice,
and must not recouple erased Access(d) to allocation as its default model.

## Atomic operations and shared invariants

The initial atomic surface supplies aligned boolean/word load, store,
exchange, and compare-exchange with SC semantics. Additional fetch
operations may have corresponding contracts. Relaxed orders are a separate
semantic extension, not a backend optimization hidden under SC contracts.

An atomic primitive takes an erased proof step describing its permitted
resource transition. The step receives the actual outcome and reconstructs
the invariant, returning only the resources authorized for that outcome.
Failure cannot obtain the success branch's ownership. Weak CAS, if offered,
must include spurious failure in its contract.

**No logic-level operation opens a shared invariant. Opening is available
only inside the erased proof argument of an admitted runtime atomic
operation.** The callback cannot call runtime code or recursively open the
same invariant through a separate logic rule. It must terminate and restore
the invariant before the runtime operation returns.

The callback is not a runtime closure and does not turn arbitrary runtime
code into an atomic transaction. Resource-algebra Update alone cannot
acquire a lock or publish a message. A load gives an observation at its
linearization point, not a lasting assertion about the current word.

The language currently has no specified first-class logical closure for
this callback. This paragraph is a required facility, not a library API
that can already be written. Options include a statically selected proof
method on an interface and an explicit erased step parameter; each needs
binding, erasure, resource-flow, and non-reentrancy rules. Before accepting
this path, write a complete spinlock: invariant declaration, CAS signature,
success/failure proof steps, lock/unlock, retirement, and rejecting variants.
These are the deliverables of the narrowed
[invariant decision](../issues/threading-concurrent-admission.md).

The initial candidate is a restricted syntax of invariant bodies describing
owned resource packages and protocol states. Its interpretation must address
recursive types, nested invariants, and self-reference before admitting
arbitrary shared graphs. Naming a body 'ownership of T' does not resolve
that question. Creation, atomic transition, liveness, and retirement need
explicit contracts and model interpretations.

An atomic word does not expose ordinary PointsTo<u32> read fractions that
would freeze its changing value. Its representation/access authority is
controlled by the invariant. Public observers hold invariant knowledge and
appropriate liveness authority. Retirement requires proving no active
access can reach storage; surviving logical descriptions are not access.

Invariant knowledge is a pure proposition. Copying its proof does not mint
an access right. A handle or a scope share supplies liveness; a further
unexplained duplicable permission is unnecessary.

## Mutex, RwLock, and Arc

### Mutex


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

A successful acquisition transfers the full payload authority and a unique
release ticket to a guard. The invariant is closed in a locked state before
application code runs. Release returns the actual payload authority,
consumes the ticket, and synchronizes with a later acquisition.

```proverb
// Proposed accessors of a guard for mutex m and guard key k.
fn get(&self) -> (x: &T)
    needs(s: &Locked<T>(m, k))
    gives(@(snap(x) === s.value));

fn replace(&self, value: T) -> (old: T)
    needs(s: &mut Locked<T>(m, k))
    gives(@(snap(old) === s.value), @(final(s).value === snap(value)));
```

Returned borrows retain the matching guard authority. A linear old payload
must be handled explicitly. The guard cannot unlock while an access borrow
remains live. A fact about the current payload does not remain current after
unlock; historical receipts may persist without conferring access.

MutexStorage contains the inline atomic lock word and payload; operations
use MutexHandle values created during its exclusive lending hold. The word
stays stationary for that whole hold, including waiters and in-flight uses.
The storage can move again only after restoration. No control-block allocation
is needed merely to construct the inline storage. A separately admitted
trusted lock/unlock protocol could precede its checked derivation, but must
preserve exactly this storage/handle and retirement boundary.
OS-thread and fiber waiting are explicit adapters. Contention on an OS
adapter blocks that worker; a fiber adapter parks the fiber instead.

Native mutex adapters are not the foundation. If provided, their contracts
must account for storage stability, recursive acquisition, errors, and
owner-thread unlock requirements. A native recursive lock must never issue
a second conflicting exclusive payload permission.

### RwLock

Readers receive compatible positive payload fractions and release tickets;
a writer receives the whole. The protocol conserves all fractions,
including a reserve, and cannot retroactively change existing readers'
fractions to 1 / reader_count. Writer acquisition requires every reader's
authority back. Shared reading never grants extraction or interior mutation
without its separate requirements.

A read acquisition has its own fresh guard key k, with fraction q in the
permission's type, for example Reading<T>(m, k, q). The same key is not
reissued while its release obligation exists. This makes selection explicit
without assuming that two differently weighted readers have equal state.

Readers and counted ownership may reuse a resource algebra, but their
operation and retirement contracts remain distinct. Fairness is explicit
policy. Implicit upgrade is excluded; an upgrade needs a separately proved
protocol for contention, retained authority, and failure.

### Arc and explicit release

Arc uses atomic count transitions and liveness/reclamation authority. The
final release obtains the actual payload and control-allocation ownership
exactly once. It requires allocator a or, in a later design, returns a
linear retirement package for an authorized reclaimer. Multiple allocator
handles per identity require their own valid contracts.

The allocator-taking core is !Discard for T: ?Discard. A nonfinal release
does not prove the allocation remains alive afterwards: another thread may
perform the final release immediately. A borrowed get remains rooted in a
live handle. All reference-count increments must be nonwrapping.

The core API uses try_clone returning CountOverflow without changing the
live handle on failure. An aborting clone wrapper needs &Abort. Arc::try_new
takes allocator a and &A::Needs and returns the original T on allocation
failure; the chosen unscoped mode also needs &AllowLeak and its payload
admission condition. release(self, allocator) returns Option<T>, with Some
only for the final transition. Its allocator contract and count transition
jointly justify reclamation; the final releaser receives actual T, not only
a snapshot. These branch contracts are required whether assumed or derived.

An ordinary Drop cannot demand a caller-supplied allocator or Access(d).
No convenience wrapper may silently assume those capabilities. A wrapper
with automatic cleanup needs a separate contract that owns or otherwise
supplies everything cleanup requires, and must respect the leak policy.

Weak references are deferred. They require separate payload/control-block
lifetimes and an upgrade protocol that cannot resurrect a dead payload.

## Channels, wait, and wake

A channel owns each queued message. Successful send transfers it once;
full or closed failure returns the actual message. Receive transfers one
queued ownership package. Closing must return a drain/retirement obligation
for linear messages or justify their disposal. A wake notification is not
a copy of message ownership.

A mutex-protected queue is sufficient initially. Neither a lock-free queue
nor heterogeneous type erasure is a prerequisite for typed channels.

The OS wait primitive atomically checks a word against an expected value
and registers the wait. It needs atomic-access knowledge and liveness
authority keeping the word valid and stationary. Waiting grants no payload
permission and may return spuriously. Consumers recheck their predicate.

Basic wake may accept an opaque runtime address/key without live payload
authority where the platform contract permits a late wake after retirement
or address reuse. Such an adapter must not dereference that address or form
a live reference, must tolerate documented errors, and may cause a spurious
notification to another waiter. This is not a contract for operations that
also modify the word. Each platform must justify its adapter.

Registration and parking must remember wake-before-sleep and avoid the
check/register race. Scheduler wait records and cancellation must retain
storage until completion or cancellation acknowledgement returns authority.
Runtime slot reuse needs generation checks or another proved stale-event
protocol; erased logical freshness does not distinguish runtime messages.

## Fibers and shared I/O services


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

Functions receive I/O and scheduling services explicitly. Shared file/timer
operations should expose ownership, readiness/completion, and notification
independently of the waiting adapter. An in-flight read retains its buffer
authority until completion or acknowledged cancellation returns it with
the byte-count and initialization facts. Fiber and future stackless adapters
can consume the same operation protocol.

This does not promise one unchanged direct-style body can already lower
to both forms. Future transferable continuations must account for every
retained local, nested frame, permission, and cleanup obligation. They may
need address-stability machinery; none is introduced for thread handoff here.

## Existing globals and foreign imports

static mut acquisition/release must become atomic and provide the required
publication. Under the capability proposal, acquire needs &Globals, which
several authorized callers may borrow; it cannot serve as mutual exclusion.
A correct flag alone does not justify operations on an affine payload.
Current immutable statics are neither written nor permission-bearing under
static.read/static.class; expanding those restrictions would be separate work.

Every trusted C contract must describe hidden state, concurrency,
reentrancy, and returned-pointer lifetime. Conflicting operations on one
foreign resource use the same access group or synchronization protocol.
Borrowed static results keep that protection until copied or no longer used.

The concurrent frame must cover every other thread's owned storage as well
as the caller's. An import with no explicit need is otherwise callable
concurrently. The [foreign-admission decision](../issues/threading-foreign-imports.md)
therefore requires an explicit concurrency contract before an import is
admitted to threaded code. A serialized default or mandatory classification
are options; a reason string alone does not establish synchronization.
Serialization must cover families of conflicting functions and retained
static results, and does not solve owner-thread affinity by itself.

Thread-local error state is not fiber-local. Wrappers capture errno immediately
after a relevant failing call, before yielding or calling anything that may
overwrite it, and return an ordinary error value. Fiber confinement prevents
cross-thread reuse of cached TLS addresses; future migration would require
revalidating that backend assumption too.

## Model, trust, and backend work

The compiler checks ordinary library contracts and ownership evidence. The
new concurrent boundaries are proposed trusted std declarations, with
backend support where actual atomic or thread operations are emitted.
The core does not recognize Rc, Arc, locks, or access groups by name.
Any necessary general permission-container or Scope change is separately
specified and modelled; it is not smuggled in as a library theorem.

Extend the operational model to partition resources over threads, heap,
invariants, handoffs, and results. Prove or explicitly assume preservation
of validity, storage agreement, provenance, and nonconflicting access at
each boundary. Existing sequential proofs are components, not a concurrent
soundness proof.

The desired result has two parts: erasing checked code yields no conflicting
unsynchronized ordinary accesses, and admitted targets refine the resulting
race-free SC behavior. A single-step interleaving interpreter that never
records access overlap or happens-before cannot establish the first part
merely by completing every run. The model needs an explicit race predicate,
access histories/happens-before, or an equivalent instrumented semantics.
Test it with a deliberately racing unchecked program that the model detects.

SC source semantics require a documented backend connection. C lowering
uses actual atomic operations, not volatile or ordinary accesses. Native
thread/foreign contracts supply their stated synchronization. Cranelift
must implement the same admitted semantics or reject the feature. Erasure,
specialization, and optimization must preserve synchronization. Weaker
memory orders require a separate record and verification effort.

Admission distinguishes specified, assumed, tested, and proved. Prototype
rules may be labelled assumed through an accepted record and trust-inventory
update; litmus tests are not semantic proofs. No such admission occurs in
this proposal. The ledger probes likewise do not establish a Lean theorem.

### Candidate trusted boundaries and staged admission

The following is a candidate inventory, not a change to TRUST.md:

| Boundary | Contract that must be admitted | What could discharge it |
|---|---|---|
| Native try_spawn / try_join | Publish one owned entry; preserve it on failure; fresh completion right; once-only result/visibility and allocator-correct cleanup | Concurrent operational model and each OS adapter |
| Child root authority, if offered | Explicit subset of reachable parent roots; no arbitrary root creation | Root-grant/reach model, including nested threads and foreign entries |
| static-mut acquire / release | Atomic exclusion and publication with Globals gating acquisition | Concurrent extension of the existing trusted static rules |
| Synchronous scoped entry / spawn / join, if offered | Borrowed N retained until all child access and results are restored on every returning path | Lifetime interpretation and structured completion protocol |
| Mutex lock / unlock, if assumed first | Fresh guard gets full payload authority; matching unlock returns it; live accessor prevents unlock; storage remains live | Concrete atomic-word protocol |
| RwLock read/write acquire / release, if assumed | Compatible read fractions or one writer, exactly-once tickets, no early reclamation | Reader/writer protocol over admitted atomics |
| Arc create / increment / release, if assumed | Matching handle fractions, nonwrapping count, exactly one final payload/allocator owner | Count and reclamation protocol |
| Keyed-cell access, if selected | Typed payload access only while the matching Access borrow is held | A dedicated ownership interpretation or a checked ledger |
| Atomic invariant step, if selected | Actual outcome controls resource transfer; invariant restored; no reentrant opening | Restricted invariant semantics and backend refinement |
| Fiber resume and OS wait/wake adapters | Owner/Abort contract, exclusive resume, storage stability, no lost or stale authority | Context-switch and platform-specific adapter contracts |

The [primitive-admission decision](../issues/threading-primitive-admission.md)
chooses whether lock/count contracts are first assumed in the trust inventory
or must be derived before use. Recommend narrow assumed contracts for an
initial implementation, each with a named discharge obligation and tests;
this is not permission to insert assumptions into this PR. Generic invariant
semantics is required before claiming the checked derivations, not before
writing an owned-thread implementation or accepting a separately trusted lock.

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

## Verification and implementation order

| Area | Required checks |
|---|---|
| Erased ledger | Permission-bearing logical entries; recursive collection; dependent indices; mixed payload types; extraction/restoration; no lost or duplicated entries; no runtime ledger allocation after erasure |
| Access | Conflicting shared/mutable borrows; live accessor result; group handoff; handles without authority; direct and indirect attempts to self-seal the access permission |
| Allocators | Wrong identity rejected; two handles of one identity; allocator capability absent on final release; explicit completion-storage cleanup |
| Thread lifecycle | Startup rollback; child finishes before spawn returns; fresh exactly-once join; visibility; recoverable-error ownership; no implicit detach; recursive fork/join with explicit authority |
| Root authority | No implicit worker roots; subset-only child grant if selected; nested/foreign entry reach; absent Abort/Heap/Host/Globals; no arbitrary capability duplication |
| Four patterns | Owned buffer return; disjoint mutation and reassembly; read-fraction return; shared mutation; reject overlapping writes and early reclamation |
| Scope | Pinned-root nonescape; shares minted through borrow; missing share at each exit form; cross-file predicate opacity; diagnostic at user exit; loops; existential/foreign/invariant escape; zero count is not worker termination |
| Invariants | Success/failure branch resources; no logic-only opening or recursive access; restricted bodies; liveness and retirement; stale-current-value claims rejected |
| Locks/counts | Mutual exclusion; reader fractions; final count transition; reduced-limit overflow; live payload read during clone; linear payload replacement; final release exactly once |
| Wait/queues | Wake-before-park; spurious and late wake; close with pending linear messages; cancellation/completion races; stale generations; stable wait storage |
| Fibers/FFI | Off-thread resume abort before switching; owner-ID reuse; no foreign inline resume; foreign static-result lifetime; errno captured before yield |
| Backends | Atomic layout/alignment and ordering; unsupported-target diagnostics; optimized builds; runtime synchronization survives erasure; source/core/backend agreement |

Use deterministic scheduling hooks and barriers for races, small-state
interleaving exploration for protocols, and stress tests as additional
evidence. Available C sanitizers do not validate Cranelift instrumentation
or erased resource accounting. Negative tests must fail for the intended
rule, not for unsupported syntax or an unrelated missing declaration.

Prepare separate admission RFCs before implementing these slices:

1. Owned spawn/join and patterns 1–3, with the concurrent transfer model,
   root-authority contract, foreign admission, and static-mut changes.
2. Closure-scoped threads if their borrow/completion contract is selected.
3. Explicitly assumed Mutex/Arc operations and typed channels, if that trust
   policy is selected; otherwise this slice waits for their derivations.
4. Keyed access and Rc, after choosing a ledger or typed-cell construction.
5. General atomic/invariant semantics and checked derivations that discharge
   the assumptions in slice 3. Investigate this in parallel with earlier work.
6. Local-fiber scheduling and wait/wake integration. Direct using-based
   sharing and its exit predicate can proceed independently of closure scopes.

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

Runtime performance and memory-order optimizations follow measured,
verified implementations. General heterogeneous pools, Weak, automatic
cycle collection, and stackless lowering remain separate work.

## Options and decisions

| Decision | Recommendation | Cost or alternative | Tracked by |
|---|---|---|---|
| Transfer/sharing | Operation contracts; erased Access independent of allocation | Structural classes need transitive checks; every trusted contract must justify transfer and concurrent shared use | [transfer](../issues/threading-transfer-contracts.md) |
| Worker roots | Investigate explicit subset-only child-entry grants | Indexed fractional roots or owned transfer only; no implicit worker bundle | [roots](../issues/threading-root-authority.md) |
| Job result contract | Validate named jobs first | Opaque post plus lemmas, proof-carrying dependent Out, or a minimal wrapper; closure inference unresolved | [jobs](../issues/threading-job-contracts.md) |
| Ledger representation | Compare a checked collection with typed keyed storage | General type hiding may need stratification; keyed access is a new assumption | [ledger](../issues/threading-erased-ledger.md) |
| Scoped work | Investigate the closure-held borrow first | Direct using syntax may use an exit predicate; branded shares need a complete escape argument | [scope](../issues/threading-scope-exit-condition.md) |
| First lock/count implementation | Narrow assumed contracts with discharge obligations | Derive-first delays shared mutation; no new trust is accepted in this record | [primitives](../issues/threading-primitive-admission.md) |
| Shared invariants | Restricted bodies and atomic proof steps | Mechanism and spinlock derivation still to specify; unrestricted opening excluded | [invariants](../issues/threading-concurrent-admission.md) |
| Initial ordering | SC only | Weaker ordering needs separate source/backend semantics | [ordering](../issues/threading-memory-order.md) |
| Fiber execution | Local scheduler ownership and transferable wakes; specify the confinement boundary | Owner checking addresses execution, not lifetime; remote owning handles need additional accounting | [affinity](../issues/threading-fiber-affinity.md) |
| Unscoped cycles | Explicit leak capability at mode entry and abandonment | Capability source must be specified; no automatic collector | [leak authority](../issues/threading-leak-capability.md) |
| Leak-mode payloads | Specify actual cleanup/holdings admissibility | Discard can hide linear fields behind Drop; neither Discard nor ?Discard alone is a leak rule | [payloads](../issues/threading-leak-payloads.md) |
| Cleanup | Explicit allocator identity and capability | Stored cleanup authority or a retirement package | [reclamation](../issues/threading-reclamation.md) |
| Foreign code | Explicit concurrent admission before threaded use | Serialized default or stronger existing trust statement; neither a string nor per-function tokens suffice | [foreign imports](../issues/threading-foreign-imports.md) |
| Matching permissions | Keep current explicit selection until the contracts decision is accepted | PR #46 owns the fungibility/lookup decision; reconcile this study with its eventual rules | [integration](../issues/permission-interchangeability.md) |

## Rules

No normative rules are added by this study. Future admission RFCs must
identify exact changes and paired examples in the relevant areas below.

| Existing rules | Intended specification work |
|---|---|
| types.logical, types.struct.dependent, perm.fields | Resolve erased collections and heterogeneous packaging without treating snapshots as ownership |
| perm.rules, mem.frac, mem.cell.owns | Define access-ledger and concurrent-invariant interpretation with real memory authority |
| mem.alloc.guarantees, mem.alloc.sys | State the explicit leak exception and allocator-taking reclamation contracts |
| ops.using, ops.using.key, core.check.enter.token | Retain root confinement; extend generated exits only if that option is accepted |
| logic.fn.opaque, logic.hole | Specify evidence or reduction for an accepted exit predicate; no implicit lemma search |
| life.rules | Interpret shared borrowed Needs across workers; admit a counted-liveness bridge only for a share-based design |
| fn.closure.move.interface, fn.closure.move.needs, gen.assoc | Specify job result contracts, closure adaptation, and scoped Needs |
| fn.contract.discharge, perm.state.choose | Keep explicit selection now; change only through the separate agreement-law decision |
| static.mut.acquire, static.mut.release | Concurrent acquisition and visibility |
| trust.import.all-trusted, trust.import.state | Concurrent frame, hidden-state protection, affinity, and explicit foreign admission |
| mod.std.trusted | Record the accepted trusted thread/atomic/affinity boundaries and their assumptions |
| TRUST.md: assumed.c-contracts, trusted.statics | Update assumptions for foreign concurrency and atomic global acquisition |
| Chapter 12's table and What works without them | Move only accepted features out of deferred; preserve ordinary shared-borrow stability; shared-mutable targets need separately deposited authority |

The admission PR must update the specification, trust inventory, and decided
examples together. Build work follows that accepted design in a separate PR.
