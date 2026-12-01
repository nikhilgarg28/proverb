# Threads, access permissions, and shared ownership

- **Status:** proposed
- **Tracks:** [native threads](../issues/threads.md)
- **Open decisions:** [erased ledger](../issues/threading-erased-ledger.md),
  [scope exit condition](../issues/threading-scope-exit-condition.md),
  [concurrent admission](../issues/threading-concurrent-admission.md)

## Problem and scope

Two workers should be able to process separate parts of a buffer, read the
same immutable data, or update a shared queue without duplicating memory
authority. A local fiber scheduler also needs notifications from other
threads without allowing those threads to resume its stacks.

The proposal separates storage allocation, access authority, execution
affinity, and retirement. The following sketch illustrates the boundary;
the APIs in this record are proposed contracts, not implemented declarations.

```proverb
let job = spawn(&mut runtime, &mut allocator, move || {
    process(&mut buffer);
    buffer
});
// On successful spawn, the caller no longer owns buffer.
let buffer = join(&mut runtime, &mut allocator, job);
```

The complete API must handle startup failure by returning the original job.
Examples below omit routine error handling only where it is not the point
being illustrated.

This record specifies the intended native-thread model, its library
contracts, and the work needed to admit it. It proposes no coroutine
transformation, suspension effect, Migration capability, or general Pin
facility. Fibers execute only on their creating OS thread. Transferable
stackless computations remain separate future work.

Nothing here adds a trusted declaration or changes an accepted rule. The
current specification remains authoritative. In particular, the erased
ledger, concurrent invariant interpretation, and revised scope contract
must be resolved before their implementations are claimed sound.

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

This is a proposed soundness argument, not a claim that an arbitrary
existing library becomes thread-safe unchanged. Every trusted operation,
accessor, cleanup path, and foreign binding must respect this discipline.
Moving a reference still requires its backing storage to remain alive.
Thread safety cannot be obtained by erasing a hidden obligation.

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

The ledger's intended construction has two parts:

- A user-defined resource with an authoritative map of live control blocks,
  counts, and outstanding fractions. Handles own compatible fragments.
- A linear logical collection of real permissions: the full count-cell
  authority, a positive payload reserve fraction, allocation and layout
  authority, and a proof relating these entries to the accounting map.

A borrowed fragment can establish membership only through the applicable
resource validation rule and its distinctness conditions. A map of
snapshots is not a collection of actual memory permissions.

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

### Non-atomic reference counting

Each Rc handle owns a positive payload read fraction and a count fragment.
The ledger retains a positive reserve fraction. Their fractions sum to the
whole payload authority, and the runtime count agrees with the number of
live handles, including handles in queues or other cells.

```proverb
// Proposed methods of Rc<a, d, T>, with T: ?Discard.
fn get(&self) -> &T;

fn clone(&self) -> (other: Self)
    needs(&mut Access(d))
    gives(@(other.identity === self.identity));

fn release<A: Allocator<a>>(self, allocator: &mut A) -> Option<T>
    needs(&mut Access(d));
```

get borrows the handle's payload authority. Its result keeps that handle
borrowed, so it cannot be released while the reference is live. It does not
borrow Access(d). This avoids blocking unrelated count operations while a
payload is read.

clone obtains the new fraction from the ledger's reserve; it does not
mutate or duplicate the fraction in its shared-borrowed receiver. It
increments the runtime count and creates exactly one matching fragment.
release consumes a handle, returns its fraction, and decrements the count.
The final release assembles full payload authority, takes and returns the
actual T, and reclaims the control allocation using allocator a. A nonfinal
release returns None. No release silently discards a linear T.

Count overflow must not publish a wrapped count. Failure must preserve
ownership or abort before an invalid state becomes observable.

### Interior mutation

```proverb
// Proposed methods of Cell<d, T>.
fn get(&self) -> T where T: Copy
    needs(&Access(d));

fn replace(&self, value: T) -> T
    needs(&mut Access(d));
```

An accessor returning a reference into the mutable cell keeps its access
permission borrowed for that reference's entire use. Replacing or freeing
the referent while that borrow is live must fail to check. Rc::get does not
remove the requirements of interior-mutable objects stored inside T.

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

The worker is an explicit runtime service context. A borrowed service cannot
escape its call as an ordinary stored borrow. Thread-affine operations on
it retain their owner checks even if a first-class reference reaches it.

spawn(runtime, allocator, job) returns either a linear Join<a, J> or the
complete original job on startup failure. The allocator supplies completion
storage; a caller-provided-storage variant may be added separately. No
ambient System allocator is assumed.

join consumes completion authority and returns J::Out with J::post applied
to the entry snapshot and result. It also reclaims join storage through an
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
    needs(r: &Range<u8>(p.addr, 0, n, 1/2))
    gives(@(yes == (forall |i: Nat| i < n
        ==> r.values[i] === snap(0u8))));
```

These use Chapter 9's abbreviated address notation. All operations preserve
logical cell identity, including zero-sized slots, reused addresses, and
retyped views. Equal addresses alone never justify merging authority.

## Scoped work and retirement

Scoped sharing has a root tied to an existing using hold. The core already
pins the token: it may be borrowed, but only the matching exit may consume
it, and it cannot be stored in a value. An ordinary movable retirement token
would be insufficient because it could be hidden in its own shared graph.

The proposed root owns the authoritative component of a counted-shares
resource. Minting and returning movable fragments borrows that root by
&mut and updates its outstanding-count state. The pinned token itself is
never split or passed by value. A share justifies continued lifetime only
through the admitted resource/lifetime interpretation; it does not grant
access to arbitrary memory.

The interface needs an exit predicate, sketched as:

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

Existing scopes would implement the predicate as true; this does not assume
that default interface method bodies already exist. A sharing scope requires
zero outstanding shares and its other restoration obligations. Every
generated exit, including return, break, continue, and ?, must prove the
predicate. Compiler interface recognition and generated-call plumbing need
updating; the core must continue enforcing the existing pinned-token rule.
The exact generic contract and model change are an open decision.

An early ? with outstanding shares is rejected unless its path first
restores them. Returning borrowed access and terminating a thread are
different: Join separately accounts for completion and the result. A scope
must not use a zero access count as evidence that an OS thread has exited.

The alternative is a closure API that receives owned lifetime authority and
returns it whole. It avoids changing Scope, but still needs any admitted
fractional-lifetime rule, and return/? then leave the closure rather than
the enclosing function.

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

Scoped ownership cannot have its mandatory root laundered through the leak
path. Precisely which obligations may be admitted into leak-permitting
ownership is part of the concurrent-admission decision.

For Access-backed objects, the unscoped mode must define a consuming,
explicitly leak-authorized abandonment path for a nonempty ledger. Normal
retirement always requires the ledger empty. Merely authorizing construction
must not silently make every Access(d) discardable.

An erased ledger cannot drive runtime traversal of unknown allocations.
Bulk allocation or a runtime registry could support other reclamation
strategies; neither is the access model. Freeing a region's bytes does not
consume arbitrary linear payloads, revoke live read authority, or correctly
finish suspended fibers. Automatic cycle reclamation is excluded from v1.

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

## Mutex, RwLock, and Arc

### Mutex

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

The first implementation is an inline atomic lock word with a checked
library protocol. It allocates no control block merely to construct the
mutex. The word remains stationary while borrowed by users or waiters.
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

A fiber executes only on its creating thread. Its handle may travel as inert
data. resume checks a non-reusable owner identity before any context switch
or thread-affine access and aborts on mismatch. Numeric OS thread-ID reuse
must not satisfy this check. Exclusive resume authority and running-state
checks still prevent simultaneous or reentrant resume.

A transferable wake handle queues notification to the owner and never
resumes a foreign fiber inline. finish of a completed fiber need not be
affine when its result and remaining stack/cleanup contracts permit it.
Normal thread completion must not abandon live fibers and linear stacks.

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
publication. A correct flag alone does not justify operations on an affine
payload. Audit immutable globals as well when their admitted contents expand.

Every trusted C contract must describe hidden state, concurrency,
reentrancy, and returned-pointer lifetime. Conflicting operations on one
foreign resource use the same access group or synchronization protocol.
Borrowed static results keep that protection until copied or no longer used.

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

## Verification and implementation order

| Area | Required checks |
|---|---|
| Erased ledger | Permission-bearing logical entries; recursive collection; dependent indices; mixed payload types; extraction/restoration; no lost or duplicated entries; no runtime ledger allocation after erasure |
| Access | Conflicting shared/mutable borrows; live accessor result; group handoff; handles without authority; direct and indirect attempts to self-seal the access permission |
| Allocators | Wrong identity rejected; two handles of one identity; allocator capability absent on final release; explicit completion-storage cleanup |
| Thread lifecycle | Startup rollback; child finishes before spawn returns; exactly-once join; visibility; recoverable-error ownership; no implicit detach |
| Four patterns | Owned buffer return; disjoint mutation and reassembly; read-fraction return; shared mutation; reject overlapping writes and early reclamation |
| Scope | Pinned-root nonescape; shares minted through borrow; missing share at each exit form; zero count is not worker termination; temporary cycle repaired before exit |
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

Implement in this order: ledger expressibility and scope contract; owned
spawn/join and restoration examples; admitted atomic/invariant semantics;
locks and counted ownership; channels and local-fiber wake integration.
Runtime performance and memory-order optimizations follow measured,
verified implementations. General heterogeneous pools, Weak, automatic
cycle collection, and stackless lowering remain separate work.

## Options and decisions

| Decision | Recommendation | Cost or alternative | Tracked by |
|---|---|---|---|
| Access model | Erased Access(d), separate from AllocId | Runtime arenas provide bookkeeping but couple unrelated concerns; automatic transfer classes need a different structural/semantic mechanism | [admission](../issues/threading-concurrent-admission.md) |
| Ledger representation | Checked logical collection, if expressible | Homogeneous/closed-sum ledger first, general existential packaging, or a separately admitted pool rule | [ledger](../issues/threading-erased-ledger.md) |
| Scoped exit | Associated exit predicate; preserve pinned root | Closure scope avoids the interface change but changes early-return ergonomics | [scope](../issues/threading-scope-exit-condition.md) |
| Shared invariant model | Restricted bodies and atomic proof arguments | Exact interpretation of nesting/recursion and retirement must be admitted; unrestricted opening is excluded | [admission](../issues/threading-concurrent-admission.md) |
| Initial ordering | SC only | Weaker ordering is a separate semantic project | [admission](../issues/threading-concurrent-admission.md) |
| Fiber execution | Owner-checked resume, abort on mismatch | Static non-transferable classifications are more invasive; migration is deferred | [admission](../issues/threading-concurrent-admission.md) |
| Unscoped cycles | Explicit leak capability at ownership-mode entry | Scoped retirement remains mandatory; no automatic collector in v1 | [admission](../issues/threading-concurrent-admission.md) |
| Cleanup | Explicit allocator identity and capability | Automatic cleanup wrappers need their own owned capabilities; deferred reclamation is optional later work | [admission](../issues/threading-concurrent-admission.md) |

## Rules

No normative rules are added by this proposed record. On acceptance, the
following existing areas need coordinated changes and paired litmus cases.

| Existing rules | Intended specification work |
|---|---|
| types.logical, types.struct.dependent, perm.fields | Resolve erased collections and heterogeneous packaging without treating snapshots as ownership |
| perm.rules, mem.frac, mem.cell.owns | Define access-ledger and concurrent-invariant interpretation with real memory authority |
| mem.alloc.guarantees, mem.alloc.sys | State the explicit leak exception and allocator-taking reclamation contracts |
| ops.using, core.check.enter.token | Specify/check the exit predicate while retaining root confinement |
| life.rules | Admit any counted/fractional liveness bridge needed for scoped workers |
| static.mut.acquire, static.mut.release | Concurrent acquisition and visibility |
| mod.std.trusted | Record the accepted trusted thread/atomic/affinity boundaries and their assumptions |
| Chapter 12's deferred-feature table | Move only the accepted portion out of deferred status |

The admission PR must update the specification, trust inventory, and decided
examples together. Build work follows that accepted design in a separate PR.
