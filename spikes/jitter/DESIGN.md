# Jitter design

Jitter adds an on-demand execution path to an object-producing compiler. A compiler adapter supplies verified erased bodies, and a synchronous backend emits ordinary relocatable objects. This first cut is a separate Rust crate, with a tiny fixture language in place of Proverb.

## Boundaries

```
             immutable program, declarations, input digests
                                 |
  application thread     LLJIT entry and stable public call stubs
                                 | first call to a private body
                                 v
  shard owner          bounded demand / prefetch mailboxes
                       pending[native key] -> waiting requests
                                 |
               native hit -------+-----> object bytes
                                 | miss
               erased hit -------+-----> bounded CPU pool -> object
                                 | miss
                 compiler mailbox -> checked IR -> bounded CPU pool
                                 |
  application thread    ORC object layer relocates and resolves
                        future calls go through the populated stub
```

- Each run pins an immutable host snapshot. The entry and every named callee have separate public call symbols and private implementation symbols. Generated objects refer to call symbols. Resolving those symbols creates lazy stubs and does not force callee bodies. This avoids dependency recursion when linking mutual calls. No code patching or RWX buffer management belongs to Jitter.
- One OS thread owns each shard's current-thread Tokio executor and pending map. The multithreaded Tokio host runs the compiler service and provides the bounded blocking work pool. Hash the stable symbol name for ownership and the complete native identity for coalescing. Never hold shard state across an await. A failed task must wake every waiter and allow a retry.
- Foreground demand outranks queued prefetch. Work already running is shared. No preemption. If a caller disappears, shared work may still complete and populate the cache. The compiler uses bounded requests and a fresh oneshot reply per request. An adapter must return a complete body or an error and must never wait on code generation for a callee.
- ORC owns executable allocations. The application executes on a plain thread, never on a Tokio worker. Its callback may block on a shard. Shards never call into ORC. One LLJIT instance per snapshot lifetime, with repeated calls inside the same instance. Independent snapshots can share immutable object bytes. Retiring an instance retires all its addresses together.
- KV values are portable within a matching build identity. Never persist linked addresses. A native hit bypasses even IR decoding. An IR hit bypasses the compiler. A changed code generator invalidates native artifacts alone. Exact source, compiler identity, environment, symbol and format version identify IR. Add the target, ABI, backend identity and settings for native. The fixture uses one fixed signature and no inlining. A real compiler must supply a conservative environment digest that covers transitive proof inputs, declarations, layouts, build configuration and any embedded callee implementation. Cache keys cannot validate those dependencies on the compiler's behalf.

## Sharing executable code across tests

```text
watcher or language server ── warm(changed functions) ──┐
                                                        v
host                    bounded artifact service and shared cache
                            ^                  ^
                   prelink  |                  | lazy requests
                            |                  |
one template per revision   LLJIT              |
                           /     \\             |
                   fork   /       \\ fork       |
                        test A    test B ──────┘
```

The reusable unit is a growing ORC image for one immutable snapshot. A pool owns an execution semaphore. It can prepare multiple images from different snapshots, and all of them share that semaphore. Waiting tasks consume a future and their arguments. They acquire a permit before allocating a test socket or starting a process. A caller can impose a separate queue deadline by wrapping the entire run future in a timeout. The CLI schedules one future per case and reports in input order.

The template starts via exec of the matching Jitter executable before Tokio starts. Its private control socket receives limits, timing options and the names explicitly selected for prelinking. It starts with a single ORC definition generator. The template can start with zero application symbols. On lookup of an entry, explicit root, promotion target or imported call symbol, the generator batches unresolved Jitter names into a declaration query to the host. The host checks membership against the pinned snapshot. The generator defines a private materialization unit and lazy public call gate for each recognized function. Unknown names remain unresolved, including those on untaken branches. Only prelinking, promotion or calling a function requires its body. The in-process path uses the same generator with a local resolver. The host supplies ELF objects on demand using its own pinned program, compiler, backend and cache. Only symbol names and native objects cross this boundary, plus control metadata, results and optional timing records. The host limits frames and individual objects to 64 MiB. It sends no source, IR or callable addresses.

The template never calls a guest. With no pending callbacks, one OS thread and no asynchronous LLVM work, it waits for a new socket descriptor per test. The host passes the descriptor over a Unix socket with SCM_RIGHTS. Only this dedicated process calls fork. The child inherits the prepared pages at their original addresses through Linux copy-on-write. Its private lazy call stubs may still resolve on first use, but a prelinked body needs no new object request or relocation. Writes, newly linked bodies and stub updates are private to the child. By default the host also arranges a separate parent link after each successful child fault.

Before receiving a call, each child sends the host a pidfd for itself. The host can signal the exact child on a deadline or dropped future without racing numeric PID reuse. Until the handshake completes, cancellation closes the call channel. The template auto-reaps children. Each child asks Linux to kill it if the template exits. The host holds the slot through successful exit and signals failed or cancelled runs on teardown. On an unresolved lazy call the worker reports the error and exits immediately. A trap can close the result channel abruptly. Healthy siblings keep running. Dropping the last image handle stops and reaps its template. If the template dies, prepare a new image or obtain a replacement from the image cache. Jitter never silently retries a potentially effectful case.

The worker is a crash and address-space boundary for trusted native code. It has the user's OS privileges. File, network, stderr and external side effects are outside copy-on-write. The test ABI must not create threads or descendants. The per-process address-space budget includes the linked image and shared libraries. It is independent of cache budgets, aggregate physical memory and host compiler work. Native execution is currently limited to the supported Linux target and unary C ABI. A language adapter can wrap its test entries in that ABI and supply its own opaque erased encoding. Arbitrary signatures, runtime imports and hostile guest sandboxing remain open.

## Parent promotion

Compiling, linking and executing are separate events. The host retains a reference to the exact object supplied to a child until that child's ORC lookup reports Ready. The worker sends a one-way Ready message before the body runs. A symbol that failed to compile or link never reaches the queue. A later error in a different symbol does not undo earlier successful links. As long as this ABI is single-threaded and all imports go through lazy gates, a child has only one outstanding object. Parallel materialization would need explicit request IDs.

A bounded host queue (32 messages per template) serializes and deduplicates by symbol within that revision. The first success sends a dedicated promotion socket to the template, which looks up the private body and public gate using that same object. The host skips a second compiler or store lookup even when the store has evicted the artifact. The template clears the operation's log and returns to the fork loop. There is no transfer of child addresses, guest writes or linked pages back into the parent.

Only the single template thread touches the parent's ORC session. At a fork boundary each promotion is either complete or has yet to start. Existing children keep their previous view and may fault on the same symbol. Later children inherit the linked body. The guest never waits for a promotion acknowledgement, although saturated queues can delay subsequent requests and the template cannot fork during a link. A template can run out of memory as more bodies arrive. A failed promotion is surfaced by the barrier, and the image cache can retire an unhealthy template. No guest case is replayed.

`flush_promotions()` waits for notifications submitted before the barrier. The CLI drains after each batch. `faults` counts reported successful private links, including duplicates. `linked` lists confirmed additions to this parent. `elapsed_ns` is host wall time inside first-time promotion operations, including transport and any template contention. The optional detailed trace labels parent links `promotion`, distinct from child `lazy` waits and initial `prelink` work. The sum of these concurrent durations is not suite wall time. Crashes, cancellation and dropping an image can discard undelivered observations. An avoided-fault count requires comparison with a matched lazy execution because resolved calls have no counter.

## What the host needs from a compiler

The worker has no index of the full program. Its protocol needs a batch membership check and an object request by name, both scoped to the same immutable revision. For example, a test from revision A may reach a helper for the first time after the editor has published revision B. Even if both revisions reuse the caller object, the host must use A to check and resolve that helper. The worker cannot infer the correct revision from a globally cached name. The declaration round trip is additional work on first reference. It can overlap neither the lookup that needs it nor the relocation that triggered it.

Today the host's `Program` provides those lookups, the digest used by the image LRU and enumeration for watch and explicit prelink-all. The edit harness also has a setup-only JSON file of generated sources. Jitter's runtime has no file format requirement for the program. A production adapter could retain an immutable compiler revision handle, resolve names into function identities and compiler inputs on demand, and supply explicit changed symbols for warming. Enumeration could be optional for adapters that support prelink-all. For live images a unique session-scoped revision ID suffices if never reused for new contents. Reusing images across reverts requires canonical identity or explicit equivalence. Disk-resident objects still need complete content and dependency keys regardless of how images are named.

## Many program revisions

`ImageCache` retains a bounded set of templates. The key combines a canonical digest of ordered symbol names, body digests and the declared environment with the service's compiler identity, backend identity, target ABI and image format version. The adapter is responsible for complete dependency identities. Launch policy, roots and worker executable are fixed for a cache instance. No process addresses or linking progress enter the key.

Each cache entry has an asynchronous initialization cell so concurrent requests for the same snapshot share preparation. A lookup moves the entry to the most recent position. Eviction chooses an idle entry in least-recently-used order. Outstanding handles pin their snapshots. At capacity with all slots pinned, callers receive an admission error. Child slots are a separate budget common to every image in the pool. The host routes each case to its matching template before fork. A running child cannot switch its ancestry. The persistent artifact store is the cold tier. Reverting an edit can reuse the entire linked template while it is resident.

## Sharing outside a fork family

`examples/shared_text.py` demonstrates a second way to share code. It takes one real PIC object from the fixture cache and links it into an ELF shared library with a tiny call gate. Each separately launched process maps the same file and provides its own callee via a private writable slot. The loader can relocate private data without dirtying the read-only executable page. The example checks return values, inode, offset and Linux smaps accounting. This is a loader experiment. It has no on-demand publication protocol or general ORC import resolver.

For larger deployments, group stable bodies into content-addressed position-independent libraries. A sealed memfd sent by descriptor can provide the same backing without a persistent file. Keep code and immutable constants shareable, and keep binding tables, TLS, mutable globals and test state private. Use local gates or GOT-based references so no absolute process addresses need patching into shared text. A changed callee only permits reuse of a caller if its codegen dependencies still match. Mark a segment available after finalization and verification, then let each worker map it and update its own bindings. Ordinary ORC relocations can embed process-specific addresses. Simply copying them to shared memory would be incorrect. Measure page density, dynamic loading cost and per-worker memory before adopting a new linker path.


## Watch and revision lifecycle

A watcher can call `Client::warm` with selected functions even when no image exists. Bounded submission feeds the existing low-priority queue and drops returned byte references. Demand can join a pending warm of the same key. The CLI compares source and environment digests across a fixed service configuration. A changed declaration environment conservatively invalidates affected functions. Invalid edits leave the previous successful snapshot available for comparison. Old images keep answering lazy requests against their own immutable manifests. Published objects survive across CLI invocations with `--cache`. Independent processes may duplicate an in-flight compile, and disk capacity and cleanup are still the operator's responsibility.


## Safety and follow-up

A digest detects corruption, not hostile modification. Native code, the store, compiler and backend must be trusted. The in-process fixture ABI is a pure unary u64 function. Failures on the first call poison that session, which discards the result. The isolated path has a nonreturning error stub. Before Proverb integration, require proof admission of the entire executable snapshot, keep its sealed entry token, validate trusted imports, and compare cold, reused, edited and reverted executions against clean builds. A lazy backend must never turn a missing proof into permission to execute.

Disk stores are disposable. Temp-file rename publishes complete records. Cache reads and writes may fail without losing an otherwise valid execution. A future long-running service needs quotas, garbage collection, epoch retirement and backpressure across clients. Existing images never change revisions. Replacing a snapshot rebuilds ORC state. Memory pressure, profile-guided prefetch, multithreaded guest code and multi-process compilation remain separate work.

## What the first implementation actually does

The default service has two owner threads, two bounded mailboxes of 64 slots per shard, up to eight active resolutions per shard and at most two simultaneous synchronous code generators. In process, one thread runs each application snapshot. The application never runs on a compiler or codegen worker. The demo compiler accepts up to 32 queued messages. The program descriptor carries the source for the fixture. A production adapter could instead store a reference to immutable compiler inputs and their validated digest.

Each owner drains completions first, then demand, then prefetch. Saturation backpressures senders. Duplicate work in progress shares a result via per-caller oneshots. This is priority at admission. The compiler receives a priority but the simple channel adapter processes requests in arrival order, and an in-flight prefetch cannot be promoted. Prefetch may starve under sustained load. Active artifact requests time out after 30 seconds by default. This timeout excludes queueing and cannot stop a running native codegen job or guest. A timed-out blocking job holds its CPU permit until it really exits. Closing the service drains admitted requests. Clients must finish guest calls before shutting down.

Memory storage evicts artifacts in insertion order, with a default 64 MiB payload budget, a minimum charge per key, and shared byte slices. Disk mode checks this tier first. It publishes each on-disk record with a temporary file and rename, rejects records above 64 MiB, and checks a BLAKE3 digest of the key and payload. Timely storage errors count as cache misses or lost writes. The cache does not require fsync durability. Disk writes currently complete on the cold path. The budget excludes in-flight buffers, loaded ORC pages, manifests, LLVM allocations and disk usage.

All ORC entry points stay local to one session. The private body name is a linking convention and is exported from its own object for ORC. Materialization hands a copy of the ELF bytes and the materialization responsibility to the object layer. An abandoned unit frees its callback context. After execution the session clears the JITDylib, destroys the lazy-call manager and stubs while symbol names remain alive, then disposes LLJIT. No code addresses cross an epoch.

## Measuring first-use latency

Instrumentation is opt-in per client. A lazy request starts its monotonic clock when ORC enters the body materializer. Once the application receives the object, a second asynchronous lookup subscribes to that same in-progress symbol at LLVM's Ready state. This adds a small observer cost. It forces no other bodies. Every completed lazy event with object bytes satisfies `total_ns = object_ns + orc_ns`, including linker failures. The ORC interval includes registering the observer, copying the object, relocation and notification. The measurement excludes session startup, the initial trampoline before materialization, the final transfer to guest code and the function's own execution. A resolved stub has no instrumentation.

The shard records mailbox wait (including backpressure), native lookup and validation, erased IR lookup, compiler round trip, cache writes, CPU permit and blocking-pool wait, and code generation with object validation. Scheduling, key calculation and handoffs account for the remaining time. The source field distinguishes a native hit, an erased IR hit, compilation and joining an in-flight request. A follower records only its own queue and shared wait until delivery, followed by any link time in its own session. Service counts still account for the underlying work once.

Explicit demand and prefetch stop at the object request and omit ORC time. Summing concurrent requests can count overlapping waits. Use only the lazy rows to estimate cumulative first-use stalls in a single-threaded guest. Errors preserve elapsed time and completed stages. Blocking work still running when a timeout fires can outlive the request and its incomplete stage is omitted. Dropping a pending request future cancels that observation. The CLI drains lazy observations after each run and retains them across runs only for JSON export.

## Future Proverb adapter checklist

1. Replace the fixture grammar and its input identities with an immutable checked Proverb snapshot, retaining the original obligations and entry eligibility. Resolve all symbol names and callable signatures before executing that snapshot.
2. Have the compiler service return a versioned erased function plus referenced layout, constant, dictionary and ABI metadata. Expand the digest inputs to cover the stable identity of each referenced declaration. A source hash alone is insufficient.
3. Implement Codegen with the existing backend's per-function or partition object emission. Route internal imports to stable symbols using shared declarations or linker aliases. Support only an explicit runtime import set. Extend object checks and the host launcher for each real ABI.
4. Compare a cached JIT execution, clean JIT execution and system-linked executable using the same input objects. Exercise failed verification, dependency changes, target changes, recursion, generics, aggregate arguments, statics, foreign bindings and traps. Require the profile's observable semantics across independent code generators.
5. Use the isolated path for effectful tests and extend it with the language runtime contract. Define external side-effect handling, process-tree containment and the sandbox policy before admitting untrusted code.
