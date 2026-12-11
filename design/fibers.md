# Fibers

- **Status:** study

## Summary

This document describes how a Proverb program does many things at once without
Rust's `async`. It covers what a user writes, what the checker enforces, how a
task suspends and resumes, how I/O and failure work, and how the result
compares with Rust async problem by problem.

The design in five statements:

1. **A function that may suspend says so in its contract.** It needs
   `&mut Suspend(k)`, the right of task `k` to give up its thread. Calls stay
   in direct style. There is no `async`, `await`, `Future` or `Pin`, and no
   second family of traits.
2. **A task lives in a scope, never in a value you hold.** It cannot be
   dropped half-run, leaked or detached, and its result is linear. Children
   may therefore borrow from their parent, even from other threads.
3. **Cancellation is a request, delivered through `Result` and acknowledged.**
   Linear values must be handled on the cancelled path, so the checker
   enforces cancel safety. An I/O call keeps its borrowed buffer until the
   kernel is done with it.
4. **Nothing is ambient.** I/O, timers and spawning come from values, as
   allocators do, and the right to reach the kernel starts as a root
   permission in `main`. Every thread runs the same scheduler loop, and a
   runtime is that loop plus a driver for io_uring, epoll or a simulator.
5. **A task's state lives in split-stack records.** A suspended task holds
   only the slots that are live across the suspension, at addresses that never
   move. Each function is compiled once.

Of the 24 Rust async problems catalogued in "Against Rust async", 14 are gone,
2 become compile-time checks, 7 are reduced and 1 remains (starvation, since
there is no preemption). The design adds eight costs of its own.

This is a paper design. Nothing here has been run through Proverb's compiler.
The code follows Proverb's syntax but is a sketch, not checked against the
grammar. The only measurements are the earlier fiber spike's. The sixteen
decisions listed at the end are proposals, and none has been taken. They are
questions for the owner, tracked in [issues/fibers.md](../issues/fibers.md),
and each one taken becomes an RFC. Two names are provisional: `Suspend(k)` for
the token (decision F12), and `Here(t)`, whose own design is still under
discussion.

## The model in one example

An echo server with one task per connection, all on one thread, over io_uring:

```
fn main<t: ThreadId, k: TaskId>() needs(Abort, Heap, Os, Here(t), Suspend(k)) {
    let rt = Runtime::new(Uring::new().or_abort());     // this thread's loop, with an io_uring driver. Needs &Os
    rt.run(move |io| serve(io, 8080)).or_abort();       // the closure runs as this thread's task
}

fn serve<I: Net, t: ThreadId, k: TaskId>(io: &I, port: u16) -> Result<(), IoError>
    needs(&Here(t), &mut Suspend(k), &Heap)
{
    let listener = io.listen(port)?;
    using conns = Scope::local(System);                 // children run on this thread
    loop {
        let conn = io.accept(&listener)?;               // may suspend
        conns.launch(move || echo(io, conn))?;          // one task per connection
    }
}                                                       // leaving the scope waits for every connection

fn echo<I: Net, k: TaskId>(io: &I, conn: Conn) needs(&mut Suspend(k)) {
    let mut buf = [0u8; 4096];
    loop {
        match io.read(&conn, &mut buf) {                // may suspend. The buffer is borrowed, not owned
            Ok(0) | Err(_) => break,                    // closed, failed or cancelled
            Ok(n) => if io.write_all(&conn, &buf[..n]).is_err() { break },
        }
    }
    conn.close_now();                                   // Conn is linear, so every path must end it
}
```

Everything in the rest of this document is visible here.

| In the example | What it means | Section |
| --- | --- | --- |
| `needs(&mut Suspend(k))` | This function may suspend. `io.accept` and `io.read` are ordinary calls, and the contract is the only mark | Suspension |
| `using conns = Scope::local(..)` and `launch` | Tasks are spawned into a scope. Leaving the block waits for all of them, on every path | Tasks and scopes |
| `&Here(t)` | This code stays on OS thread `t`. Children of a local scope run on the same thread and need no synchronization | Threads |
| `io: &I` with `I: Net` | I/O comes from a value. Hand `serve` a different one and it runs over epoll, or in the simulator | I/O |
| `&mut buf` across `io.read` | A borrow lasts across a suspension, and across an io_uring operation | I/O, and where a task's state lives |
| `Result`, `?`, `Err(_) => break` | Errors and cancellation are values on ordinary paths | Cancellation, Failure |
| `conn.close_now()` | A linear value must be consumed on every path, including the cancelled one | Cancellation |

`main` receives everything that cannot be made from nothing. `Abort` and
`Heap` are root permissions today. `Os` is the right to reach the kernel, and
`Uring::new()` needs it. `Here(t)` and `Suspend(k)` are there because `main`
is the first thread's own task. The `io` that `rt.run` hands to the closure is
a reference to the runtime's I/O service: the value that implements `Net`,
`Fs` and `Sleep` over the driver given to `Runtime::new`. That value is the
only way the right to do I/O reaches `serve` and `echo`.

`Os` and the two tokens are proposed additions to what `main` may list.
Whether it lists them in full, as here, or through a shorter form is open.

### Vocabulary

| Word | Meaning |
| --- | --- |
| Task | A sequential computation with its own chain of calls. A thread's own code is a task too |
| Suspend | The running task gives up its thread until it is woken |
| Wait for X | Check X. If it is not ready, leave a waiter with X, suspend, and check again on return |
| Yield | Suspend with an immediate wake, so that other tasks get a turn |
| Wake | Make a suspended task runnable. It never runs the task inline |
| Block | The OS thread itself stops in the kernel, and nothing else runs on it |
| Scope | A block that owns the tasks spawned in it, and waits for them when it is left |
| Driver | The part of a runtime that talks to the kernel: io_uring, epoll, or a simulator |
| Runtime | A thread's scheduler loop together with a driver |

## Suspension

### A capability in the contract

A function that may suspend says so in its contract, the way it says that it
allocates or may abort.

```
fn fetch<I: Net, k: TaskId>(io: &I, addr: Addr) -> Result<Page, IoError>
    needs(&mut Suspend(k))
{
    let conn = io.connect(addr)?;        // may suspend. The token is found in scope by its type
    let page = read_page(io, &conn);     // may suspend
    conn.close_now();
    page
}
```

- **`Suspend(k)` is a permission**, the right of task `k` to give up its
  thread. It is erased at run time. A callee finds it by its type, so call
  sites never mention it.
- **The contract drives code generation.** A function may suspend exactly when
  its contract needs `&mut Suspend` once generic arguments are filled in. Such
  a function keeps its long-lived slots in the task's record. All other code
  compiles as it does today and pays nothing.
- **No trait needs a twin.** `Iterator`, closures and `Drop` already carry
  `Needs` and `NeedsMut` (RFC 0049), so generic code suspends exactly when the
  code it was given does. Recursion and trait values need no boxing, because a
  callee pushes its own record.
- **A plain thread is a task.** A thread's entry receives a `Suspend(k)` whose
  suspension blocks the thread. A library is compiled once and runs under a
  bare thread, under a scheduler with a million tasks, or in the simulator.

```
for page in urls.iter().map(|u| fetch(io, *u)) {     // `map` may suspend exactly when its closure does
    show(&page?);
}
```

### What a suspension means

To suspend is to call `suspend()`, the one primitive that gives up the thread.
The task stops, its thread runs something else, and the call returns after
another party wakes the task or cancellation is raised. Every wait in std is a
library pattern over that primitive, shown under "How it runs".

- **Other tasks may run before it returns.** State shared with them may have
  changed. Borrows of that state must have ended, and facts about it are
  dropped.
- **The task's own data is untouched.** That covers its records, what it owns,
  and what it borrowed from its parent.
- **It may return on another thread**, unless the task is local.
- **Cancellation is seen only here.**
- **It may return early**, on a stale wake. The caller checks its condition
  again.
- **A wake that arrives first is remembered.** "Check, then suspend" therefore
  loses no wake, even across threads.
- **It is never forced.** No task is suspended at a point it did not call.

The converse is the useful half. A function whose contract has no
`&mut Suspend` runs from call to return with no other task of its thread in
between.

### The token

| Part | What it is |
| --- | --- |
| Index `k: TaskId` | The task's identity. Erased, and fixed for the task's life |
| `&mut Suspend(k)` | The right to suspend. Every suspension takes it exclusively, so nothing borrowed from it survives one |
| `&Suspend(k)` | Reading only: a wake handle for this task, its deadline, whether cancellation is raised. Spawning takes this form |
| Logical state | None in the first version. `held: Set<Level>` if locks get levels |
| At run time | Nothing. The task's control block holds its record stack, run state, cancel state, wake hook and a link to its scope. It is found through a context register, not through the token |

- **The token is pinned.** It cannot be moved, stored, or lent to another task
  or thread. A child holding its parent's token could suspend as the parent.
  The confinement rule that enforces this is shared with `Here(t)` and is
  still open.
- **Cancel state is not logical state.** Other tasks set it, so no contract
  can know it. A suspension reports it by returning `Err(Cancelled)`.
- **`Suspend` is one std type for every runtime.** A runtime plugs in through
  the control block's wake hook, which says how to make the task runnable.
  Code that suspends is compiled once, not once per runtime. The hook is one
  indirect call on a slow path.

### Identity in signatures

`k` is a logical generic parameter, written as a lifetime key is. Each call
infers it from the one `Suspend` in scope. It is erased, so it never causes
another compiled copy.

```
trusted "Returns at the next wake of this task, or when it is cancelled"
fn suspend<k: TaskId>() -> Result<(), Cancelled>
    needs(&mut Suspend(k));
```

A stateless token would need no identity. Every context holds exactly one,
tokens cannot cross contexts, and `suspend` finds the running task through the
register, so `Suspend` could be a bare permission like `Abort`. The identity
is for what comes next. State on the token makes two tasks' tokens differ, and
a contract must then say which one it means. Values tied to one task need a
name for it too. Adding an index later would touch every signature that
suspends, so the design starts with one.

```
// Only if lock levels are adopted: the entry is named so that its state can be stated.
fn lock<k: TaskId, T>(m: &Mutex<T>) -> Result<Guard<T>, Cancelled>
    needs(task: &mut Suspend(k), @(forall |l: Level| task.held.contains(l) ==> l < m.level))
    gives(@(final(task).held === task.held.insert(m.level)));
```

If `<k: TaskId>` on every suspending function proves noisy, a short form that
leaves the index out is a separate syntax decision. It would serve `Here` too.

### Why this name

Proverb names its root permissions by what they authorize: `Abort`, `Heap`. A
contract then reads as a list of effects.

| Name | For | Against |
| --- | --- | --- |
| `Suspend(k)` | Says what the function may do. Matches the record design's "call that may suspend". The primitive is `suspend()` | The shared form `&Suspend(k)`, used by `spawn` and wake handles, reads less naturally |
| `Task(k)` | Names the thing. Reads well in the shared form | Does not say what `&mut` permits, and that form is in every signature that suspends |
| `Await(k)` | Familiar from Rust | Implies a future being awaited, and there is none. Brings the keyword's meaning with it |
| `Wait(k)` | Plain English | Blurs the line between suspending a task and blocking a thread |

## Tasks and scopes

A task is created by spawning a job into a scope, and the scope owns it. There
is no future to hold and no handle that can be thrown away.

```
fn both<I: Net, t: ThreadId, k: TaskId>(io: &I, a: Addr, b: Addr) -> Result<(Page, Page), Error>
    needs(&Here(t), &mut Suspend(k), &Heap)
{
    using s = Scope::local(System);
    let ha = s.spawn(move || fetch(io, a))?;      // queued. The parent keeps running
    let hb = s.spawn(move || fetch(io, b))?;
    let pa = ha.join();                           // suspends until that child has finished
    let pb = hb.join();
    Ok((pa?, pb?))
}
```

Writing `ha.join()?` on the first join would not check, because `hb` is linear
and that path would drop it.

- **A task exists only inside a scope.** `using` already inserts the scope's
  exit at every `return`, `break` and `?`, and already pins the scope's token.
  The exit waits for every child.
- **A task cannot be dropped half-run, leaked or detached.** A `Join` handle
  is linear and carries its scope's key, so it must be joined inside the
  scope.
- **Children may borrow from the parent, run concurrently with it, and run in
  parallel**, all three. A child borrows through references lent before the
  scope was entered. Scopes exit in reverse order, so the scope has waited for
  every child before the loan ends.
- **Spawning never suspends the parent.** It needs only `&Suspend(k)`. The
  child is queued and first runs when the parent next suspends. Suspension
  points stay exactly the calls that need `&mut Suspend`.
- **`join` cannot be cancelled.** Cancelling the parent cancels its children,
  and `join` returns what the child returned. A linear result is never lost.
- **A scope is a cancel scope.** `cancel()` reaches every child. As written,
  leaving a scope through `?` waits without cancelling, and an error path
  calls `cancel()` first.
- **The record stack comes from the scope's allocator.** A job with a known
  bound gets its exact size. A job with none goes through `spawn_growable`,
  which needs `&Abort`. A failed spawn hands the job back. `System` is the
  system allocator of the memory chapter, and taking a block from it is what
  needs `&Heap`. Any allocator works, for example an arena per request, and
  the scope holds it until it exits.

```
impl<t: ThreadId, s: ScopeId> LocalScope<t, s> {
    // A child with a result. Its handle must be joined inside the scope.
    fn spawn<J: LocalJob<t>, k: TaskId>(&self, job: J) -> Result<Join<s, J::Out>, SpawnFailed<J>>
        needs(&Suspend(k));

    // A child with no result and no handle. The scope's exit waits for it.
    fn launch<J: LocalJob<t, Out = ()>, k: TaskId>(&self, job: J) -> Result<(), SpawnFailed<J>>
        needs(&Suspend(k));

    // Raise cancellation in every child. Does not suspend.
    fn cancel(&self);
}

impl<s: ScopeId, R: ?Discard> Join<s, R> {
    fn join<k: TaskId>(self) -> R needs(&mut Suspend(k));     // suspends until the child finishes
}
```

### Where children run

The kind of scope decides placement. The same thread is the default, and it
needs no synchronization.

| Scope | Children run | Entry trait | A child may use | Typical use |
| --- | --- | --- | --- | --- |
| `Scope::local(alloc)` | On the spawner's thread, taking turns at suspensions | `LocalJob<t>` | Whatever the parent lends, unsynchronized, and thread-bound values | Concurrent I/O within a request. A task per connection |
| `pool.scope()` | On any thread of the pool. May move at a suspension | `Job` | Only what is safe from several threads | Parallel computation. A shared work queue |
| `pool.each(..)` | One task pinned to each pool thread, with local scopes inside | `LocalJob<t>` for that thread | Its own thread's values | One thread per core |

```
using pool = Pool::start(System, 8, |core| Uring::new());    // 8 OS threads, each a loop plus a driver

pool.each(move |io, core| serve(io, 8080));                   // one thread per core, each running `serve`

using work = pool.scope();                                    // or: any thread, may move
let h = work.spawn(move || crunch(part))?;
let total = h.join();
```

### What a job is

A job is a value that implements one of three entry traits. A `move` closure
implements each of them, as it does `Entry` today.

```
trait Job {                                   // a task that may move between threads
    type Out: ?Discard;
    fn run<k: TaskId>(self) -> Out needs(&mut Suspend(k));
}

trait LocalJob<t: ThreadId> {                 // a task that stays on thread t
    type Out: ?Discard;
    fn run<k: TaskId>(self) -> Out needs(&Here(t), &mut Suspend(k));
}

trait ThreadJob {                             // what an OS thread runs
    type Out: ?Discard;
    fn run<t: ThreadId, k: TaskId>(self) -> Out needs(&mut Here(t), &mut Suspend(k));
}
```

The scheduler binds `k` afresh on every run. `Out` and the job's captures are
fixed before `k` exists, so no value tied to one task can leave through its
result.

## Threads and `Here(t)`

`Here(t)` is the token for the running OS thread, as `Suspend(k)` is the token
for the running task. The two are independent. Having both in scope for a
whole function is what "pinned to a thread" means.

|  | `Here(t)` | `Suspend(k)` |
| --- | --- | --- |
| Says | This code is running on OS thread `t` | This code is task `k`, and may suspend |
| One per | OS thread | Task. A thread's own code is its first task |
| Created at | Thread start | Spawn, and thread start for the thread's own task |
| Held by | The thread's entry, as `&mut`. A scheduler borrows that while it runs tasks, and lends `&` to its local tasks | The task's entry, as `&mut` |
| Used for | Thread-bound values and their drops, same-thread wakes, per-thread I/O rings, blocking the thread | Suspending, and everything built on it |

```
fn ui_loop<t: ThreadId, k: TaskId>(win: &Window<t>, events: &Receiver<Event>)
    -> Result<(), Cancelled>
    needs(&Here(t), &mut Suspend(k))
{
    loop {
        let ev = events.recv()?;       // suspends: needs &mut Suspend(k)
        win.paint(&ev);                // thread-bound: needs &Here(t)
    }
}
```

A thread's own code and a local task can call `ui_loop`. In a task spawned on
a pool scope the call is rejected where it is written, because no `Here(t)` is
in scope. Rust reports the same mistake as "future is not `Send`" at the
spawn. Here the error is at the use, and only for values that really are bound
to a thread.

Where the two tokens meet:

1. **A local task has both for its whole life.** `LocalJob<t>` gives
   `&Here(t)` beside `&mut Suspend(k)`. A `Window<t>` stays usable across
   suspensions, because every one resumes on `t`.
2. **A task that may migrate has no `Here`.** `Job` gives only the `Suspend`.
   A thread-bound value cannot be made, used or dropped there. A short
   thread-bound action goes through `task.on_thread(|here| ..)`, which lends
   `&Here(t)` for a fresh `t` while holding the `Suspend` shared, so the
   action cannot suspend.
3. **Blocking the thread needs `&mut Here(t)`.** A thread's entry has it. A
   scheduler borrows it for as long as it runs tasks, and lends them only
   `&Here(t)`. A blocking system call therefore compiles in plain threaded
   code and is rejected in a task under a scheduler.
4. **A wake on the same thread needs `&Here(t)`.** A `LocalWaker<t>` wakes
   with no atomic operation. A `Waker` usable from any thread pays for one.
5. **A per-thread driver is a thread-bound value.** A single-issuer io_uring
   is a `Ring<t>`, and submitting to it needs `&Here(t)`.
6. **Neither token may be lent to another task or thread.** One confinement
   rule covers both. Which rule is still open.
7. **Lock levels, if adopted, split the same way.** Levels of locks that block
   the thread live on `Here`. Levels of locks that suspend the task live on
   `Suspend`.

```
fn read_file_blocking<t: ThreadId>(path: &Path, buf: &mut [u8]) -> Result<usize, IoError>
    needs(&Os, &mut Here(t));               // blocks the thread in the kernel

// In `main`, before a runtime starts: accepted. `main` holds &mut Here(t).
// In `echo`, under a scheduler: rejected. The task is lent &Here(t) at most.
// There, the call goes to a pool of blocking threads, and the task suspends until it is done.
```

## Cancellation

Cancellation is a request. A cancel scope raises it, every suspension inside
reports it as an error, the code leaves by its ordinary paths, and the scope's
exit waits until it has.

```
fn fetch_within<I: Net + Sleep, k: TaskId>(io: &I, addr: Addr, limit: Duration) -> Result<Page, IoError>
    needs(&mut Suspend(k))
{
    using deadline = io.deadline(limit);     // a cancel scope: after `limit`, suspensions inside return an error
    fetch(io, addr)
}
```

- **A cancel scope has a deadline or a trigger.** Once it fires, every
  suspension inside returns `Err(Cancelled)` at once, and keeps doing so. A
  task that handles one report and carries on meets the next.
- **Code leaves by ordinary `?`.** Every linear value on that path must be
  handled, or the function does not check. That is cancel safety, enforced.
- **A cancelled operation returns what it did.** `send` gives the message
  back. `write` gives the count written.
- **The canceller waits for the acknowledgement** at the scope's exit. An
  in-flight io_uring read therefore keeps its borrowed buffer until the kernel
  confirms.
- **Cleanup that must suspend runs under `shield`**, which carries its own
  deadline. A destructor that suspends is a `drop` whose `Needs` include
  `Suspend` (RFC 0049).

### Opening a cancel scope

A cancel scope is always a `using` block. There are four forms.

| Form | Written | Fires when |
| --- | --- | --- |
| Deadline | `using d = io.deadline(limit);` | The time has passed |
| Trigger | `using stop = Cancel::scope();` and later `stop.fire()` | Any task that holds `&stop` calls `fire()`, which does not suspend |
| Source | `using stop = Cancel::when(&shutdown);` | The source becomes ready: a channel closes, a signal arrives, a child finishes |
| Task scope | `using s = Scope::local(..);` and later `s.cancel()` | `cancel()` is called. It cancels the scope's children, not the caller |

All four work the same way. Entering the block records the scope in the task's
control block. Firing sets the cancel flag and wakes the task if it is
suspended. Leaving the block clears the flag, and that is the acknowledgement.
A deadline is a trigger that the scheduler's timer fires. Firing an outer
scope is seen inside every scope nested in it, and by the children spawned
there.

Only the deadline form asks anything of the runtime. It needs a timer, so
`deadline` is a method of `Sleep`, and that is why `fetch_within` asks for
`I: Net + Sleep`. Entering the scope links a timer entry, which is a slot in
the caller's record, into the loop's timer heap. Leaving it unlinks the entry.
The time comes from the driver's clock, so under `Sim` a deadline runs on
virtual time. The other three forms need only the token.

```
fn serve_until<I: Net, S: Source, t: ThreadId, k: TaskId>(io: &I, port: u16, shutdown: &S)
    -> Result<(), IoError>
    needs(&Here(t), &mut Suspend(k), &Heap)
{
    using stop = Cancel::when(shutdown);     // fires when `shutdown` is ready, for example on SIGTERM
    serve(io, port)                          // from then on, every suspension inside returns an error
}
```

A handle that fires a scope from another thread raises the same lifetime
question as a cross-thread wake handle, and is open.

### Cancel safety is checked

The checker turns a classic lost-message bug into a compile error:

```
// Moves jobs from `inbox` to `out` until cancelled. Returns the job in hand, if there is one.
fn forward<k: TaskId>(inbox: &Receiver<Job>, out: &Sender<Job>) -> Option<Job>
    needs(&mut Suspend(k))
{
    loop {
        let Ok(job) = inbox.recv() else { return None };    // cancelled while empty-handed
        if let Err(unsent) = out.send(job) {                 // cancelled while sending: the job comes back
            return Some(unsent.item);                        // `Job` is linear. Dropping it here would not check
        }
    }
}
```

In Rust, dropping this loop's future while it is inside `send` loses the job,
and no signature shows it.

### Cleanup under `shield`

Once cancellation is raised, every suspension returns `Err(Cancelled)` at
once, so cleanup that has to suspend, such as a flush or a graceful close,
could never run. A shield is a scope that hides cancellation from the code
inside it for a bounded time. Suspensions inside behave normally until the
shield's own deadline passes, and then they report cancellation again. The
deadline is required, so a shield cannot make a task uncancellable. It is
Trio's shielded scope, or Kotlin's `NonCancellable`, with a time limit.

```
fn finish<I: Net + Sleep, k: TaskId>(io: &I, conn: Conn) needs(&mut Suspend(k)) {
    using quiet = io.shield(Duration::millis(200));     // cancellation is not reported inside, for at most 200 ms
    if let Err(back) = io.shutdown(conn) {              // graceful: suspends until the peer has read everything
        back.conn.close_now();                          // the deadline passed. The last resort never suspends
    }
}
```

Every cleanup that suspends has a last resort that does not, so a cancelled
task can always finish in bounded time. The one exception is an operation the
kernel still holds: that wait lasts until the kernel answers.

## Choosing between events

"Whichever happens first" means two different things, and each gets its own
form.

**`select` chooses among sources.** A source is anything a task can wait on: a
channel end, a timer, a join handle, a readiness event. `select` registers
with each, suspends once, and takes from exactly one. The others gave nothing
up, so nothing is lost and nothing needs cancelling. This is Go's `select` and
Concurrent ML's choice. It needs no task and no allocation.

```
let tick = io.timer(Duration::secs(30));
loop {
    match select(&inbox, &tick)? {          // registers with both, suspends once, takes from exactly one
        Either::A(msg) => deliver(msg)?,
        Either::B(()) => ping(io)?,
    }
}
```

**`race`** **chooses among computations.** Each branch is a child task. The
first to finish cancels the rest, the scope waits for them, and every branch's
outcome comes back, since a loser may have finished too.

```
let (a, b) = race(System, move || fetch(io, mirror_a), move || fetch(io, mirror_b))?;
let page = a.or(b)?;                        // each is that branch's own Result. A loser's is usually a cancellation
```

Every started computation is a task that the scheduler runs. Nothing depends
on a parent polling it, and a wake resumes the one suspended task and no
other. Rust's futurelock, where a task stops polling a future that holds a
resource another of its futures needs, has no counterpart.

### Both are library functions

Neither form is a language construct. `select` is a std function over a public
trait, and it is the four-step wait from "How it runs" applied to two sources.

```
trait Source {                                    // contracts left out
    type Item: ?Discard;
    fn try_take(&self) -> Option<Self::Item>;     // take a value if one is ready. Never suspends
    fn register(&self, w: &mut Waiter);           // have `w` woken when a value may be ready
    fn unregister(&self, w: &mut Waiter);
}

fn select<A: Source, B: Source, k: TaskId>(a: &A, b: &B) -> Result<Either<A::Item, B::Item>, Cancelled>
    needs(task: &mut Suspend(k))
{
    loop {
        if let Some(x) = a.try_take() { return Ok(Either::A(x)); }     // check
        if let Some(y) = b.try_take() { return Ok(Either::B(y)); }
        let mut wa = Waiter::new(task.waker());
        let mut wb = Waiter::new(task.waker());
        a.register(&mut wa);                                           // register with both
        b.register(&mut wb);
        let woken = suspend();                                         // suspend once
        a.unregister(&mut wa);
        b.unregister(&mut wb);
        woken?;
    }                                                                  // check again
}
```

`race` is shorter. It opens a local scope, spawns each branch, selects over
the join handles to learn which finished first, calls `cancel()` on the scope,
and joins them all. A join handle is a source whose item is the fact that its
child has finished.

Users can write their own at three levels:

- **A new source**, by implementing `Source` for their type. Built on std's
  waiter list, it needs no trusted code.
- **A new combinator**, such as the first two of five, a hedged request or a
  quorum, written like `select` and `race`.
- **A new wait from scratch**, since `suspend`, `Waiter` and `wake` are
  public.

With no variadic generics, std offers `select` for two to N sources, or a
macro for a nicer form. One part of `race` is not settled: placing the
children's record stacks inside the parent's record, so that it allocates
nothing, needs a way for library code to name a job's record bound.

## State shared by one thread's tasks

Tasks in a local scope run one at a time on one thread and switch only at
suspensions. They can share mutable state with no lock, provided no borrow of
that state is held across a suspension. The checker enforces that.

```
fn record<I: Sleep, t: ThreadId, k: TaskId>(io: &I, stats: &LocalCell<Stats>) -> Result<(), Cancelled>
    needs(&Here(t), &mut Suspend(k))
{
    let s = stats.open();          // borrows the shared state through the token
    s.hits += 1;
    io.sleep(TICK)?;               // rejected: `s` is used below, and a suspension needs the token exclusively
    s.last = io.now();
    Ok(())
}
```

The accepted version ends the borrow before the suspension and opens the state
again after it:

```
    stats.open().hits += 1;
    io.sleep(TICK)?;
    stats.open().last = io.now();  // read afresh: another task may have changed `stats` in between
```

- **Shared state is reached through the token.** A suspension needs the token
  exclusively, so the hold rule (`core.check.accessor`) forbids keeping a
  borrow of shared state across one. Whether the accessor rules can express
  this as they stand is an open question.
- **Facts about shared state do not survive a suspension.** They are
  re-established from the state's own invariants. This removes the "it changed
  while I awaited" bug, which Rust's `await` only hints at.
- **`Rc` and cells work unchanged in tasks.** Their `Access(d)` travels with
  the task. Only values that are truly thread-bound are restricted, through
  `Here(t)`.

`LocalCell` stands for whichever cell type the threading design settles on.

## Where a task's state lives

A task is one heap allocation, and the thread's native stack is scratch space
that tasks use in turn. Nothing of a suspended task is on the native stack.

### What a task is in memory

```
 native stack of the thread         task A, running                 task B, suspended
 (scratch, used in turn)            (one allocation)                (one allocation)

+---------------------------+      +------------------------+      +------------------------+
| scheduler loop            |      | control block          |      | control block          |
| resume(A)                 |      | job and result         |      | job and result         |
+---------------------------+      +------------------------+      +------------------------+
| serve      links, temps --+----->| record of serve        |      | record of serve        |
| handle     links, temps --+----->| record of handle       |      | record of handle       |
| io.read    links, temps --+----->| record of io.read      |      | record of io.write_all |
+---------------------------+      +------------------------+      +------------------------+
| free                      |      | free                   |      | saved links of B's     |
|                           |      |                        |      | three frames, 48 bytes |
+---------------------------+      +------------------------+      +------------------------+
```

Both kinds of stack are drawn growing down the page. `rec_sp` is the line
between a task's last record and the space below it.

Task A is running inside `io.read`, and task B is suspended inside
`io.write_all`. Each of A's native frames keeps its long-lived slots in its
record. When A suspends, its links are copied into its own allocation, as B's
were, and the native stack above the scheduler loop is free for the next task.

| Part of the allocation | What it holds | Size |
| --- | --- | --- |
| Control block | The run state and a "notified" bit, the cancel flag, `rec_sp`, the limit of the record stack, the run-queue link, the wake hook, and the link to the task's scope | A few machine words. About 64 bytes by estimate, not measured |
| The job and its result | The closure's captures, and room for its `Out` | As large as they are |
| Record stack | One record for each active function that may suspend, pushed and popped as frames are. It grows down, and `rec_sp` is its top | With a bound, the largest sum down the chain of calls. Without one, chunks |
| Free space below `rec_sp` | Room for deeper calls. While the task is suspended, its saved links sit here | 16 bytes per frame while suspended |

Nothing else exists per task. There is no native stack of its own, no
state-machine value, and no allocation per wait, per waker or per I/O
operation: waiters and I/O requests are slots in records. In the spike, a
suspended task with a chain four deep took 1,842 bytes against 1,820 for
Rust's future, and a server connection took 4,356 bytes against 3,745.

### One native stack, many record stacks

The native stack is not divided among tasks. It belongs to whichever task is
running, whose frames sit on top of the scheduler loop's frame. The stack that
each task owns is its record stack.

A function that may suspend splits its frame in two. What must survive a
suspension goes into its record. The rest stays native: the two link words
(saved frame pointer and return address), temporaries, and the whole frames of
every callee that cannot suspend. Parsing, hashing or a deep recursion that
never suspends therefore runs on the large native stack exactly as it does
today.

At a suspension, everything native is dead by construction except the links.
The suspension copies those into the task, gives the native stack up, and the
next task's frames overwrite it.

### What the compiler does

The source language gains nothing. For a function whose contract needs
`&mut Suspend`, the compiler does five things. For every other function it
does none of them.

1. **It finds the calls that may suspend.** A call may suspend when the
   callee's contract needs `&mut Suspend` once generic arguments are filled
   in.
2. **It classifies each slot.** A slot that is live across some call that may
   suspend belongs to the record. So does a slot whose address was taken and
   that is still in scope after such a call. Everything else stays in
   registers and native scratch.
3. **It lays out the record.** Slots that are never live at once share bytes.
   Slots that die early sit nearest the callee, so a callee's record reuses
   the bytes of slots that are dead at its call.
4. **It emits each call that may suspend in one fixed shape.** Store the live
   values in the record, set `rec_sp` for the callee, call under a convention
   where the callee preserves no register, then find the record again from
   `rec_sp` and reload what is needed.
5. **It checks the layout.** A checker validates every layout against a
   liveness certificate, and its soundness is proved in Lean (pull request
   111). The layout algorithm is therefore not trusted.

```
fn serve<k: TaskId>(io: &Io, count: u32) -> u32 needs(&mut Suspend(k)) {
    let mut request = [0u8; 2048];
    io.read(&mut request);        // may suspend. Live across it: io, count, and request (lent)
    let size = parse(&request);   // cannot suspend: `size` stays in a register
    let mut reply = [0u8; 1024];
    fill(&mut reply, size);
    io.write(&reply);             // may suspend. Live across it: count, and reply (lent)
    count + 1
}
```

The record holds `count`, `io`, and one 2,048-byte area that is `request`
first and `reply` later: about 2,064 bytes, where a slot each would take
3,088. The emitted code has this shape:

```
serve(io, count):                       // T = the running task, held in the context register
    rec = T.rec_sp - 2064               // push this function's record
    rec.count = count                   // what is live across the next call goes into the record
    rec.io = io
    T.rec_sp = rec                      // the callee's record starts below everything still live
    io.read(io, &rec.area)              // may suspend: no register survives this call
    rec = T.rec_sp                      // find the record again from the task
    size = parse(&rec.area)             // an ordinary call: size stays in a register
    fill(&rec.area, size)               // reply reuses request's bytes
    T.rec_sp = rec
    io.write(rec.io, &rec.area)         // may suspend
    rec = T.rec_sp
    result = rec.count + 1
    T.rec_sp = rec + 2064               // pop
    return result
```

That is all of it under link saving. There is no state machine, no resume
point and no second copy of the function. `serve` stays an ordinary function
with an ordinary call and return, which is why recursion, trait values and
separate compilation need nothing special. `suspend` itself is not generated
code. It is a small runtime routine, described under "How it runs".

The store and reload cost about 0.5 ns per frame at each call that may
suspend, measured in the spike. A task with no bound also checks for room when
it pushes a record, about 1.5 ns per call.

### Why records and not another model

No alternative examined beats this. It is the only model that is dense, keeps
addresses stable, and needs no boxing.

| Model | A suspended task holds | Borrow across a suspension | Recursion, trait values | Verdict |
| --- | --- | --- | --- | --- |
| State-machine values (Rust) | Exactly its live state, nested inline | Needs `Pin` | Need boxing | Rejected. It is the cause of problems 2 to 9 below |
| A native stack per task | A page or more, plus page tables | Free | Free | Fallback only. Too large for a million tasks |
| Movable stacks: grow by copying (Go), or copy frames out at a suspension (Java's virtual threads, the spike's compaction) | Its stack, or its live bytes | Needs a map of every pointer into the stack, or frames restored at their old addresses | Free | Rejected. Proverb keeps no pointer maps, and compaction measured 2.67 µs of user CPU per request against 1.38 µs in the spike |
| Split-stack records | The slots live across a suspension, plus about 16 bytes per frame | Free. Records never move | Free. A callee pushes its own record | Adopted (C11) |

A record stack is also what makes separate compilation cheap. A function that
may suspend is compiled once, as an ordinary function whose long-lived slots
sit in the task. No per-function state type exists to nest, name or
monomorphize.

### Two ways to save control

The records fix where a task's data lives. How a suspension saves the chain of
calls is a separate choice, and there are two.

|  | Link saving (the current design) | Re-entry |
| --- | --- | --- |
| A suspension | Walks the frame-pointer chain and saves each frame's two link words in the task | Each frame stores its resume point in its record and returns a "pending" marker to its caller |
| A resume | Writes the links back and jumps to the leaf | Calls down again. Each frame's resume entry jumps to its saved point and resumes its callee |
| Needs from the backend | Rule B1, a convention that clobbers every register, a check after register allocation, frame pointers, one assembly switch per architecture | Nothing. A pending return is an ordinary return |
| Trust | B1 is a new assumption in the trust model | None added. Values used after a resume must be reloaded for the code to be valid at all |
| Targets | Cranelift and LLVM | Every backend, including C and WebAssembly |
| A call that does not suspend | Store before, reload after: about 0.5 ns per frame, measured | Store before, one predictable branch after. Not measured |
| A real suspend and resume | 206 ns, measured (100,000 tasks, chain 4 deep) | A call and an indirect jump per frame. A guess: near Rust's 432 ns in the same test |
| Code size | Nothing added | A resume entry and a dispatch per function that may suspend |

Both use the same layout rules (L1 to L3) and the same checker, and differ
only below the layout. Control saving is therefore a per-backend strategy.
Re-entry serves the C backend and WebAssembly, which settles C16 without a
native stack per task. The native default waits on a measurement of re-entry
on Cranelift. If it lands close to link saving, dropping B1 from the trust
model is worth a small cost.

### Sizes

- **Every function has a record extent**, and an entry's bound is the largest
  sum down its chains of calls. It is a compile-time constant when recursion
  is bounded and each call through a trait value declares a bound.
- **With a bound**, a child's record stack can sit inside its parent's record,
  so `race` and joins allocate nothing, as Rust's `join!` does. A task can
  live in a static with no allocator. The growth check on each call
  disappears.
- **Without one**, the record stack grows in chunks from the allocator the
  task was given.

### Debugging

A running task is on a real native stack, so debuggers and profilers work
unchanged. A suspended task's records hold its chain of calls, so every task's
stack can be dumped.

## How it runs

Three routines in std carry everything in this section: `suspend`, `resume`
and `wake`. They are trusted, small, and the same under every runtime. A wait
is library code written over them.

Nothing is passed at run time for the token, because it is erased. The token
is the proof and a context register is the data. `resume` points the register
at a task's control block before running it, and holding `&mut Suspend(k)` is
what proves that the register denotes your task. Functions that may suspend
already use that register, since they find their record through it.

### Every wait is four steps

Check, register, suspend, check again. A channel receive on one thread shows
them.

The example is a channel between tasks of one thread. Its two ends share one
piece of state: the items sent and not yet received, and the list of tasks
waiting to receive.

```
struct Chan<T> {                 // one per channel, shared by its sender and its receiver
    items: Queue<T>,             // sent and not yet received
    waiting: List<Waiter>,       // receivers that found `items` empty
}
```

```
impl<t: ThreadId, T> LocalReceiver<t, T> {
    fn recv<k: TaskId>(&self) -> Result<T, Cancelled>
        needs(&Here(t), task: &mut Suspend(k))
    {
        loop {
            if let Some(x) = self.state().items.pop_front() {   // 1. check: no suspension if ready
                return Ok(x);
            }
            let mut w = Waiter::new(task.waker());              // lives in this function's record
            self.state().waiting.link(&mut w);                  // 2. register
            let woken = suspend();                              // 3. suspend
            self.state().waiting.unlink(&mut w);
            woken?;                                             //    cancelled: report it
        }                                                       // 4. check again
    }
}
```

`task` is the name that the `needs` clause gives the token, as a parameter
list names a value. The specification writes `needs(b: &mut Budget(..))` in
the same way. The token is erased, so `task.waker()` passes nothing at run
time. It is a std function that needs `&Suspend(k)` and returns the pointer
held in the context register, which is the address of this task's control
block.

`self.state()` is the channel's shared state: the `Chan<T>` above, lent
through the token until the end of each statement, as any state shared by one
thread's tasks is. `&Here(t)` proves that the caller is on the channel's
thread. The `Waiter` sits in `recv`'s own record, so waiting never allocates.
It is linear and must be unlinked before `recv` returns, so no same-thread
wake handle outlives its wait.

The sender is the other half. It needs only the shared form of the token, so
it cannot suspend.

```
impl<t: ThreadId, T> LocalSender<t, T> {
    fn send<k: TaskId>(&self, x: T) -> Result<(), T>            // a full queue hands the message back
        needs(&Here(t), &Suspend(k))
    {
        self.state().items.push_back(x)?;
        if let Some(w) = self.state().waiting.first() {
            wake(w);                                            // the receiver becomes runnable. It does not run yet
        }
        Ok(())
    }
}
```

Nothing in the machinery knows about channels. A timer, a join handle and an
I/O driver have the same two parts: a place to leave a waiter, and somebody
who calls `wake`. The table follows one message through both halves.

| Step | Who | What happens |
| --- | --- | --- |
| 1 | Receiver | Finds the queue empty, links its waiter, calls `suspend` |
| 2 | `suspend` | Marks the task suspended, saves its chain of calls, and returns into the scheduler loop |
| 3 | Scheduler | Resumes other runnable tasks. With none, it blocks in the driver |
| 4 | Sender | Pushes an item, takes the first waiter, calls `wake` |
| 5 | `wake` | Marks the receiver runnable and queues it. The sender keeps running |
| 6 | Scheduler | Resumes the receiver when its turn comes |
| 7 | Receiver | `suspend` returns `Ok`. It unlinks the waiter, loops, and pops the item |

### Wakers and waiters

A waker names one task. It is a pointer to that task's control block, with no
vtable, no reference count and no allocation. `task.waker()` reads it through
the token, which is why the shared form `&Suspend(k)` is enough to make one.

A waiter is where a waker lives while its task waits.

```
struct Waiter {              // a slot in the waiting function's record. Linear
    waker: ..,               // which task to make runnable: a pointer to its control block
    link: ..,                // its place in the list it was put on
}
```

- **It lives in the record of the function that waits**, so it costs no
  allocation, and its address is stable because records never move.
- **It is linked into a list owned by whatever is waited on**: a channel's
  waiting list, the timer heap, the driver's entry for a descriptor. For
  io_uring the waiter is the request itself, and its address is the kernel's
  user data.
- **It cannot dangle.** A task cannot be dropped while suspended, and the
  waiter is linear, so the waiting function must unlink it before it returns.
- **There are two kinds of waker.** A `LocalWaker<t>` is used on its own
  thread: waking is a plain store and a queue push, and needs `&Here(t)`. A
  `Waker` may be used from any thread: waking is an atomic change of state and
  a nudge to the target thread's driver. How long a cross-thread `Waker` may
  live is open.

For comparison, Rust's `Waker` is a data pointer and a vtable, normally
reference-counted with atomics and cloned into every registration.

### `suspend`, `resume` and `wake`

```
trusted "Returns at the next wake of this task, or when it is cancelled"
fn suspend<k: TaskId>() -> Result<(), Cancelled>
    needs(&mut Suspend(k));

trusted "Runs the task on this thread until it suspends or finishes"
fn resume<t: ThreadId>(task: &mut TaskRef) -> Step            // Step is Suspended or Finished
    needs(&mut Here(t));

fn wake(w: &Waker);                                            // makes that task runnable. Never runs it inline
```

`suspend` takes no runtime and no task as an argument. It finds its task
through the context register, and it gives control back to whoever called
`resume`. That return is the whole tie between `suspend` and a runtime.

Under link saving the three do this:

```
resume(task):                            // called by a scheduler loop
    keep this frame's stack pointer and frame pointer in the thread's scheduler slot
    context register = task
    first run:  call the job's entry. Its frames build on the native stack above this one
    later runs: write the task's saved links back above this frame, and return into the leaf frame.
                That return is `suspend` returning to its caller
    ...  control comes back here when the task suspends or its entry returns  ...
    return Suspended or Finished

suspend():                               // called by the running task
    tcb = the context register
    if tcb.cancelled and not tcb.shielded: return Err(Cancelled)
    if tcb.notified: clear it; return Ok              // a wake already arrived
    walk the frame-pointer chain from here up to resume's frame, copying each frame's
        saved frame pointer and return address to just below tcb.rec_sp       // 16 bytes per frame
    switch the stack pointer and frame pointer back to resume's frame
    ...  resume marks the task Suspended and returns to the loop  ...
    ...  later the loop calls resume(task) again, and execution continues here  ...
    if tcb.cancelled and not tcb.shielded: Err(Cancelled) else Ok

wake(w):
    tcb = w's task
    if tcb.state == Suspended: tcb.state = Runnable; tcb.sched.enqueue(tcb)   // the wake hook
    else: tcb.notified = true                         // still running: remember it
    from another thread: the same steps atomically, and enqueue nudges that thread's driver
```

- **After a resume, every native byte of the task's frames other than the
  links is garbage.** That is safe because each frame reloads what it needs
  from its record after a call that may suspend. The spike's tests write
  garbage to every register and to the native stack at each resume to check
  exactly this.
- **`resume`, not the task, marks the task `Suspended`**, after the switch. A
  wake from another thread therefore cannot resume a task that is still
  leaving its stack.
- **Under re-entry** `suspend` saves nothing and returns a "pending" marker,
  each frame returns it up to `resume`, and a later `resume` calls down again
  through each function's resume entry. The signatures and the rest of this
  section are unchanged.

The task-record rules drafted in pull request 124 fix what a suspension saves
and what it may destroy (`task.park.writes`). The order of steps inside
`resume` and `suspend` above is a sketch of an implementation, not the spike's
code.

### The scheduler loop

```
loop {
    for task in run_queue.take(BATCH) {      // a bounded batch, so a busy queue cannot starve I/O and timers
        match resume(task) {                 // runs it on this thread until it suspends or finishes
            Suspended => {}
            Finished  => task.scope.child_done(task),   // wakes its joiner or its scope's exit
        }
    }
    if no task remains { break }
    let until = if run_queue.is_empty() { timers.next() } else { NOW };   // sleep only when nothing can run
    driver.wait(until);                      // io_uring_enter, epoll_wait or a futex: the only place the thread blocks
    driver.reap(|w| wake(w));                // completions, readiness, wakes from other threads
    timers.expire(driver.now(), |w| wake(w));   // sleeps and deadlines that have passed
}
```

Every thread runs this loop, so a scope always has something to queue its
children on. On a plain thread the driver is a bare futex, and a suspension
with nothing else to run is the thread blocking.

The loop owns the run queue and the timer heap. The driver owns everything
that touches the kernel, the clock included.

### One wake from start to finish

This follows one socket read from the call to its return, under a completion
driver and under a readiness driver.

| Step | io_uring | epoll |
| --- | --- | --- |
| 1. Start | `perform` builds a request in its own record: the waker, the operation and an empty result. It fills a submission entry whose user data is the request's address. No system call is made yet | `read` tries `read(2)` on the non-blocking descriptor and gets "would block". It links a waiter in its record to the driver's entry for that descriptor, which `epoll_ctl` registered on first use |
| 2. Suspend | `suspend` saves the links and returns into the loop | The same |
| 3. Block | The loop runs whatever else can run. Then `driver.wait` makes one `io_uring_enter` call, which submits every queued entry and sleeps until a completion arrives | `driver.wait` is `epoll_wait` |
| 4. Kernel | Reads into `buf`, which has not moved, and posts a completion that carries the user data and the byte count | Reports the descriptor readable, with the driver's entry as the event's data |
| 5. Reap | `driver.reap` turns the user data back into the request, stores the count in it, and hands its waker to `wake` | `driver.reap` hands `wake` the waker of each waiter linked to the entry |
| 6. Wake | `wake` marks the task runnable and calls its wake hook, which pushes it on the run queue | The same |
| 7. Resume | The loop takes the task. `resume` points the context register at it, writes its links back, and returns into the frame that called `suspend` | The same |
| 8. Finish | `suspend` returns `Ok`. `perform` takes the count out of the request and returns it | `suspend` returns `Ok`. `read` unlinks its waiter and tries `read(2)` again, which now returns bytes. If it does not, the wait goes round again |

From there, each caller up the chain reloads what it needs from its record as
it continues. Between steps 2 and 7 the task holds no native stack, no thread,
and no memory outside its own allocation.

Two variations take the same path:

- **Cancellation.** The canceller sets the task's cancel flag and calls the
  same `wake`. `suspend` returns `Err(Cancelled)`. On io_uring, `perform` then
  submits a cancel for the request and suspends again, shielded, until the
  request's own completion arrives, because the kernel still holds the buffer.
  On epoll, `read` unlinks its waiter and returns.
- **A wake from another thread.** `wake` changes the state atomically, pushes
  the task on the owning thread's inbox, and calls that thread's `nudge`,
  which makes its `driver.wait` return. A nudge is an eventfd write, a message
  to the ring, or a futex wake.

### How a runtime plugs in

A runtime never touches `suspend`. It meets the machinery at three points.

| Point | What the runtime supplies | Who calls it |
| --- | --- | --- |
| The driver | `wait`, `reap`, `nudge` and `now`. Toward tasks it also implements `Complete` or `Ready`, described under I/O | The loop |
| The loop | The choice of which task runs next. It takes a task and calls `resume`. std's loop is the default | The thread's entry |
| The wake hook | `enqueue`, which accepts a task that was just woken or just spawned | `wake` and `spawn`, through the task's control block |

```
trait Driver {
    fn wait(&mut self, until: Option<Instant>);     // sleep until an event, a nudge or `until`
    fn reap<F: FnMut(&Waker)>(&mut self, f: F);     // one waker for each completion or ready waiter
    fn nudge(&self);                                // make this driver's `wait` return. Callable from any thread
    fn now(&self) -> Instant;                       // real time, or virtual time under `Sim`
}

trait Schedule {
    fn enqueue(&self, task: TaskRef);               // the wake hook
}
```

Most runtimes supply a driver and nothing else. `Runtime::new(Uring::new()..)`
in the first example is std's loop over that driver.

A runtime with a policy of its own, such as work stealing or priorities,
writes its own loop over `resume` and installs its own `enqueue` when it
spawns a task. std's `Pool` is built that way from the same three routines, so
a scheduler written outside std has everything std has.

The hook costs one pointer in the control block and one indirect call per
wake. A child takes its parent's hook unless the scope that spawns it supplies
another, and that is the whole difference between `Scope::local` and
`pool.scope()`.

The three runtimes named in [Async as a library](async.md) are the same loop
with three drivers, and a pool is several threads that each run it.

| Runtime | Loop and driver |
| --- | --- |
| `Blocking` | A plain thread. The driver waits on a futex, and each I/O call makes the blocking system call |
| `Local` | One thread with an io_uring or epoll driver, as in the first example |
| `Sim` | A driver that answers from memory under a seed, with virtual time |
| `Pool` | Several OS threads, each a loop plus a driver, with pool scopes that queue children across them |

### Where each wait leaves its waiter

The waits in std differ only in where the waiter is left and who calls `wake`.

| Wait | Where the waiter goes | Who wakes |
| --- | --- | --- |
| Channel receive | The channel's waiting list | The sender, inside `send` |
| Join | The child's control block | The loop, when the child finishes |
| Sleep | The scheduler's timer heap | The loop, when the deadline passes |
| Socket read, io_uring | A request queued on the ring | The loop, on reaping the completion |
| Socket read, epoll | The descriptor's waiting list, after the call returned "would block" | The loop, on readiness |
| File read, io_uring | A request queued on the ring | The loop, on reaping the completion |
| File read, epoll runtime | A job handed to a blocking thread | That thread, with a cross-thread wake |
| File read, plain thread | Nowhere. The system call blocks the thread | Nobody. This is a block, not a suspension |

## I/O

An I/O operation is an ordinary call that keeps its borrows until the kernel
is finished with them. That one contract fits completion interfaces (io_uring,
Windows IOCP) and readiness interfaces (epoll, kqueue). The difference stays
inside the driver.

```
trait Net {
    type Needs: ?Discard + Fungible;          // Here(t) for a per-thread ring, () otherwise
    fn read<k: TaskId>(&self, c: &Conn, buf: &mut [u8]) -> (r: Result<usize, IoError>)
        needs(&Self::Needs, &mut Suspend(k))
        gives(@(match r { Ok(n) => n <= buf.len(), Err(_) => true }));
}
```

### Nothing is ambient

- **I/O, time and spawning come from values**, passed as allocators are. A
  library cannot reach a runtime it was not given, so it cannot fail at run
  time under the wrong one.
- **std owns three layers.** The lowest is `suspend` and `wake`. The middle is
  the driver: submit, complete, cancel and acknowledge. The top is `Net`, `Fs`
  and `Sleep`, written once over the other two. A runtime supplies a driver,
  and a loop of its own only when it wants its own scheduling policy.
- **Every effect is explicit**, so the `Sim` driver runs any library
  deterministically under a seed.

### Where the authority comes from

The right to reach the kernel is a root permission, `Os`, beside `Abort`,
`Heap` and `Globals`. `main` receives it, and every driver that touches the
kernel is made with it.

```
impl Uring { fn new() -> Result<Uring, IoError> needs(&Os); }     // likewise Epoll, Kqueue, Iocp and Blocking
impl Sim   { fn new(seed: u64) -> Sim; }                           // no root: it touches nothing outside the process
```

Code that holds neither `&Os` nor an `io` value does no I/O, and the checker
shows it. A library handed a `Sim` value cannot reach the real network by any
path. Without the root, any library could build a driver of its own, and
"nothing is ambient" would be a convention only.

This changes the specification, which today says that what an operation does
inside the host needs no root. Trusted `extern` code stays outside the
guarantee, as it is outside every other. Whether one root is enough, or the
network, files and the clock each want their own, is open.

### One call, two kinds of kernel interface

| Step | Completion (io_uring) | Readiness (epoll, kqueue) |
| --- | --- | --- |
| Start | Fill a request in the caller's record and queue it on the ring. The request's address is the kernel's user data | Try the non-blocking system call. If it succeeds, return at once |
| Wait | Suspend. The scheduler submits everything queued with one system call per loop turn | On "would block", link a waiter in the record to the descriptor, and suspend |
| Finish | The completion's user data leads straight to the request. Store the result and wake the task | Readiness wakes the task, which tries the call again |
| Cancel | Submit a cancel for the request, and keep waiting until the request's own completion arrives. If it finished anyway, return the real result | Unlink the waiter and return. The kernel holds nothing |
| Buffer | Borrowed until the request's completion arrives | Borrowed for the call |

Three properties of the design carry this:

- **Records never move.** The request and the waiter live in the caller's
  record. There is no allocation per operation, no table of operations in
  flight, and nothing to pin.
- **A task cannot be dropped.** The borrow of `buf` really does last until the
  kernel is done. Rust's io_uring runtimes take owned buffers because a future
  can vanish mid-operation.
- **Cancellation is acknowledged.** The cancel step is more waiting inside the
  same call. The kernel may complete a request despite the cancel, and the two
  completions arrive in either order
  ([io_uring_cancelation(7)](https://www.man7.org/linux/man-pages/man7/io_uring_cancelation.7.html)).
  Such a request returns its data here, where a dropped future would lose it.

### The driver layer

Toward tasks, a driver implements one of two small traits. std adapts each to
the other, and writes `Net` and `Fs` once against `Complete`. `Sleep` uses
neither: it is the loop's timer heap and the driver's clock. The driver's
other face, toward the loop, is the `Driver` trait shown under "How a runtime
plugs in".

```
trait Complete {                              // io_uring, IOCP
    type Needs: ?Discard + Fungible;
    fn perform<O: Op, k: TaskId>(&self, op: O) -> O::Out
        needs(&Self::Needs, &mut Suspend(k));
}

trait Ready {                                 // epoll, kqueue, poll
    fn ready<k: TaskId>(&self, fd: &Fd, want: Interest) -> Result<(), Cancelled>
        needs(&mut Suspend(k));
}
```

- **Readiness to completion:** try, wait until ready, try again. A regular
  file is never "not ready", so file operations go to a pool of blocking
  threads. The pool thread uses the caller's buffer in place, because the
  caller cannot go away.
- **Completion to readiness:** a poll request. C libraries that only ask "tell
  me when this descriptor is ready" need it.
- **IOCP** is completion-shaped. Its `OVERLAPPED` block lives in the record.
- **The `Blocking` and `Sim` drivers** implement `Complete` directly: one
  makes the plain blocking call, the other answers from memory.

### What io_uring's features become

| Feature | How it appears |
| --- | --- |
| Batched submission | The scheduler flushes the queue once per loop turn, and blocks in that same call when no task is runnable |
| Fixed files, registered buffers | Values indexed by the ring that registered them |
| Provided buffer rings | The kernel picks the buffer. The call returns a linear lease that goes back to the pool |
| Multishot accept and receive | A source: one request, many completions. Closing it waits for the last completion, so its `drop` needs `Suspend` |
| Linked timeout | A deadline around a single operation is pushed into the kernel beside it |
| Zero-copy send | The call returns when the kernel's release notice arrives, so the borrow covers all the time the kernel reads the buffer ([io_uring_prep_send_zc(3)](https://man7.org/linux/man-pages/man3/io_uring_prep_send_zc.3.html)) |
| Zero-copy receive | Linear leases on buffers the kernel owns |
| Single-issuer rings | A `Ring<t>`. Submitting needs `&Here(t)` |
| Waking a thread blocked in its ring | A message to that ring, or an eventfd |
| A full queue | The task waits for space. Never an abort |

Three limits are known:

- **A task suspended on a per-thread ring resumes where its completion
  arrives.** That suits local tasks and one ring per core. Work-stealing over
  per-thread rings needs a forwarding policy, which is undecided.
- **Pipelined zero-copy sends need an owned or leased buffer.** A call cannot
  return while it still holds a borrow.
- **Some requests cannot be cancelled once running**, disk I/O already issued
  to hardware among them. Their wait lasts until the kernel answers.

## Failure

Every failure is either a returned value or the end of the process, and the
first version has nothing in between. There is no unwinding, no caught panic
and no way to kill one task. That follows the specification: an abort ends the
process and runs no destructor and no scope exit (`overview.aborts`,
`ops.abort`).

An abort is always process-wide. No task and no scope can be aborted alone.
What can be scoped is the authority: `abort` and a failed `assert` need
`&Abort`, so tasks that are not lent `&Abort` cannot abort and can fail only
by returning a value. Stopping one scope's tasks is cancellation, which is
cooperative.

| Failure | Outcome | Why |
| --- | --- | --- |
| A broken precondition: an index, an overflow, a protocol step out of order | Rejected at compile time, or an explicit check that returns a value | Contracts are proved |
| An I/O error, a timeout, a cancellation, a closed channel | `Result` | Ordinary values |
| Allocation failure | `Result` from the call that took the allocator. A failed spawn hands the job back | `mem.alloc.failure` |
| No memory to wait | Cannot happen | The waiter sits in the waiting function's own record |
| A full submission queue | The submitting task waits for space | A wait like any other |
| Record stack of a task with a known bound | Cannot overflow | Reserved whole at spawn |
| Record stack of a task with no bound, when no new chunk can be had | Abort | An arbitrary call has no way to return an error |
| Native stack overflow | Abort, on the guard page | The same |
| `abort`, a failed `assert` | Abort. Needs `&Abort` | `ops.abort.authority` |
| A task that never acknowledges cancellation | Its scope keeps waiting | Only a supervisor's abort ends it |
| A hardware fault, a fatal signal, a broken invariant in trusted code | Abort | Nothing can be assumed afterwards |

The two stack rows are aborts that no `&Abort` accounts for, and the
specification's list of ways to stop does not include them. Spawning a task
with no record bound therefore needs `&Abort`, so the spawner authorizes the
risk. A task with a bound needs none. The native stack has the same gap today,
outside this design.

### Why nothing sits in between

Killing one task would leave its linear values unconsumed, its open places
unrestored, and its loans from the parent unreturned. The soundness statement
promises no cleanup after an abort. Rust catches a panic at the task boundary
by unwinding, and pays with lock poisoning and state left half-updated.
Proverb has no unwinding to build that on.

### What recovery there is

- **The failure path is ordinary checked code.** Linear values force cleanup
  on it. Most of what Rust reports by panicking is a proof obligation or a
  `Result` here.
- **Escalation is a ladder.** First cancel, then the shield's deadline, then
  the supervisor aborts. No step kills a single task.
- **An abort can report.** A hook set by `main` can dump every task's call
  chain before exit, because suspended tasks keep theirs.
- **Signals are a source.** A termination signal can fire the root cancel
  scope, which gives an orderly shutdown.
- **Later: crash domains.** A group of tasks that has its own arena, borrows
  nothing and talks only through channels could be killed as a unit. Free the
  arena, close its channel ends and its descriptors, and its peers see closed
  channels. That is Erlang's process, and the only sound recovery from a crash
  without unwinding. Until then, the OS process is the crash domain.

## Against Rust async

### Why Proverb can choose differently

Most of Rust async's problems trace to a few choices, and each was forced by
something Rust lacks. Proverb already has the missing piece in every case, so
the opposite choice is open.

| Rust's choice | Why Rust had to | What Proverb has |
| --- | --- | --- |
| A computation is a state-machine value returned to the caller | It was the known way to get small tasks with no runtime and no allocation per call | Split-stack records: the same density, with the state in the task and not in a value |
| Cancelling is dropping | Any value can be dropped, and there is no other way to stop a future | `!Discard` types and no unwinding: a task can be made impossible to drop, and failure is a returned value |
| Destructors are synchronous and not guaranteed | Leaking is safe in Rust, so nothing may rely on a destructor running | Linear values must be consumed. `drop` has a contract and may borrow permissions (RFC 0049) |
| Thread safety is `Send` and `Sync` on whole types | Authority cannot be attached to an operation, only to a type | Permissions: an operation states the authority it needs (`Access(d)`, fractions, `Here(t)`) |
| The runtime is found through thread-locals | Passing a handle through every call is too noisy | No ambient state exists, and `needs` finds a capability by its type, so call sites stay quiet |
| Async is a separate family of types | Waiting changes a function's return type, so every trait needs a twin | Effects live in contracts. Closures, `Iterator` and `Drop` already carry `Needs` and `NeedsMut` |
| `await` marks a wait but enforces nothing | The borrow checker has no notion of state lent between waits | The hold rule: a place reached through an accessor cannot be held across a call that needs its root exclusively |

### The 24 problems

The problems are grouped by the choice that causes them. Notes on Rust's
status are from the Rust project's [2026 "Just add async"
roadmap](https://goals.rust-lang.org/2026/roadmap-just-add-async.html).
Fourteen are gone, two become compile-time checks, seven are reduced and one
remains.

| # | Problem | In Rust | In this design | Result |
| --- | --- | --- | --- | --- |
|  | **Async is a second world of types** |  |  |  |
| 1 | Function colours | Sync code cannot call an `async fn` without a runtime. Libraries ship a blocking and an async version | One kind of function. "May suspend" is a contract entry, like "may allocate", and still spreads up signatures | Reduced |
| 2 | Every abstraction is built twice | Async closures are stable but still hit wrong `Send` errors. Async trait methods have no dynamic dispatch. Async iteration is not a 2026 focus, and destructors are still synchronous | Traits carry `Needs` and `NeedsMut`. One `Iterator`, one closure family, one `Drop` | Gone |
| 3 | Recursion | A recursive `async fn` needs `Box::pin`, because its state would contain itself | A callee pushes its own record | Gone |
| 4 | The `Send` bound problem | Generic code cannot say that a trait method's future is `Send`. Return type notation is not stable | No future type exists to bound | Gone |
|  | **A computation is a value the caller holds** |  |  |  |
| 5 | `Pin` | State machines refer to themselves, so they must not move after the first poll. Hand-written futures need pin projection and often `unsafe` | Records never move | Gone |
| 6 | Inert futures | Nothing runs until polled. A missing `.await` does nothing, silently | A call runs. A spawned task is scheduled | Gone |
| 7 | Futurelock | A task stops polling a future that holds a resource another of its futures needs. Seen with `select!` on `&mut future`, `FuturesUnordered` and buffered streams ([Oxide RFD 609](https://rfd.shared.oxide.computer/rfd/609)) | Every started computation is a scheduled task | Gone |
| 8 | Size and copies | A future is as large as its largest state, with callees nested inline. Large futures are copied when moved or spawned and can overflow the stack | Records are laid out by liveness and never copied. Tasks with no bound pay chunk slack | Reduced |
| 9 | Compile time and errors | Every `async fn` is its own anonymous type, nested in its callers' types. Auto-trait checks see through them, and errors print them | No state-machine types. Adds a liveness and layout pass per function that may suspend. Not measured | Reduced |
|  | **Cancelling is dropping** |  |  |  |
| 10 | Cancel safety | `select!`, timeouts and `try_join` drop the losers at whatever `await` they reached. Messages are lost, writes are cut short, invariants are left broken. No signature shows it ([Oxide RFD 400](https://rfd.shared.oxide.computer/rfd/400)) | A cancelled suspension returns an error. Linear values must be handled on that path | Checked |
| 11 | No cleanup that waits | `Drop` is synchronous, so a destructor cannot flush, close gracefully or wait for the kernel | `drop` may need `Suspend` (RFC 0049) | Gone |
| 12 | Completion I/O cannot borrow | With io_uring the kernel may still write into a buffer after its future is dropped. APIs must take owned buffers | An operation holds its buffer until completion or acknowledged cancel | Gone |
| 13 | The scoped task trilemma | Children cannot be concurrent, parallel and borrow from the parent all at once, because a future holding the scope can be leaked ([Boats, 2023](https://without.boats/blog/the-scoped-task-trilemma/)). Spawn needs `'static`, hence `Arc` everywhere | Tasks cannot leak, and a scope waits for its children | Gone |
| 14 | Detached tasks | Dropping a join handle detaches the task. Its error or panic is lost unless someone asks | No detach. Results are linear | Gone |
|  | **Thread safety is a marker on the whole value** |  |  |  |
| 15 | `Send + 'static` on spawn | One `Rc` or guard held across one `await` makes the whole future non-`Send`. The error appears at the spawn, far from the cause | No marker traits. Only thread-bound values are restricted, at their use | Reduced |
| 16 | Mutex across `await` | A std guard held across a wait deadlocks or fails the `Send` check. The async mutex is slower and invites problem 10 | A thread-bound guard cannot cross a suspension that may migrate. Depends on the `Here(t)` design | Checked |
| 17 | Wakers are always `Send + Sync` | A single-threaded runtime still pays for atomic reference counts on every wake | A same-thread wake is plain. A cross-thread wake handle is a separate type | Gone |
|  | **The runtime is ambient** |  |  |  |
| 18 | Runtime lock-in | Reactor, timers and spawn are found through thread-locals. I/O traits differ per runtime. A library built on one fails at run time under another | No ambient state, and std owns the traits. A library can still name one runtime's type | Reduced |
| 19 | Nested runtimes | `block_on` inside async code panics or deadlocks | Starting a runtime blocks the thread, which a task under a scheduler has no permission to do | Gone |
| 20 | Blocking calls | A blocking system call or a long computation stalls a worker thread. Nothing in a signature says "may block" | A blocking call needs a permission that a task under a scheduler lacks. Long computations are not caught | Reduced |
| 21 | Non-determinism | Time, randomness and I/O are ambient, so deterministic simulation needs every library to opt in | Every effect needs an `io` value or `&Os`, so `Sim` covers any library that is not handed `&Os` | Gone |
|  | **Scheduling is cooperative and hidden** |  |  |  |
| 22 | Starvation | There is no preemption. Fairness relies on manual yields and runtime budgets | No preemption. Unchanged | Remains |
| 23 | Debugging | A backtrace shows the executor's poll stack. A suspended task has no stack to inspect | Real stacks while running, and a chain of calls per suspended task. Tooling still to build | Reduced |
| 24 | Two kinds of concurrency | `join!` and `select!` poll every child on any wake. A set of futures makes progress only while its owner polls it. Tasks behave differently from both | One kind: tasks. Children with a known bound cost no allocation | Gone |

### What it keeps from Rust

Rust async has strengths that a replacement must keep.

| Strength | Here |
| --- | --- |
| No allocation per call | A call pushes a record on the task's own record stack |
| Exact task sizes, and tasks with no allocator | Record bounds are compile-time constants when the call graph is bounded, so a task can live in a static |
| Small tasks | A suspended task holds its control block, its live slots and about 16 bytes per frame. A task with no bound also holds chunk slack |
| Static dispatch | Unchanged. Each function is compiled once, and no state-machine type exists |
| No cost in code that never suspends | Only functions whose contract needs `Suspend` use records |

## Costs this design adds

Eight costs are new, and none of them is a soundness risk. The first four are
felt by users, the rest by the implementation.

| # | Cost | Why it arises | Mitigation |
| --- | --- | --- | --- |
| N1 | Contracts carry the colour | `Suspend` appears in every signature that may suspend, and each std trait must decide whether it carries `Needs` | The token is found by type, so call sites do not change. Decide the list of polymorphic std traits once |
| N2 | Suspensions are unmarked at the call site | There is no `await` | The checker enforces what the mark only signalled: no borrow of shared state crosses a suspension. Editors can show suspensions from contracts |
| N3 | Cancellation is not prompt | A task that computes without suspending, or shields for long, delays its canceller. Rust's drop is immediate | Cancellation stays raised once set. `shield` requires a deadline. `Sim` and development builds report slow acknowledgements |
| N4 | Every suspending call returns a `Result` | Cancellation arrives as a value, so error types must carry `Cancelled` | A std convention for error types. Needs its own design |
| N5 | A branch is a task | Without a static bound, each branch of a `race` or join needs a record stack from the allocator | Inline child stacks for branches with a bound. Pooled record stacks otherwise |
| N6 | Tasks with no bound need a chunk policy | A first chunk that is too large wastes memory. One too small is crossed often, at about 21 ns a crossing in the spike | Chunks are kept once allocated. Declared bounds remove the question where they exist |
| N7 | Backend burden | Link saving needs B1 and a check after register allocation. Re-entry adds a resume entry per function | Two strategies over one layout, chosen per backend |
| N8 | A call that could suspend but does not still pays | About 0.5 ns per frame for the store and reload. It shows in tight loops over buffered I/O | Keep hot loops in functions that need no `Suspend`. Under re-entry, spill only on the pending path |

Two abilities are lost outright. A paused computation cannot be stored in a
struct and polled by hand; sources and tasks replace that. A callback entered
from foreign code cannot suspend, because foreign frames cannot be saved.

## Decisions and open questions

### Decisions

Sixteen decisions, in the order the document presents them. Each is proposed
with a recommendation of yes, and none has been taken. C numbers refer to
[Async as a library](async.md) and to its split-stack section in pull request 108.

| # | Decision | Section | Note |
| --- | --- | --- | --- |
| F2 | A function that may suspend needs a pinned token in its contract, and a plain thread is a task | Suspension | Refines C3: an `io` value names the I/O service, and the token carries the right to suspend |
| F12 | The token is named `Suspend(k)` and the primitive `suspend` | Suspension | Alternatives: `Task(k)`, `Await(k)`, `Wait(k)` |
| F8 | The token has an identity `k` from the start, and is one std type for every runtime, joined through a wake hook | Suspension | The alternative is a bare token with no index, which cannot carry state later without touching every signature |
| F4 | Tasks exist only in scopes entered with `using`. No detach | Tasks and scopes |  |
| F13 | Scopes are chosen by placement: `Scope::local`, `pool.scope()`, `pool.each`. `spawn` returns a linear `Join`, `launch` is for a child with no result, spawning never suspends the parent, and `join` cannot be cancelled | Tasks and scopes | Makes F4 concrete |
| F9 | `Here` and `Suspend` are independent. A local task gets both. A task that may migrate gets no `Here`. Blocking the thread needs `&mut Here(t)` | Threads | Replaces a run-time owner check |
| F3 | Cancellation stays raised once set, arrives through `Result`, is acknowledged, and cleanup uses `shield` with a deadline | Cancellation | Keeps C4 |
| F16 | A cancel scope is a `using` block in one of four forms: `io.deadline`, `Cancel::scope` with `fire`, `Cancel::when` over a source, and a task scope's `cancel` | Cancellation | The names are provisional |
| F5 | Choice has two forms: `select` on sources and `race` on tasks. Both are std functions over a public `Source` trait, and users can write their own | Choosing between events | No language construct |
| F14 | Every thread runs the scheduler loop, and a runtime is that loop plus a driver. One trusted primitive suspends, and every wait is check, register, suspend, check again | How it runs |  |
| F7 | std owns three layers: suspend and wake, the driver, and the I/O traits | I/O | Extends C5 and C8 |
| F11 | The driver layer is `Complete` and `Ready`, with std adapters both ways and the I/O traits written once | I/O | Makes F7's middle layer concrete |
| F15 | The right to reach the kernel is a root permission, `Os`. Every driver that touches the kernel is made with `&Os`, and `Sim` needs none | I/O | A fourth root beside `Abort`, `Heap` and `Globals`. Changes `perm.root`, which says host operations need no root |
| F10 | A failure is a value or a process abort, with no abort of one task or one scope. Spawning a task with no record bound needs `&Abort` | Failure | Crash domains are a later option |
| F1 | Control saving is a per-backend strategy over one record model. Re-entry for C and WebAssembly. Measure it on Cranelift before choosing the native default | Where a task's state lives | Settles C16. Needs a spike |
| F6 | Record bounds are compile-time constants, allowing inline child stacks and static tasks | Where a task's state lives | Design after the first slice |

### Open questions

Language rules:

- Can state shared by a thread's tasks be reached by an accessor rooted in a
  token? This needs checking against `core.check.accessor` and the hold rule.
- How does a `using` scope keep a borrowed permission for its whole block? If
  the accessor rules cannot express it, a scope takes a closure instead, and
  `return` and `?` inside it no longer leave the caller.
- Which confinement rule keeps `Here` and `Suspend` from being lent to another
  task or thread? This is parked with the `Here(t)` design, as is the question
  of lock levels on the two tokens.
- `main` lists five permissions in the first example. Do `Os`, `Here` and
  `Suspend` join the root permissions as written, or does `main` get a shorter
  form?
- Is one `Os` root enough, or do the network, files and the clock each want
  their own?
- `Suspend(k)` and `Here(t)` each add an identity index to signatures. Is a
  short form wanted?
- Which std traits carry `Needs`? `Ord`, `Hash` and formatting are the hard
  cases.
- How do error types carry `Cancelled`?
- What contracts do the `Source` methods carry, given that a same-thread
  source reaches its state through the token?

Tasks and scheduling:

- Does leaving a scope through `?` cancel the children, or only wait for them?
  As written it waits.
- A job closure handed back by a failed spawn can only be retried or run in
  place when its captures are linear, since they cannot be taken out. A named
  job struct avoids that. Is that enough?
- Should a child start at once instead of being queued? That runs the child to
  its first suspension, and makes `spawn` a suspension point.
- Does a short OS lock inside a task under a scheduler need `&mut Here(t)`
  like any blocking call, or a lighter rule?
- Work-stealing needs cross-thread wake handles whose lifetime the threading
  study left open, and a forwarding policy for completions on per-thread
  rings. A handle that fires a cancel scope from another thread has the same
  lifetime question.
- Starvation remains. Is a hog detector in `Sim` and development builds
  enough, or is a yield budget wanted?

Implementation:

- Does the Lean layout model cover re-entry unchanged? It treats every call as
  destroying the registers and everything below `rec_sp`, which suggests yes.
  Not checked.
- How fast is re-entry on Cranelift? Decision F1 waits on that measurement.
- Under link saving, a saved frame pointer is an address on the native stack.
  A task that resumes on another thread's stack, or at another depth, needs
  each saved frame pointer shifted by the difference. That looks cheap, since
  the walk already touches every link, but it is not designed. Re-entry does
  not have the question.
- Which register holds the running task, and what is the fallback on a backend
  that cannot reserve one? A thread-local costs a load at every call that may
  suspend.
- The order of steps inside `resume` and `suspend` is a sketch. The spike's
  code is not in the repository to compare against.
- Are the loop's batch size and its timer structure fixed by std, or chosen by
  the runtime?

## Sources

- [Just add
  async](https://goals.rust-lang.org/2026/roadmap-just-add-async.html), the
  Rust project's 2026 roadmap, for the status of problems 2, 3, 4, 11 and 13.
- [RFD 400: Dealing with cancel safety in async
  Rust](https://rfd.shared.oxide.computer/rfd/400), Oxide.
- [RFD 609: Futurelock](https://rfd.shared.oxide.computer/rfd/609), Oxide.
- [The Scoped Task
  trilemma](https://without.boats/blog/the-scoped-task-trilemma/),
  without.boats, 2023.
- [io_uring_cancelation(7)](https://www.man7.org/linux/man-pages/man7/io_uring_cancelation.7.html)
  and
  [io_uring_prep_send_zc(3)](https://man7.org/linux/man-pages/man3/io_uring_prep_send_zc.3.html),
  the Linux manual pages.
- In this repository: [Async as a library](async.md), its split-stack section
  in pull request 108, the task-record rules drafted as RFC 0021 in pull
  request 124, the Lean model of the layout checker in pull request 111, the
  threading study in pull request 39, and RFC 0049 in pull request 162. Spike
  figures are from pull request 108.
