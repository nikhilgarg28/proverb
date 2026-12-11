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
   can therefore be allowed to borrow from their parent, even from other
   threads. The rule that lets a job hold such a borrow is not written yet
   (open problem P1).
3. **Cancellation is a request, delivered through `Result` and acknowledged.**
   Linear values must be handled on the cancelled path, so the checker
   enforces that part of cancel safety. An I/O call keeps its borrowed buffer
   until the kernel is done with it.
4. **Nothing is ambient.** I/O, timers and spawning come from values, as
   allocators do, and the right to reach the kernel starts as a root
   permission in `main`. Every thread runs the same scheduler loop, and a
   runtime is that loop plus a driver for io_uring, epoll or a simulator.
5. **A task's state lives in split-stack records.** A suspended task holds
   only the slots that are live across the suspension, at addresses that never
   move. Each function is compiled once.

Of the 24 Rust async problems catalogued in "Against Rust async", 12 are gone,
1 becomes a compile-time check, 10 are reduced and 1 remains (starvation,
since there is no preemption). Three of those verdicts depend on an open
problem. The design adds sixteen costs of its own, and twelve open problems
stand between this document and a design that checks. What that supports is a
prototype, and not yet a claim that the design is better than Rust async or
than the closest designs in other languages, which "Beside other systems"
compares. The safety claims wait on P1 and P9, and the claim that generic code
is written once waits on P3.

This is a paper design. Nothing here has been run through Proverb's compiler.
The code follows Proverb's syntax but is a sketch, not checked against the
grammar. The only measurements are the earlier fiber spike's. Several sketches
do not check against the language rules as they stand, and the twelve open
problems listed before the decisions say where. The sixteen decisions listed
at the end are proposals, and none has been taken. They are questions for the
owner, tracked in [issues/fibers.md](../issues/fibers.md), and each one taken
becomes an RFC. Two names are provisional: `Suspend(k)` for the token
(decision F12), and `Here(t)`, whose own design is still under discussion.

## The model in one example

An echo server with one task per connection, all on one thread, over io_uring:

```
fn main<t: ThreadId, k: TaskId>() needs(Abort, Heap, Os, Here(t), Suspend(k)) {
    let rt = Runtime::new(Uring::new().or_abort());     // this thread's loop, with an io_uring driver. Needs &Os
    rt.run(move |io| serve(io, 8080)).or_abort();       // the closure runs as this thread's task
}

fn serve<I: Net, t: ThreadId, k: TaskId>(io: &I, port: u16) -> Result<(), IoError>
    needs(&Here(t), &mut Suspend(k), &Heap, &Abort)
{
    let listener = io.listen(port)?;
    using conns = Scope::local(System);                 // children run on this thread
    loop {
        let conn = io.accept(&listener)?;               // may suspend
        conns.launch(move || echo(io, conn)).or_abort();   // one task per connection. No memory for it: abort (P10)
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
| Wait for X | Check X. If it is not ready, leave a waiter with X, check once more where X can change from another thread, suspend, and check again on return |
| Yield | Go to the back of the run queue and give up the thread, so that other tasks get a turn. It is a transition of its own, not a wake followed by a suspension |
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
- **No trait needs a twin.** `Iterator`, closures and `Drop` would carry
  `Needs` and `NeedsMut` under RFC 0049, which is proposed and not accepted.
  Today only a `move` closure's shared `Needs` exists
  (`fn.closure.move.needs`). Generic code would then suspend exactly when the
  code it was given does, with one limit: an adapter whose two parts both
  suspend asks for the token twice, which `gen.trait.perm.modes` rejects (open
  problem P3). Recursion and trait values need no boxing, because a callee
  pushes its own record.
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
- **A wake that arrives first is remembered.** A wake that lands before the
  task has finished suspending makes that suspension return at once, on one
  thread or across threads. This covers wakes only. A value that turns up
  before the waiter is registered is covered by registering before the last
  check.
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

`k` is a logical generic parameter, written as a lifetime key is. Each call is
meant to infer it from the one `Suspend` in scope. It is erased, so it never
causes another compiled copy.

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

Inferring `k` is itself open. As the proposed contract rules stand, a
parameter that occurs only in a `needs` entry must be written at the call or
passed with `#`, and is never taken from a permission in scope
(`fn.contract.determined`). The calls in this document assume that it is. Open
problem P2 weighs three ways out: a bare `Suspend` with no index, writing the
index at each call, and a rule that allows the inference. `Here(t)` has the
same gap wherever no parameter's type names `t`.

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
    let hb = match s.spawn(move || fetch(io, b)) {
        Ok(h) => h,
        Err(failed) => {                          // `ha` is linear, so it is joined before leaving
            s.cancel();
            let _ = ha.join();
            return Err(failed.into());
        }
    };
    let pa = ha.join();                           // suspends until that child has finished
    let pb = hb.join();
    Ok((pa?, pb?))
}
```

Writing `ha.join()?` on the first join would not check, because `hb` is linear
and that path would drop it. The second `spawn` cannot use `?` either, because
`ha` is already in hand, so its failure is handled by cancelling and joining
first. Early exits are wordy as a result (cost N12, open problem P10).

- **A task exists only inside a scope.** `using` already inserts the scope's
  exit at every `return`, `break` and `?`, and already pins the scope's token.
  The exit waits for every child.
- **A task cannot be dropped half-run, leaked or detached.** A `Join` handle
  is linear and carries its scope's key, so it must be joined inside the
  scope.
- **Children may borrow from the parent, run concurrently with it, and run in
  parallel**, all three. A child borrows through references lent before the
  scope was entered. Scopes exit in reverse order, so the scope has waited for
  every child before the loan ends. The rules for this are not written. The
  examples capture `io: &I` in a `move` closure, which
  `fn.closure.move.capture` rejects, and nothing yet ties what a job borrows
  to its scope (open problem P1).
- **Spawning never suspends the parent.** It needs only `&Suspend(k)`. The
  child is queued and first runs when the parent next suspends. Suspension
  points stay exactly the calls that need `&mut Suspend`.
- **`join` cannot be cancelled.** Cancelling the parent cancels its children,
  and `join` returns what the child returned. A linear result is never lost.
  Two consequences are open (P7): a deadline opened around a `join` does not
  bound it, and two tasks handed each other's handles would wait forever.
- **A scope is a cancel scope.** `cancel()` reaches every child. As written,
  leaving a scope through `?` waits without cancelling, and an error path
  calls `cancel()` first. The exit suspends, which the `Scope` trait's `exit`
  cannot declare today (open problem P4).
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
using pool = Pool::start(System, 8, |core| Uring::new());    // 8 OS threads. Each makes its own driver on its own thread, then runs a loop

pool.each(move |io, core| serve(io, 8080));                   // one thread per core, each running `serve`

using work = pool.scope();                                    // or: any thread, may move
let h = work.spawn(move || crunch(part))?;
let total = h.join();
```

### What a job is

A job is a value that implements one of three entry traits. A `move` closure
implements each of them, as it does `Entry` today. As written they carry no
`Needs`, so a closure that borrows cannot implement them. That is part of open
problem P1.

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
   code and is rejected in a task under a scheduler. This asks one token to do
   two jobs, and the borrows conflict: the loop needs it exclusively in order
   to block, while its suspended local tasks still hold it shared (open
   problem P6).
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
  task that handles one report and carries on meets the next. A deadline says
  when cancellation is requested, not when the block has returned. Code that
  does not suspend, a shield, and a kernel operation that cannot be cancelled
  all outlast it (cost N3).
- **Code leaves by ordinary `?`.** Every linear value on that path must be
  handled, or the function does not check. That is the part of cancel safety
  the checker enforces.
- **A cancelled operation returns what it did.** `send` gives the message
  back. `write` gives the count written.
- **The canceller waits for the acknowledgement** at the scope's exit. An
  in-flight io_uring read therefore keeps its borrowed buffer until the kernel
  confirms.
- **Cleanup that must suspend runs under `shield`**, which carries its own
  deadline. A destructor that suspends, which is open problem P8, would be a
  `drop` whose `Needs` include `Suspend` (RFC 0049).

### Opening a cancel scope

A cancel scope is always a `using` block. There are four forms.

| Form | Written | Fires when |
| --- | --- | --- |
| Deadline | `using d = io.deadline(limit);` | The time has passed |
| Trigger | `using stop = Cancel::scope();` and later `stop.fire()` | Any task that holds `&stop` calls `fire()`, which does not suspend |
| Source | `using stop = Cancel::when(&shutdown);` | The source becomes ready: a channel closes, a signal arrives, a child finishes |
| Task scope | `using s = Scope::local(..);` and later `s.cancel()` | `cancel()` is called. It cancels the scope's children, not the caller |

All four work the same way. Each scope keeps its own fired bit, in the slot
that its `using` statement owns. The control block points at the innermost
scope the task is in, and each scope points at the one outside it, so a task's
scopes form a chain that continues into the scope the task was spawned in. A
suspension is cancelled when some scope on that chain has fired, looking
outward from the innermost and stopping at a shield that is still in force.
Firing sets the scope's bit and wakes the tasks suspended inside it. Leaving
the block takes that one scope off the chain, and that is the acknowledgement.
A scope outside it that has fired stays fired, so the next suspension still
reports it.

A deadline is a trigger that the loop's timer fires, and `Cancel::when` is a
trigger that its source fires. Both use a waiter that fires the scope, as
described under "Wakers and waiters". A task scope's `cancel()` fires for the
scope's children and not for the caller. Reaching every task under a fired
scope has a cost that is not designed yet: the scope must find the children of
the task scopes opened inside it, and across threads that needs
synchronization.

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

### What the checker enforces on a cancelled path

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

The check covers linear values and nothing else. A value that may be discarded
is still lost when `?` drops the error that carried it: a plain message, or
the count of bytes a cancelled `write` had sent. An invariant updated in two
steps with a suspension between them is still left half-done, with every
linear value correctly consumed. What changes for those cases is that the
callee sees the cancellation as a value and chooses what to do, where Rust
gives it no chance. Keeping a caller's progress through an adapter such as
`write_all` needs the adapter's error to carry it.

### Cleanup under `shield`

Once cancellation is raised, every suspension returns `Err(Cancelled)` at
once, so cleanup that has to suspend, such as a flush or a graceful close,
could never run. A shield is a scope that hides cancellation from the code
inside it for a bounded time. It hides what fired outside it and nothing else,
so a deadline opened inside a shield still fires. When the shield's own
deadline passes it stops hiding, and a cancellation raised outside is reported
again. If nothing outside has fired, the deadline passing changes nothing. The
deadline is required, so a shield cannot make a task uncancellable. It is
Trio's shielded scope, or Kotlin's `NonCancellable`, with a time limit.

```
fn finish<I: Net + Sleep, k: TaskId>(io: &I, conn: Conn) needs(&mut Suspend(k)) {
    using quiet = io.shield(Duration::millis(200));     // cancellation is not reported inside, for at most 200 ms
    if let Err(back) = io.shutdown(conn) {              // graceful: sends what is queued, then half-closes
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
    fn register(&self, w: &mut Waiter) -> bool;   // link `w`, and say whether a value is ready now. One step
    fn unregister(&self, w: &mut Waiter);         // unlink `w`. If a wake had picked it and a value is still ready,
}                                                 // wake the next waiter. After it returns, no wake touches `w`

fn select<A: Source, B: Source, k: TaskId>(a: &A, b: &B) -> Result<Either<A::Item, B::Item>, Cancelled>
    needs(task: &mut Suspend(k))
{
    loop {
        if let Some(x) = a.try_take() { return Ok(Either::A(x)); }     // check
        if let Some(y) = b.try_take() { return Ok(Either::B(y)); }
        let mut wa = Waiter::new(task.waker());
        let mut wb = Waiter::new(task.waker());
        let ready = a.register(&mut wa) | b.register(&mut wb);         // register with both
        let woken = if ready { Ok(()) } else { suspend() };            // suspend once, unless one became ready meanwhile
        let got = a.try_take().map(Either::A)                          // check again, before leaving either list
            .or_else(|| b.try_take().map(Either::B));
        a.unregister(&mut wa);                                         // a source that picked this task and was not
        b.unregister(&mut wb);                                         // taken from passes its wake to its next waiter
        if let Some(v) = got { return Ok(v); }                         // a value that is there is taken, cancelled or not
        woken?;                                                        // cancelled with nothing to take: report it
    }
}
```

`select` tries its sources in the order written, so a source that is always
ready starves the ones after it. Whether std's `select` keeps that bias or
rotates its starting point is open.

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
that state is held across a suspension. The checker enforces that much. It
does not yet stop one task from holding two views of the same state at once
(open problem P9).

```
fn record<I: Sleep, t: ThreadId, k: TaskId>(io: &I, stats: &LocalCell<t, Stats>) -> Result<(), Cancelled>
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
  borrow of shared state across one. The accessor cannot be a checked one.
  `core.check.accessor-def` wants a returned place rooted in a parameter or in
  storage reached through a permission, and a `&mut` result wants a `&mut`
  root, while `send` in "How it runs" changes a channel through two shared
  permissions. So `open` and `state` are trusted declarations. One thing they
  can rest on is a fact about scheduling: between two calls that need
  `&mut Suspend(k)`, no other task of thread `t` runs, and the cell is
  reachable only from thread `t`. That is why the cell carries `t` and `open`
  needs `&Here(t)`. That fact is not enough. It does not stop one task from
  calling `open` twice on the same cell, in two statements, in one expression
  or through a callback, and so holding two mutable views of one value with no
  suspension anywhere. The accessor needs a second guarantee, that a view is
  exclusive while it lives, and this design does not provide one yet. Open
  problem P9 lists the candidates.
- **Facts about shared state do not survive a suspension.** They do not
  survive a second `open` either, since each one yields contents the checker
  knows nothing about. They are re-established from the state's own
  invariants. This removes the "it changed while I awaited" bug, which Rust's
  `await` only hints at.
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
| Control block | The run state and a "notified" bit, a pointer to the innermost cancel scope, `rec_sp`, the limit of the record stack, the run-queue link, the wake hook, and the link to the task's scope | A few machine words. About 64 bytes by estimate, not measured |
| The job and its result | The closure's captures, and room for its `Out` | As large as they are |
| Record stack | One record for each active function that may suspend, pushed and popped as frames are. It grows down, and `rec_sp` is its top | With a bound, the largest sum down the chain of calls plus the link space below it. Without one, chunks |
| Free space below `rec_sp` | Room for deeper calls. While the task is suspended, its saved links sit here | 16 bytes per frame while suspended |

Nothing else exists per task. There is no native stack of its own, no
state-machine value, and no allocation per wait, per waker or per I/O
operation: waiters and I/O requests are slots in records. In the spike, a
suspended task with a chain four deep took 1,842 bytes against 1,820 for
Rust's future, and a server connection took 4,356 bytes against 3,745.

The spike's time figures are mixed. A suspend and resume took 206 ns against
432 ns for Rust `async`, with 100,000 tasks and a chain four deep. In its
server benchmark with 16,000 connections, split stacks used 0.78 µs of user
CPU per request against 0.56 µs for Rust `async` on a minimal executor, and
total CPU per request was level at 5.95 µs against 5.96 µs. One result is
unexplained: with 16,000 tasks in memory, an in-process run of the same
handler took about twice Rust's time per request. Cold caches are the best
guess.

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
  sum down its chains of calls, plus the space a suspension needs for saved
  control. Under link saving that is 16 bytes for each frame in the chain. A
  chunked record stack keeps that much free at every call that may suspend, so
  a suspension never needs memory. Re-entry keeps its resume points inside the
  records and needs none. It is a compile-time constant when recursion is
  bounded and each call through a trait value declares a bound.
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
them. A source that another thread can change needs one more check between the
register and the suspend, and the rules after the example say why.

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
            self.state().waiting.unlink(&mut w);                //    a no-op if the sender took it off
            if woken.is_err() && self.state().items.is_empty() {
                return Err(Cancelled);                          //    cancelled with nothing to take: report it
            }
        }                                                       // 4. check again. An item that is there is taken, cancelled or not
    }
}
```

`task` is the name that the `needs` clause gives the token, as a parameter
list names a value. Contract entries may be named
(`fn.contract.explicit.named`). The token is erased, so `task.waker()` passes
nothing at run time. It is a std function that needs `&Suspend(k)` and returns
the pointer held in the context register, which is the address of this task's
control block.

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
        if let Some(waker) = self.state().waiting.take_first() {    // unlinks the first waiter and hands back its waker
            wake(waker);                                            // the receiver becomes runnable. It does not run yet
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

### Three rules every wait follows

- **Whoever wakes a waiter takes it off its list first.** `take_first` unlinks
  before the wake, so a second `send` wakes the next receiver and not the same
  one twice. The waiter's own `unlink` is then a no-op. It still does the work
  on the cancelled path, where nobody took the waiter off.
- **A woken task that leaves without taking what it was woken for passes the
  wake on.** Otherwise a value sits beside a sleeping waiter. So a wait takes
  before it leaves. After a wake it tries to take, cancelled or not, and it
  reports a cancellation only when nothing was there to take. A value that is
  there wins over a cancellation, so a receive can still succeed after its
  deadline has passed. `select` takes while it is still on both lists and only
  then unregisters. The source that loses keeps its value, and its
  `unregister` wakes that source's next waiter, because a wake was already
  spent on this task. `recv` unlinks first and takes second. That order is
  safe only because the channel belongs to one thread and nothing suspends
  between the two steps. A receiver fed from another thread must take first,
  as `select` does.
- **Across threads, the register comes before the last check.** On one thread
  nothing can run between the check and the register, so the order in `recv`
  is safe. A source fed from another thread is different. An item can arrive
  after the check found nothing and before the waiter is linked. The producer
  then sees no waiter and wakes nobody, and the task sleeps beside a ready
  item. So `register` links the waiter and reports whether the source is ready
  in one step, under the source's own lock, and a wait suspends only when
  every `register` said no. `unregister` promises in turn that no wake touches
  the waiter after it returns.

The rules are part of the contract of `Source`, described under "Choosing
between events", so a source that a user writes is held to them.

### Wakers and waiters

A waker names one task. It is a pointer to that task's control block, with no
vtable, no reference count and no allocation. `task.waker()` reads it through
the token, which is why the shared form `&Suspend(k)` is enough to make one.

A waiter is where a waker lives while its task waits.

```
struct Waiter {              // a slot in the waiting function's record. Linear
    waker: ..,               // which task to make runnable: a pointer to its control block
    fires: ..,               // empty, or a cancel scope to mark as fired before the task is woken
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

A waiter can do one thing besides waking its task: it can fire a cancel scope
first. A deadline's timer entry does, and so does the waiter that
`Cancel::when` leaves with its source. Each carries the scope, and waking it
sets the scope's fired bit before the task is made runnable. A plain wake
could not cancel anything: the task would wake inside whatever it was waiting
on, see no cancellation, and suspend again.

For comparison, Rust's `Waker` is a data pointer and a vtable, whose ownership
is the executor's choice. Common executors count references to it with atomics
and clone it into each registration.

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
// The control block keeps one state word: Running, Suspended or Runnable, plus a Notified bit.
// Every change to it is one atomic step wherever a waker on another thread can exist.

resume(task):                            // called by a scheduler loop
    keep this frame's stack pointer and frame pointer in the thread's scheduler slot
    context register = task; state = Running
    first run:  call the job's entry. Its frames build on the native stack above this one
    later runs: write the task's saved links back above this frame, and return into the leaf frame.
                That return is `suspend` returning to its caller
    ...  control comes back here when the task suspends, yields or its entry returns  ...
    if the entry returned: return Finished
    in one step: if Notified is set or the task yielded, clear Notified and make the state Runnable;
                 otherwise make the state Suspended
    if that made it Runnable: task.sched.enqueue(task)      // a wake or a cancellation landed while it was leaving
    return Suspended

suspend():                               // called by the running task
    tcb = the context register
    if cancelled(tcb): return Err(Cancelled)          // a scope on its chain has fired. See "Opening a cancel scope"
    if Notified is set: clear it; return Ok           // a wake already arrived
    walk the frame-pointer chain from here up to resume's frame, copying each frame's
        saved frame pointer and return address to just below tcb.rec_sp       // 16 bytes per frame
    switch the stack pointer and frame pointer back to resume's frame
    ...  later the loop calls resume(task) again, and execution continues here  ...
    if cancelled(tcb): Err(Cancelled) else Ok

wake(w):                                 // the same steps on one thread and across threads
    tcb = w's task
    in one step: if the state is Suspended, make it Runnable; otherwise set Notified
    if that made it Runnable: tcb.sched.enqueue(tcb)   // the wake hook. Across threads it also nudges the driver
```

- **After a resume, every native byte of the task's frames other than the
  links is garbage.** That is safe because each frame reloads what it needs
  from its record after a call that may suspend. The spike's tests write
  garbage to every register and to the native stack at each resume to check
  exactly this.
- **`resume`, not the task, marks the task `Suspended`**, after the switch,
  and in the same step it looks at the Notified bit. A wake or a cancellation
  from another thread that lands while the task is still leaving its stack
  re-queues it at once. So a task is never resumed while it is leaving, and no
  wake is lost. This ordering decides correctness. It is part of the design,
  not of the sketch.
- **Two more transitions are std's own.** `yield_now` goes through the same
  switch, but `resume` always re-queues the task at the back, whatever the
  Notified bit says. A wake followed by a `suspend` would not yield, because
  that suspension returns at once. The other is a `suspend` that does not look
  at cancellation. `join` uses it, and so does a driver that is waiting for
  the kernel to give a buffer back, because neither may return early. Such a
  wait is bounded by no deadline, and the cancellation is still pending when
  it returns.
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
| 1. Start | `perform` builds a request in its own record: the waker, the operation and an empty result. It fills a submission entry whose user data is the request's address. No system call is made yet | `read` tries `read(2)` on the non-blocking descriptor and gets "would block". It links a waiter in its record to the driver's entry for that descriptor, which `epoll_ctl` registered on first use, edge-triggered. The entry stores readiness, so an edge that is reaped while no waiter is linked is kept |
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

- **Cancellation.** The canceller sets its scope's fired bit and calls the
  same `wake`. `suspend` returns `Err(Cancelled)`. On io_uring, `perform` then
  submits a cancel for the request and suspends again, with cancellation not
  reported, until the completions of both the request and the cancel have
  arrived. The kernel holds the buffer until the first, and the second names
  the same record. On epoll, `read` unlinks its waiter and returns.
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
network, files and the clock each want their own, is open. The roots
themselves are in a proposed chapter. There, `perm.root` says a root takes no
parameters and `fn.entry.roots` lets `main` list roots only. `Here(t)` and
`Suspend(k)` take parameters, so both rules would change for the first
example's `main`. Open problem P5 covers a further conflict, with
`trust.import.roots`.

### One call, two kinds of kernel interface

| Step | Completion (io_uring) | Readiness (epoll, kqueue) |
| --- | --- | --- |
| Start | Fill a request in the caller's record and queue it on the ring. The request's address is the kernel's user data | Try the non-blocking system call. If it succeeds, return at once |
| Wait | Suspend. The scheduler submits everything queued with one system call per loop turn | On "would block", link a waiter in the record to the descriptor, and suspend |
| Finish | The completion's user data leads straight to the request. Store the result and wake the task | Readiness wakes the task, which tries the call again |
| Cancel | Submit a cancel for the request, and keep waiting until both completions have arrived, the request's and the cancel's. If the request finished anyway, return the real result | Unlink the waiter and return. The kernel holds nothing |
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

One rule keeps the record safe. A request's slot is released only after every
completion that can name it has been reaped: its own, the completion of a
cancel aimed at it, and that of a linked timeout. They arrive in no fixed
order, and a late one must not find the slot reused. A zero-copy send has a
second completion only when the first carries the kernel's "more" flag. The
first holds the byte count, and the buffer stays borrowed until the second
arrives. Without the flag, the first completion ends the operation.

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
| Zero-copy send | The call returns when the kernel's release notice arrives, where the first completion promised one, so the borrow covers all the time the kernel reads the buffer. That is about one round trip to the peer, and cancellation cannot shorten it ([io_uring_prep_send_zc(3)](https://man7.org/linux/man-pages/man3/io_uring_prep_send_zc.3.html)) |
| Zero-copy receive | Linear leases on buffers the kernel owns |
| Single-issuer rings | A `Ring<t>`. The kernel binds such a ring to the thread that made it, so making one and submitting to it both need `&Here(t)` |
| Waking a thread blocked in its ring | A message to that ring, or an eventfd |
| A full queue | The task waits for space. Never an abort |

Four limits are known:

- **A task suspended on a per-thread ring resumes where its completion
  arrives.** That suits local tasks and one ring per core. Work-stealing over
  per-thread rings needs a forwarding policy, which is undecided.
- **Pipelined zero-copy sends need an owned or leased buffer.** A call cannot
  return while it still holds a borrow.
- **Some requests cannot be cancelled once running**, disk I/O already issued
  to hardware among them. Their wait lasts until the kernel answers.
- **Under epoll, closing a descriptor must deregister it first.** epoll tracks
  the open file and not the descriptor number, so a duplicate of the
  descriptor would keep a stale entry alive.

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
| Async is a separate family of types | Waiting changes a function's return type, so every trait needs a twin | Effects live in contracts. Closures, `Iterator` and `Drop` would carry `Needs` and `NeedsMut` |
| `await` marks a wait but enforces nothing | The borrow checker has no notion of state lent between waits | The hold rule: a place reached through an accessor cannot be held across a call that needs its root exclusively |

### The 24 problems

The problems are grouped by the choice that causes them. Notes on Rust's
status are from the Rust project's [2026 "Just add async"
roadmap](https://goals.rust-lang.org/2026/roadmap-just-add-async.html). Twelve
are gone, one becomes a compile-time check, ten are reduced and one remains.
Three of those verdicts are conditional on an open problem, and the table says
which. The Rust column describes stable Rust with its common runtimes. Rows
14, 18, 19 and 21 are conventions of those runtimes and not requirements of
the language, and a Rust library can avoid them with explicit handles and
cooperative cancellation.

| # | Problem | In Rust | In this design | Result |
| --- | --- | --- | --- | --- |
|  | **Async is a second world of types** |  |  |  |
| 1 | Function colours | Sync code cannot call an `async fn` without a runtime. Libraries ship a blocking and an async version | One kind of function. "May suspend" is a contract entry, like "may allocate", and still spreads up signatures | Reduced |
| 2 | Every abstraction is built twice | Async closures are stable but still hit wrong `Send` errors. Async trait methods have no dynamic dispatch. Async iteration is not a 2026 focus, and destructors are still synchronous | Traits carry `Needs` and `NeedsMut`, so there is one `Iterator`, one closure family and one `Drop`. Two limits remain. An adapter whose two parts both suspend asks for the token twice (P3). A trait whose result cannot carry an error has nowhere to report a cancellation | Reduced |
| 3 | Recursion | A recursive `async fn` needs `Box::pin`, because its state would contain itself | A callee pushes its own record | Gone |
| 4 | The `Send` bound problem | Generic code cannot say that a trait method's future is `Send`. Return type notation is not stable | No future type exists to bound | Gone |
|  | **A computation is a value the caller holds** |  |  |  |
| 5 | `Pin` | State machines refer to themselves, so they must not move after the first poll. Hand-written futures need pin projection and often `unsafe` | Records never move | Gone |
| 6 | Inert futures | Nothing runs until polled. A missing `.await` does nothing, with only a compiler warning | A call runs. A spawned task is scheduled | Gone |
| 7 | Futurelock | A task stops polling a future that holds a resource another of its futures needs. Seen with `select!` on `&mut future`, `FuturesUnordered` and buffered streams ([Oxide RFD 609](https://rfd.shared.oxide.computer/rfd/609)) | Every started computation is a scheduled task | Gone |
| 8 | Size and copies | A future is as large as its largest state, with callees nested inline. Large futures are copied when moved or spawned and can overflow the stack | Records are laid out by liveness and never copied. Tasks with no bound pay chunk slack | Reduced |
| 9 | Compile time and errors | Every `async fn` is its own anonymous type, nested in its callers' types. Auto-trait checks see through them, and errors print them | No state-machine types. Adds a liveness and layout pass per function that may suspend. Not measured | Reduced |
|  | **Cancelling is dropping** |  |  |  |
| 10 | Cancel safety | `select!`, timeouts and `try_join` drop the losers at whatever `await` they reached. Messages are lost, writes are cut short, invariants are left broken. No signature shows it ([Oxide RFD 400](https://rfd.shared.oxide.computer/rfd/400)) | A cancelled suspension returns an error, and the callee chooses what to do. Linear values must be handled on that path. A value that may be discarded, a count of bytes written or a half-updated invariant can still be lost on `?` | Reduced. Checked for linear values |
| 11 | No cleanup that waits | `Drop` is synchronous, so a destructor cannot flush, close gracefully or wait for the kernel | `drop` may need `Suspend`, if RFC 0049 is accepted and P8 is settled | Gone, conditionally |
| 12 | Completion I/O cannot borrow | With io_uring the kernel may still write into a buffer after its future is dropped. APIs must take owned buffers | An operation holds its buffer until completion or acknowledged cancel | Gone |
| 13 | The scoped task trilemma | Children cannot be concurrent, parallel and borrow from the parent all at once, because a future holding the scope can be leaked ([Boats, 2023](https://without.boats/blog/the-scoped-task-trilemma/)). Spawn needs `'static`, hence `Arc` everywhere | Tasks cannot leak, and a scope waits for its children. How a job holds a borrow of its parent's is not designed yet (P1) | Gone, if P1 is settled |
| 14 | Detached tasks | Dropping a join handle detaches the task. Its error or panic is lost unless someone asks | No detach. Results are linear | Gone |
|  | **Thread safety is a marker on the whole value** |  |  |  |
| 15 | `Send + 'static` on spawn | One `Rc` or guard held across one `await` makes the whole future non-`Send`. The error appears at the spawn, far from the cause | No marker traits. Only thread-bound values are restricted, at their use | Reduced |
| 16 | Mutex across `await` | A std guard held across a wait deadlocks or fails the `Send` check. The async mutex is slower and invites problem 10 | A thread-bound guard cannot cross a suspension that may migrate. Among the tasks of one thread, a blocking lock held across a suspension still deadlocks, unless taking it needs the right to block (P6) | Checked, conditionally |
| 17 | Wakers are always `Send + Sync` | A single-threaded runtime must still supply a thread-safe waker. In common executors that means atomic reference counts when it is cloned and dropped | A same-thread wake is plain. A cross-thread wake handle is a separate type | Gone |
|  | **The runtime is ambient** |  |  |  |
| 18 | Runtime lock-in | Reactor, timers and spawn are found through thread-locals. I/O traits differ per runtime. A library built on one fails at run time under another | No ambient state, and std owns the traits. A library can still name one runtime's type | Reduced |
| 19 | Nested runtimes | `block_on` inside async code panics or deadlocks | Starting a runtime blocks the thread, which a task under a scheduler has no permission to do | Gone |
| 20 | Blocking calls | A blocking system call or a long computation stalls a worker thread. Nothing in a signature says "may block" | A blocking call needs a permission that a task under a scheduler lacks. Long computations are not caught | Reduced |
| 21 | Non-determinism | Time, randomness and I/O are ambient, so deterministic simulation needs every library to opt in | Every effect needs an `io` value or `&Os`, so single-threaded code that is not handed `&Os` is deterministic under `Sim`. The interleavings of a pool's threads are not covered | Reduced |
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

Sixteen costs are new. N1 to N4 and N12 are felt in the code users write, N13
to N16 in how a program behaves under load, and the rest by the
implementation. They are separate from the open problems listed before the
decisions. A cost is a price the design pays when it works, and an open
problem is a place where it does not work yet.

| # | Cost | Why it arises | Mitigation |
| --- | --- | --- | --- |
| N1 | Contracts carry the colour | `Suspend` appears in every signature that may suspend, and each std trait must decide whether it carries `Needs` | The token is found by type, so call sites do not change, unless P2 is settled by writing the index at each call. Decide the list of polymorphic std traits once |
| N2 | Suspensions are unmarked at the call site | There is no `await` | The checker enforces what the mark only signalled: no borrow of shared state crosses a suspension. Editors can show suspensions from contracts |
| N3 | Cancellation is not prompt | A task that computes without suspending, or shields for long, delays its canceller. In Rust, dropping a future that is not running ends it at once. Here a parent cannot abandon a child, or a kernel operation, that still uses its memory, so part of this wait cannot be designed away | Cancellation stays raised once set. `shield` requires a deadline. `Sim` and development builds report slow acknowledgements |
| N4 | Cancellation is reported through `Result`, where there is one | Cancellation arrives as a value, so error types must carry `Cancelled`. An interface whose result has no room for it, such as `join`, `Iterator::next`, `drop` or a comparator, must absorb the cancellation or not suspend (P7, P8) | A std convention for error types. Needs its own design |
| N5 | A branch is a task | Without a static bound, each branch of a `race` or join needs a record stack from the allocator. Even with inline storage, a branch pays for a control block, queue operations and a join, which a Rust combinator inside one task does not | Inline child stacks for branches with a bound. Pooled record stacks otherwise. For I/O, operations started and finished in two steps would need no task at all (direction 2, not designed) |
| N6 | Tasks with no bound need a chunk policy | A first chunk that is too large wastes memory. One too small is crossed often, at about 21 ns a crossing in the spike | Chunks are kept once allocated. Declared bounds remove the question where they exist |
| N7 | Backend burden | Link saving needs B1 and a check after register allocation. Re-entry adds a resume entry per function | Two strategies over one layout, chosen per backend |
| N8 | A call that could suspend but does not still pays | About 0.5 ns per frame for the store and reload. It shows in tight loops over buffered I/O | Keep hot loops in functions that need no `Suspend`. Under re-entry, spill only on the pending path |
| N9 | Compile time grows per instantiation | Whether a call may suspend is known only once the generic arguments are, so liveness, layout and the layout check run for each instantiation of a function that may suspend. Not measured | Measure on the compile-time benchmark before F1 is taken. Share one layout between instantiations whose suspending calls agree |
| N10 | Finding the running task | `suspend` and `task.waker()` read the control block through a context register. Reserving a register costs all code that register. A thread-local costs a load at each use | Choose per target, and measure both in the F1 spike |
| N11 | No value stays in a register across a call that may suspend | A resume restores only the links, so every live value is reloaded from its record afterwards. A loop around such a call loses register allocation across its iterations. N8 counts only the store and the reload | Under re-entry only the resumed path reloads. Keep hot loops in functions that need no `Suspend` |
| N12 | Early exits are wordy | A `Join` handle is linear, so no `?` may sit between a spawn and its join, and a failed spawn hands back a job that must be dealt with | Open problem P10 |
| N13 | Lazy start and acknowledged cancel add latency | In a local scope a child first runs when its parent next suspends. A canceller waits for every acknowledgement, and for a disk operation the kernel sets no bound on that wait | A pool scope can start a child on an idle thread at once. Measure both |
| N14 | Memory stays at its high-water mark | A declared bound is reserved in full, and a chunk once grown is kept. A long-lived task that briefly needed a large record keeps it. The spike reported one figure per connection, not reserved and live bytes apart | Report reserved and live bytes separately. Return wholly unused chunks at a suspension |
| N15 | Nothing bounds a burst or a turn | Spawning never suspends, so a producer can queue any number of children before one runs. A multishot source queues completions the same way. The loop's batch counts tasks and not time, so one long turn delays every completion behind it | A limit on a scope's children with a suspending wait for room, and a queue bound on multishot sources. Both need design. Measure tail latency before fixing the batch rule |
| N16 | A suspension costs more the deeper the call chain | Link saving copies a pair of links per frame, and re-entry returns and re-enters through every frame. The spike measured a chain of four | Measure at several depths in the F1 spike, against Rust tasks and against Rust combinators inside one task |

Three abilities are lost outright. A paused computation cannot be stored in a
struct and polled by hand; sources and tasks replace that. A callback entered
from foreign code cannot suspend, because foreign frames cannot be saved. Many
operations cannot be in flight inside one task at no cost per operation, as
`FuturesUnordered` or `join_all` over a `Vec` allow in Rust; here each one is
a task (N5). A fourth is in doubt. A foreign event loop, such as a GUI
toolkit's, can drive tasks only if its callback holds `&mut Here(t)`, and
where it would get one belongs to open problem P6.

## Beside other systems

Rust is the comparison this document was asked for, and it is not the only one
that matters. Most of the model already runs elsewhere: tasks in direct style,
scopes that wait for their children, cancellation that arrives at a
suspension, and authority handed down as a value. What would be new here is
the combination with ownership checked at compile time, linear values,
contracts the checker reads, and no collector. Whether that combination holds
together is what the open problems ask. Every system in the table is built and
in use, and nothing in this document is. No row says that one design is better
overall, because that depends on the workload.

| System | What it already does | Where this design differs |
| --- | --- | --- |
| [OCaml Eio](https://github.com/ocaml-multicore/eio) | Fibers in direct style. A switch waits for its fibers and releases its resources when its block ends. Cancellation contexts form a tree, with `Cancel.protect` for cleanup. The network, the file system and the clock are reached through values handed down from `main`. It has backends for io_uring and POSIX, and mocks for tests | The closest design to this one. In Eio a collector owns a fiber's memory, and passing authority as a value is a convention the compiler does not enforce. Here the checker is meant to enforce that a child's borrow ends before its scope does (P1), that no result or resource is dropped unseen, and that a contract names the authority a function uses (P5) |
| [Trio](https://trio.readthedocs.io/en/stable/reference-core.html) | Nurseries, and cancel scopes with deadlines and shields. It states two rules for every operation. Each one is a checkpoint, where a cancellation is delivered and the scheduler may switch, even when the work is ready. A cancelled operation did not happen, with each exception documented | The most precise semantics of the group, on a different implementation and with different performance goals. Its first rule answers starvation, which stays open here (problem 22). Its second is the precision this design has for queues and not yet for I/O operations |
| [Swift](https://github.com/swiftlang/swift-evolution/blob/main/proposals/0304-structured-concurrency.md) and [Kotlin](https://kotlinlang.org/docs/coroutines-cancellation.html) | Child tasks that cannot outlive their scope, and cooperative cancellation, in shipped compilers. Swift also checks at compile time what a child may capture, and rejects a child that mutates a variable of its parent | Both keep a marked family of functions, `async` in Swift and `suspend` in Kotlin. In both, as here, a computation that never suspends is not cancelled |
| [Go](https://go.dev/doc/go1.14) and [Java virtual threads](https://docs.oracle.com/en/java/javase/25/core/virtual-threads.html) | Direct style at scale, with no mark on a function that may wait. Since Go 1.14 a goroutine is preempted asynchronously, so a loop with no calls no longer holds up the scheduler. A Java virtual thread is pinned to its carrier thread during a foreign call | Both show that dropping the mark is not new. Neither tracks ownership or effects in types, and both rely on a collector. Preemption removes starvation, and this design cannot copy it as it stands, because its shared state rests on no other task running between two suspensions. Java's pinning is the limit this design has for a callback entered from foreign code |
| [Koka](https://koka-lang.github.io/koka/doc/book.html) and [Effekt](https://effekt-lang.org/docs/concepts/effect-safety) | Effects in function types, and functions that are polymorphic in the effects of their arguments. Koka's `map` has exactly the effect of the function it is given. In Effekt an effect in a signature is a capability the caller must supply | The references for P3. A `Needs` list is the same idea for permissions. Neither is evidence about a low-level I/O runtime |
| [Concurrent ML](https://cml.cs.uchicago.edu/pages/cml.html) | Synchronisation as a first-class value. An event can be offered, combined with `choose`, wrapped with `wrap`, and told through `withNack` that another event was chosen | Richer than `Source`, which only reports that a value is ready. Direction 5, after the open questions, takes this up |
| [Erlang and Elixir OTP](https://www.erlang.org/doc/system/sup_princ.html) | Isolated processes, supervisors that restart children under a restart limit, and shutdown with a time limit after which a child is killed | Stronger at containing faults. A process shares no memory, so it can be killed at any time. A task here may hold a borrow of its parent's memory, so it cannot be, and that is why decision F10 has no abort of one task |
| [Pony](https://tutorial.ponylang.io/reference-capabilities/reference-capabilities.html) | Reference capabilities, checked at compile time, that decide which references may be sent to another actor | A precedent for capabilities that make sharing between threads safe. Its unit is an actor that owns its data, and not a task that borrows from its parent |
| [Haskell `async`](https://hackage.haskell.org/package/async/docs/Control-Concurrent-Async.html) with STM | Scoped tasks: `withAsync` cancels its child when its block ends. `race` and `concurrently`. Waits that can be combined inside one transaction | Stronger at composing shared state. A cancellation there is an asynchronous exception, which can arrive between any two steps. Here it arrives only at a suspension |

Three things in these systems bear on this document directly.

- **A value that has arrived is not lost to a race.** Eio warns that with
  io_uring two reads may both have completed before the library learns of the
  first, so its `Fiber.first` cannot promise that only one branch did its
  work. This design meets the same fact from the other side: `select` takes
  only from sources that keep their values, and `race` returns every branch's
  outcome.
- **A cancelled operation did not happen.** Trio states this for every
  operation and documents each exception. The wait rule here says the same for
  queues: a wait takes before it leaves, so `Err(Cancelled)` means that
  nothing was taken. The I/O operations do not have their table yet (direction
  3).
- **One requirement for all the parts.** Koka's `while` takes a condition and
  a body and gives both the same effect variable, so one row of effects covers
  both. That is the shape of P3's candidate. What an effect row does not have
  is exclusivity. Both parts may use an effect at any time, and a permission
  borrowed exclusively can be with one part at a time, so the candidate also
  needs the hold rule.

What all of this leaves established is narrow. On paper there is a catalogue
of Rust's problems with a verdict for each, three of them conditional, a wait
protocol that review accepted as a paper design, and the spike's figures,
which are mixed: a suspend and resume took about half Rust's time in one
benchmark, while a server request used more user CPU and a connection more
memory. Not established: that the safety claims hold (P1, P9), that generic
code is written once (P3), that the contracts are simpler than what they
replace once P2, P3 and P5 are settled, and that the whole is faster than Rust
on a real workload. A prototype is what would settle these. It is the last of
the directions listed after the open questions.

## Decisions and open questions

### Open problems

Twelve places where the design does not hold yet. In each one, a sketch in
this document does not check against the language rules as they stand, or a
protocol is left unspecified. Each has a candidate fix, and none is decided.
The rules cited from RFC 0003 (`fn.contract.determined`, `trust.import.roots`)
and from RFC 0049 are themselves proposed. The last column names the decisions
and the Rust problems that wait on each one. The twelve differ in weight. P1
and P9 are about safety: until they are settled, the claims that a child may
borrow from its parent and that one thread's tasks may share state with no
lock are not established. P3 decides whether generic code is written once. P4
and P5 are integration, with the checker and with the I/O contracts. P2 is
mostly ergonomics, because writing the index at each call works today.

| # | Problem | Why it does not hold today | Candidate fix | Holds up |
| --- | --- | --- | --- | --- |
| P1 | A job cannot borrow from its parent | A `move` closure may not capture a place held by `&` or `&mut` (`fn.closure.move.capture`), so the job closures in the examples, which capture `io: &I`, are rejected. The entry traits carry no `Needs`, so a closure that borrows through a lent reference cannot implement them either. Nothing ties what a job borrows to the scope that runs it, so a loan that ends before the scope exits is not caught | Give the entry traits `Needs`. Have the scope hold what its jobs borrow until its exit. Hand shared values to a child as a parameter of its job, as `spawn` does in the async design record, where the runtime passes `io` to the child | F4, F13, problem 13 |
| P2 | The task index cannot be inferred | A generic parameter that occurs only in a `needs` entry is explicit. The call must write it or pass the entry with `#`, and it is never taken from a permission in scope (`fn.contract.determined`). So `io.read(..)` cannot find `k` from the one `Suspend` in scope, as every call here assumes. `Here(t)` has the same gap wherever no parameter's type names `t` | Three candidates. Make `Suspend` a bare token with no index, which reverses F8. Or keep the index and write it at each call, as a generic argument or by passing the token with `#`. That needs no change of rule, and every direct call of a function that may suspend then carries one more argument, which also marks it for the reader. It also needs a way to name the index inside a `move` closure, which no rule gives today. Or let such a parameter default to the index of the only matching permission in scope, which changes that rule | F8, every signature that suspends |
| P3 | One token cannot serve two parts of an adapter | An adapter combines its parts' permissions as a tuple, and a tuple in which two parts borrow one permission exclusively is rejected (`gen.trait.perm.modes` in RFC 0049). A `map` over a suspending iterator with a suspending closure asks for `&mut Suspend(k)` twice | Do not pass the token twice. Give the adapter one requirement that covers both parts' lists, in which a permission that both name appears once. Each call in the body borrows its part out of that one requirement and gives it back, and the hold rule rejects a body that still holds something borrowed through one part when it calls the other. That is not a merging of tuple entries. A tuple's parts are usable at the same time, so they must stay disjoint. How a contract writes such a requirement, as a union of lists or as a bound that one list covers another, is not designed. It changes RFC 0049 | F2, problem 2 |
| P4 | A scope's exit cannot suspend | `Scope::exit` needs only the scope's own token (`ops.using`). A task scope's exit waits for its children and a deadline's exit unlinks a timer entry, so they need `&mut Suspend(k)` or `&Here(t)`. An exit that suspends also puts a suspension at every `return`, `break` and `?` that leaves the block | Give `Scope` the associated `Needs` and `NeedsMut` that RFC 0049 gives `Drop`, and check each exit as the call it is | F4, F16 |
| P5 | A driver's effects are missing from its callers' contracts | Two things are missing, and they are separate. Authority: a kernel call needs `&Os` at each operation under `trust.import.roots`, not only when the driver is made, and `Conn::close_now` reaches the kernel with nothing. Effect on the thread: the blocking driver blocks it and needs `&mut Here(t)` at each call, a ring bound to its thread needs `&Here(t)`, and `Sim` needs neither. `fetch` lists only `&mut Suspend(k)`, whatever driver is behind `I` | Both need an answer. For authority, either `Os` is borrowed at each operation as `Heap` is, or the driver value is the authority, which amends `trust.import.roots`. That choice settles nothing about the thread. For the effect on the thread, either each driver states what a call needs as `I::Needs` and `I::NeedsMut` and every generic caller lists them, or the blocking driver hands each call to a worker thread and asks nothing of the caller's thread. A task of a scheduler loop cannot supply `&mut Here(t)` as things stand, so this half waits on P6 | F11, F15, problem 21 |
| P6 | `Here(t)` means two things | It says "this code runs on thread `t`", and it is also the right to block that thread. The loop needs the second exclusively while its suspended local tasks still hold the first shared, which no borrow expresses. A plain thread whose own task waits for a local child hangs if that suspension blocks the thread. Whether a short OS lock needs the right to block decides problem 16 | Split them: `&Here(t)` shared freely, and a separate linear right to block that the loop holds and never lends. Start a thread's own code as the first task of its loop. Both belong to the `Here(t)` design, which is parked | F9, F14, problems 16 and 19 |
| P7 | `join` cannot be bounded | `join` ignores cancellation, so a deadline opened around it has no effect, and two tasks that were handed each other's handles wait forever. It returns the child's result bare, so it could not report a cancellation if it saw one | Tie a handle to the task that spawned it, so that joins form a tree and no cycle is made of handles alone. Under a fired scope, `join` cancels that child and keeps waiting for its result. That makes a deadline reach the child. It does not bound the wait: a child that does not suspend, a wait on another resource, or a kernel operation that cannot be cancelled still holds the parent. Asking for cancellation by a time and returning by a time stay two different things | F3, F13 |
| P8 | A `drop` that suspends | Every block end, `break` and `?` that drops such a value becomes a suspension the reader cannot see. `drop` returns nothing, so it cannot report a cancellation and must shield itself or swallow it | Either a suspending `drop` shields itself with a deadline fixed by its type, or a value whose cleanup suspends is linear and closed by an explicit call, and no `drop` suspends. RFC 0049 allows both | F3, problem 11 |
| P9 | The accessor for shared state is trusted, and its condition is incomplete | `open()` returns a place that none of its parameters roots, and mutates through shared borrows of the tokens. `core.check.accessor-def` rejects both, so it has to be trusted. The fact it would rest on is that no other task of the thread runs between two calls that need `&mut Suspend`. That is not enough. One task can call `open()` twice on the same cell, or reach it again through a callback, and hold two mutable views of one value with no suspension anywhere | Add a guarantee that a view is exclusive while it lives. Three candidates. `open` holds the token exclusively for the life of the view, which also forbids two cells open at once and makes a call that cannot suspend look like one that can, unless the token is split in two parts. Or the cell keeps a run-time flag and refuses a second view, as Rust's `RefCell` does. Or the cell gives no views at all, only take and replace, as Rust's `Cell` does. Index the cell by its thread in each case | The shared-state section, and the channel under "How it runs" |
| P10 | An early exit with children still running | With a `Join` in hand, `?` does not check. A failed spawn hands back the job, and a closure that owns a linear value can be neither dropped nor taken apart, which is why the first example aborts. Whether a child may capture its scope to spawn siblings is not said | Reserve a child's storage in a step that can fail before anything is moved, and make the spawn itself unable to fail. Let the scope's exit join the handles whose results may be discarded | F13, cost N12 |
| P11 | Waiters that outlive a migration | A task in a pool scope links a timer entry or an epoll waiter on one thread and may resume on another, where unlinking would touch the first thread's structures. Firing a scope must also reach every task under it, across threads | Keep a task on its thread while it has a waiter linked there, or send the unlink to the owning thread. Keep each scope's children on a list that a fire walks under a lock | F14, F16 |
| P12 | The name `Scope` is taken | `Scope` is the trait that every `using` target implements (`ops.using`), so the task scope would be an `impl Scope for Scope` | Rename the task scope, for example `Tasks::local(..)`, `TaskScope` or `Nursery` | F13 |

P1, P2 and P3 come first, because every example in this document depends on
them. A candidate is not ready to be taken as a decision until it has
signatures, one case that must check and one that must not. The next section
gives those for P1, P3, P4, P5 and P9, as sketches that no compiler has
checked. Saying yes to a decision in the Decisions table does not settle the
open problem it waits on.

### Candidates in code

Five of the open problems have a candidate that can be written down and
tested: P1, P3, P4, P5 and P9. Each is given here as signatures, a case that
must check and a case that must not. They are sketches. No compiler has seen
them, because the chapters they rest on are proposed and not built. Each part
names the rule it would add or change.

The code uses the one spelling that checks under the contract rules as they
stand, in which a call writes the task index: `io.connect<k>(addr)`. That is
P2's second candidate used as a working spelling, and not a choice. Under a
bare `Suspend` or an inference rule the `<k>` goes away and nothing else
changes. How a call writes one generic argument out of several is not fixed by
the specification, so read `f<k>(..)` as naming `k` and no other parameter.
Two more names are provisional: `Tasks` for the task scope (P12), and `Call`
for the one-method trait that a closure implements.

That spelling has a limit that shows at once. A `move` closure implements its
trait's method with its body (`fn.closure.move.trait`), and no rule gives that
body a name for the method's own generic parameter. A job written as a closure
therefore cannot write `<k>` for its own task, and the jobs below are named
structs. The explicit spelling needs a way to name the index inside a closure.

#### P1: a job that borrows from its parent

The scope is told what its jobs share, and holds it until its exit. It takes
one shared value, which every job receives as a parameter, and one list of
permissions that jobs may borrow. A job never captures a borrowed place, so
`fn.closure.move.capture` is not in the way.

```
trait LocalJob<t: ThreadId, W> {
    type Out: ?Discard;
    type Needs: ?Discard + Fungible;                  // the permissions the job borrows, shared
    fn run<k: TaskId>(self, shared: &W) -> Self::Out
        needs(&Self::Needs, &Here(t), task: &mut Suspend(k));
}

impl<t: ThreadId, A: Allocator> Tasks<t, A> {
    // An accessor. `shared` and `&N` stay borrowed for as long as the place it yields is in use,
    // and `using` keeps that place in use until the end of the block.
    fn sharing<W, N: ?Discard + Fungible = ()>(&self, shared: &W) -> &Sharing<t, A, W, N>
        needs(&N);
}

impl<t: ThreadId, s: ScopeId, W, N> LocalScope<t, s, W, N> {      // what `using` binds: `Sharing`'s `Inside<s>`
    fn spawn<J: LocalJob<t, W, Needs = N>, k: TaskId>(&self, job: J) -> Result<Join<s, J::Out>, SpawnFailed<J>>
        needs(&Suspend(k));
}
```

The first case must check. The second must not, and its accepted form follows
it.

```
struct Echo { conn: Conn }
impl<t: ThreadId, I: Net> LocalJob<t, I> for Echo {
    type Out = ();
    type Needs = ();
    fn run<k: TaskId>(self, io: &I) needs(&Self::Needs, &Here(t), task: &mut Suspend(k)) {
        let _ = echo<k>(io, self.conn);
    }
}

fn serve<I: Net, t: ThreadId, k: TaskId>(io: &I, l: &Listener) -> Result<(), IoError>
    needs(&Abort, &Heap, &Here(t), task: &mut Suspend(k))
{
    let tasks = Tasks::local<t>(System);
    using conns = tasks.sharing(io);                    // holds `io` shared until the block ends
    loop {
        let conn = l.accept<k>()?;                      // accept: this `?` exits `conns`, which waits for the children
        conns.launch<k>(Echo { conn }).or_abort();      //   while `io` is still held. No child outlives what it borrows
    }
}
```

```
struct Log<a: Lifetime> { line: Ref<a, Buf> }           // its `Needs` is `Alive(a)`

let tasks = Tasks::local<t>(System);
using conns = tasks.sharing(io);                        // jobs of this scope may borrow no permission
{
    using (a, line) = buf.lend();                       // lifetime `a` begins inside the scope
    conns.launch<k>(Log { line }).or_abort();           // reject: the job's `Needs` is `Alive(a)`, the scope's is `()`
}                                                       // `a` would end here with the child still running

using (a, line) = buf.lend();                           // accept: lent before the scope is entered,
using conns = tasks.sharing<Alive(a)>(io);              //   and the scope holds `&Alive(a)` until its own exit
conns.launch<k>(Log { line }).or_abort();
```

- **What it rests on.** An accessor's arguments stay borrowed while the place
  it yields is in use (`core.check.accessor`), `using` holds its place to the
  end of the block (`ops.using`), and scopes exit in reverse order
  (`ops.using.order`). `sharing`, `spawn` and the scope's `enter` and `exit`
  are trusted declarations. Their condition is that a job runs only between
  `enter` and the return of `exit`.
- **What it changes.** `fn.closure.move.needs` says that a function which
  keeps a closure beyond the scope of a permission requires an empty `Needs`.
  `spawn` keeps the job beyond its own call but not beyond the scope's hold,
  and the rule would have to allow that.
- **What is left.** Several shared values go through references lent under one
  lifetime, as in the last case. A pool scope also needs the bound that says a
  job is safe on several threads, which is parked with `Here(t)`.

#### P3: one token for two parts of an adapter

The adapter asks for one requirement, written as a union of its parts' lists.
The spelling `Union<A, B>` is provisional.

```
impl<I: Iterator, F: Call<I::Item>> Iterator for Map<I, F> {
    type Item     = F::Out;
    type Needs    = Union<I::Needs, F::Needs>;
    type NeedsMut = Union<I::NeedsMut, F::NeedsMut>;      // a permission that both parts name is in it once

    fn next(&mut self) -> Option<F::Out> needs(&Self::Needs, &mut Self::NeedsMut) {
        let x = self.iter.next()?;      // accept: borrows the iterator's part out of the one requirement
        Some(self.f.call(x))            // accept: that loan ended when `next` returned
    }
}

// `Peek` stands for an iterator that can yield its next item in place, and `Refresh` for an adapter over one.
impl<I: Peek, F: Call<I::Item, Out = I::Item>> Refresh<I, F> {
    fn bad(&mut self) needs(&mut Union<I::NeedsMut, F::NeedsMut>) {
        let slot = self.iter.peek_mut();    // an accessor: the place it yields keeps the requirement borrowed
        let y = self.f.call(*slot);         // reject: the closure's part may be the same permission, and `slot` holds it
        *slot = y;
    }
}
```

- **The rule it adds, in two halves.** Where `A` and `B` are known,
  `Union<A, B>` is the tuple of their parts with a part that both name kept
  once. `Union<Suspend(k), Suspend(k)>` is `Suspend(k)`, and a caller that
  holds one token discharges it. Where one of them is not known, as in the
  bodies above, the union is a single permission. A call that needs one part
  borrows the whole union for the length of that call, so the hold rule sees
  one permission and rejects any overlap.
- **Against a tuple.** With `(I::NeedsMut, F::NeedsMut)` the body holds two
  separate permissions and `bad` checks. That is sound, because
  `perm.tuple.parts` has made the caller supply two different permissions, and
  it is why a caller with one token is turned away. A tuple's parts are usable
  together and must be disjoint. A union's parts may be the same and are never
  usable together. An adapter chooses one or the other.
- **What is left.** A permission that one part reads and the other takes
  exclusively has to end up in the exclusive list, as `fn.closure.move.needs`
  does for a closure under RFC 0049. How the two lists say that in a generic
  body is not worked out.

#### P4: a scope exit that suspends

`Scope` gains the two lists that RFC 0049 gives `Drop`, and `enter` and `exit`
borrow them.

```
trait Scope {
    type Key: Logical;
    type Inside<k: Key>;
    type Token<k: Key>;
    type Needs: ?Discard + Fungible;          // new
    type NeedsMut: ?Discard + Fungible;       // new

    fn enter(&self) -> (k: Key, x: Inside<k>) needs(&Needs, &mut NeedsMut) gives(Token<k>);
    fn exit<k: Key>(&self) needs(Token<k>, &Needs, &mut NeedsMut);
}

impl<t: ThreadId, j: TaskId, A: Allocator, W, N> Scope for Sharing<t, j, A, W, N> {
    type Needs    = Here(t);
    type NeedsMut = Suspend(j);               // the exit waits for the children, so it suspends the task that opened it
    ..
}
```

The task scope's type gains the index of the task that opens it, as in
`Tasks::local<t, k>(System)`, because `NeedsMut` has to name that task's
token. `Lending<T>` sets both lists to `()`, so lending is unchanged. A
deadline's scope sets `Needs = Here(t)`, for the timer entry it unlinks.

```
// accept: `serve` above. The `?` after `accept` exits `conns`, and `&mut Suspend(k)` is in scope for that exit.

fn count<t: ThreadId, k: TaskId>(tasks: &Tasks<t, k, System>, stats: &Stats) -> u32
    needs(&Here(t), task: &Suspend(k))            // shared: the contract says this function does not suspend
{
    using s = tasks.sharing(stats);               // reject: `enter` and `exit` need `&mut Suspend(k)`, held shared here
    ..
}
```

- **The rule it adds.** Each `enter`, and each `exit` that `using` inserts at
  the end of the block and before a `return`, `break`, `continue` or `?`, is
  checked as a call written at that point, and its needs are found in scope
  there. It is the rule RFC 0049 proposes for `drop` (`values.drop.call`),
  applied to `ops.using`. `core.check.enter` passes the lists.
- **What follows.** Each of those points is a suspension when the scope's exit
  suspends. A view of shared state cannot be in use across one, and facts
  about shared state are dropped there.

#### P5: authority and the thread, in the driver's two lists

A driver states what a call needs in two lists, as an allocator states `Heap`
(`mem.alloc.heap`). The I/O traits carry the lists through, and every generic
caller lists them.

```
trait Complete {
    type Needs: ?Discard + Fungible;        // what a call reads: the authority, and the thread for a ring bound to it
    type NeedsMut: ?Discard + Fungible;     // what a call takes exclusively: the thread, for a driver that blocks it
    fn perform<O: Op, k: TaskId>(&self, op: O) -> O::Out
        needs(&Self::Needs, &mut Self::NeedsMut, task: &mut Suspend(k));
}

impl<t: ThreadId> Complete for Ring<t>     { type Needs = (Os, Here(t)); type NeedsMut = ();      .. }
impl<t: ThreadId> Complete for Blocking<t> { type Needs = Os;            type NeedsMut = Here(t); .. }
impl              Complete for Sim         { type Needs = ();            type NeedsMut = ();      .. }

fn fetch<I: Net, k: TaskId>(io: &I, addr: Addr) -> Result<Page, IoError>
    needs(&I::Needs, &mut I::NeedsMut, task: &mut Suspend(k));
```

```
// In a task of thread t's loop, which holds `&Os`, `&Here(t)` and `&mut Suspend(k)`:
fetch<k>(&ring, addr)        // accept: asks for `&(Os, Here(t))` and nothing exclusive
fetch<k>(&sim, addr)         // accept: asks for nothing
fetch<k>(&blocking, addr)    // reject: asks for `&mut Here(t)`, and a task of the loop holds `Here(t)` shared

// In the entry of a plain thread, which holds `Here(t)` whole:
fetch<k>(&blocking, addr)    // accept
```

- **Authority.** Each kernel call borrows `Os`, so `trust.import.roots` holds
  with no amendment. `Conn::close_now` needs `&I::Needs` like any other
  operation, which means a connection's type names its driver. A job's `Needs`
  (P1) carries the list to the children: `tasks.sharing<I::Needs>(io)`.
- **The thread.** The blocking driver is rejected inside a scheduler loop by
  an ordinary missing permission. A driver that hands each call to a worker
  thread would set `NeedsMut = ()` and be accepted there. Whether a task can
  ever be lent the right to block is P6.
- **The other way.** If the driver value is the authority, `Os` leaves the
  lists, the thread entries stay, and `trust.import.roots` is amended to let a
  value stand for a root.
- **What it costs.** Two more entries in the contract of every generic
  function that does I/O.

#### P9: one view of shared state at a time

Three candidates. Each is trusted code with a condition that is now complete:
the cell is reached from one thread, no other task runs while a view exists,
and one task cannot hold two views of one cell.

```
// (a) Checked at compile time. A view holds the token exclusively.
impl<t: ThreadId, T> LocalCell<t, T> {
    fn open<k: TaskId>(&self) -> &mut T                       // a trusted accessor
        needs(&Here(t), task: &mut Suspend(k));
}

let s = stats.open<k>();
s.hits += 1;                          // accept
let again = stats.open<k>();          // reject: `s` is used below, and it holds the token
s.last = now;

let a = hits.open<k>();
let b = misses.open<k>();             // reject as well, though the cells differ. That is this candidate's price
a.n += b.n;
```

```
// (b) Checked at run time, as Rust's `RefCell` is. A view is a `using` block.
impl<t: ThreadId, T> LocalCell<t, T> {
    fn view<k: TaskId>(&self) -> &Viewing<t, T>               // an accessor: the token stays borrowed, shared,
        needs(&Here(t), task: &Suspend(k));                   //   until the block ends, so nothing inside suspends
}
impl<t: ThreadId, T> Scope for Viewing<t, T> {
    type Key = Lifetime;
    type Inside<a> = Option<RefMut<a, T>>;                    // `None` when a view of this cell is already open
    type Token<a> = Alive(a);
    ..                                                        // `enter` tests and sets a flag in the cell. `exit` clears it
}

using v = stats.view<k>();
let Some(s) = v else { return Err(Busy) };
add_hit(s);                           // accept
using w = stats.view<k>();            // accept, and `w` is `None` when it runs: the cost is one flag test for each view
io.sleep<k>(TICK)?;                   // reject: the block holds the token shared, and a suspension needs it exclusively
```

```
// (c) No views, as Rust's `Cell` has none. Values go in and out whole.
impl<t: ThreadId, T> LocalCell<t, T> {
    fn replace(&self, x: T) -> T needs(&Here(t));             // no token: nothing in here suspends or calls back
    fn get(&self) -> T where T: Copy needs(&Here(t));
    fn set(&self, x: T) where T: Discard needs(&Here(t));
}

hits.set(hits.get() + 1);             // accept. There is no view to open twice

// The method this candidate must not offer:
fn with<R>(&self, f: |&mut T| -> R) -> R needs(&Here(t));    // `f` could reach the same cell while it holds `&mut T`
```

- **(a)** catches the error at compile time. It also forbids two different
  cells open at once, and it makes every function that opens a cell look like
  one that may suspend, so `send` loses the contract that says it cannot. It
  is usable only if the token is split into a right to suspend and a right to
  touch shared state, and that split is not designed.
- **(b)** needs no new rule. It costs a flag in the cell and a test for each
  view, and the second view shows up when the program runs.
- **(c)** needs no new rule and no flag. A compound value such as a queue has
  to be swapped out and put back, and code that reaches the cell in between
  sees the stand-in, which is a logic error and not an unsound one.
- **(b) and (c) can both exist**, as `RefCell` and `Cell` do, and (a) can be
  added later without changing either.

### Decisions

Sixteen decisions, in the order the document presents them. Each is proposed
with a recommendation of yes, and none has been taken. Ten of them wait on an
open problem above, which names them in its last column. C numbers refer to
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

- Which confinement rule keeps `Here` and `Suspend` from being lent to another
  task or thread? This is parked with the `Here(t)` design, as is the question
  of lock levels on the two tokens.
- `main` lists five permissions in the first example. Do `Os`, `Here` and
  `Suspend` join the root permissions as written, or does `main` get a shorter
  form?
- Is one `Os` root enough, or do the network, files and the clock each want
  their own?
- Which std traits carry `Needs`? `Ord`, `Hash` and formatting are the hard
  cases.
- How do error types carry `Cancelled`?
- What contracts do the `Source` methods carry, given that a same-thread
  source reaches its state through the token?

Tasks and scheduling:

- Does leaving a scope through `?` cancel the children, or only wait for them?
  As written it waits.
- Should a child start at once instead of being queued? That runs the child to
  its first suspension, and makes `spawn` a suspension point.
- Work-stealing needs cross-thread wake handles whose lifetime the threading
  study left open, and a forwarding policy for completions on per-thread
  rings. A handle that fires a cancel scope from another thread has the same
  lifetime question.
- Starvation remains. Is a hog detector in `Sim` and development builds
  enough, or is a yield budget wanted? Direction 4 below sketches one.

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
  the runtime? Either way the timer structure must link its entries in place,
  as a pairing heap or a timing wheel does, because a heap kept in an array
  would allocate on a wait.
- The wait protocol has no executable model. A small Lean or TLA+ model of the
  state word would check a wake before the register, a wake during a suspend,
  a repeated wake, a cancellation that arrives after a sender has picked the
  receiver, a source that gains a value while the loser of a `select`
  unregisters from it, a cancellation during `join` and both orders of
  io_uring's two completions, before any code is written.
- The cases under "Candidates in code" are sketches in a document. None is a
  litmus file yet, because the compiler does not build the proposed chapters
  they rest on. P6, P7, P8, P10 and P11 have no cases at all.

### Directions not yet in the design

Six directions came out of review. Each would add to the design or reshape a
part of it. None is designed and none is a decision. They are in the order the
review ranked them.

1. **One permission for each fact.** Two tokens carry five facts today.
   `Here(t)` says which thread the code runs on and is also the right to block
   it (P6). `Suspend(k)` names the task, is the right to suspend, and guards
   the state that one thread's tasks share (P9). Keeping apart the facts that
   some signature needs apart would settle P6 and supply the split that
   candidate (a) of P9 waits for. It bears on P2 as well, because a right to
   suspend that is separate from the task's identity need not carry an index.
   Each new permission lengthens contracts (N1), so the split should stop
   where no signature tells two facts apart. This is the `Here(t)` design,
   which is parked, and it needs P3's rule for one requirement that serves
   several calls in turn. The spelling of `Here(t)` is open with it. `Pin(t)`
   and `Bind(t)` have been suggested as sharper. `Pin` would be read as Rust's
   address pinning, and it sits beside "pinned token", which means something
   else in this language. `Bind` meets a socket's `bind`. Both also name a
   consequence: what the token says is where code is running, and a task is
   tied to its thread because it holds the token across a suspension.
   `OnThread(t)` says the fact, and `Block(t)` would name the right to block
   if the two are split. Nothing is renamed until the split is decided.
2. **Operations that are started and finished in two steps.** Starting an
   operation would return a linear handle bound to a scope. The handle keeps
   the loan of the buffer, it is a `Source`, and taking the result consumes
   it. Leaving the scope with a handle outstanding cancels the operation and
   waits until the kernel has retired it, and only then does the loan end. One
   task could then keep many operations in flight, as pipelined requests need,
   with no child task for each. For I/O that gives back most of what N5 and
   the third lost ability give up. It is built from parts the design has:
   linear values, scopes and `Source`. It needs a scope exit that may suspend
   (P4), a home for an operation's state that does not move while the kernel
   points at it, and a bound on how many are outstanding.
3. **What cancellation means for each operation.** Three events are distinct:
   the caller sees `Err(Cancelled)`, a result becomes visible, and the kernel
   stops using the buffer. For each operation the design owes a row that says
   whether a cancelled call did nothing or made progress it must report, and
   who owns each linear value afterwards. The cases that decide it are a read
   cancelled after bytes arrived, a write that was partly sent, an accept that
   produced a connection, and a zero-copy send whose buffer the kernel still
   holds. The I/O section says how a cancel request is retired, and that a
   request which finished anyway returns its real result. It does not give
   this table.
4. **Fairness and limits as contracts.** A call that finds its work ready
   returns without suspending. A task whose work is always ready therefore
   never yields and never sees a cancellation. One direction is a budget for
   each task, kept in its control block and spent by calls that complete
   without suspending. When it runs out, the next such call goes through the
   scheduler and reports a pending cancellation. Only calls that already need
   `&mut Suspend` are touched, so a region that must not suspend stays whole.
   [Tokio's
   budget](https://docs.rs/tokio/1.49.0/src/tokio/task/coop/mod.rs.html) is
   the precedent: a task has 128 units, and the library's operations spend
   them. That would bring parity with Rust on Tokio for loops over I/O. A loop
   that computes with no call that may suspend still never yields, so problem
   22 remains. Limits belong with the budget: on a scope's children, on
   outstanding operations and on buffered data (N15), with capacity reserved
   before a linear value is moved (P10).
5. **Selection by offer.** A `Source` reports that a value is ready, and the
   task then takes it. That settles ownership when the operation is a take.
   The channel's `send` never waits, since a full queue hands the message
   back. A send that waits for room, or a channel with no buffer, puts a
   linear message into the choice: several sends are offered and exactly one
   may commit. A Concurrent ML event is offered, then committed or withdrawn,
   and the branches not chosen are told. A `Source` with those three steps
   would cover sends and rendezvous. The rule that a wait takes before it
   leaves is the commit step for the one case of taking.
6. **A small executable core before more claims.** One local scheduler, scoped
   borrowing, generic composition of requirements, cancellation, and I/O on
   borrowed buffers. With it come cases that must check and cases that must be
   rejected, a model of the wake, cancel and retire protocols, and link saving
   measured against re-entry on the same workloads, including tail latency,
   retained memory, deep call chains and loops whose work is always ready.
   This is the step that would show whether the guarantees survive being
   combined. It is building and not design, it rests on proposed chapters that
   the compiler does not build yet (RFC 0003 and RFC 0049), and when it
   happens is not decided here.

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

The systems in "Beside other systems" are linked from its table. Each row was
checked against the page it links on December 10, 2026.
