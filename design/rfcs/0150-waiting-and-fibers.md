# RFC 0150: Waiting, fibers and cancelling

- **Status:** proposed
- **Issue:** issues/waiting-and-fibers.md
- **Supersedes:** none

## Summary

A function that may wait says so with a permission, `&mut Suspend`. That one mark works for threads and
for fibers, which are light threads that share an OS thread. There is no `async` and no `await`, and no function exists twice.

```proverb-loose
fn handle(mut conn: TcpStream) -> Result<(), IoError> needs(&mut Suspend) {
    let request = conn.read_request()?;     // may wait
    let reply = answer(&request);           // can't: `answer` doesn't list `Suspend`
    conn.write_all(&reply)
}
```

Fibers, groups, pools, cancelling and `select` are std functions and types. The language gains `Suspend`
at the entries of a program, a rule about C functions that wait, and one addition to `using`: a scope says what its block needs and what it holds. The
compiler learns to keep a waiting fiber in little memory.

It builds on [0134](0134-threads-and-shared-memory.md). [0151](0151-runtimes-io-and-simulation.md) says how a runtime is made. It uses the lifetimes of [0145](0145-one-lifetime-per-block.md), `x.*` of [0148](0148-deref.md) and, for cleanup that waits and for `Merged`, RFC 0049, which is still a proposal. Nothing here is
built. Accepting it authorizes the build and the trust listed at the end.

## Motivation

A server with 100,000 connections can't have 100,000 threads. A waiting thread takes about 10 KB before the kernel's part, and
a waiting task in Tokio 1.5 KB. But Rust's way to get there split its libraries in two. A blocking function called in async code stops every other task on the
thread, and nothing warns of it. A future that is dropped halfway loses what it held. Cleanup can't wait.

## Design

### `Suspend`

It means *this function may stop here, and other code runs until it is woken*. In a plain thread the operating
system runs the other code, and in a fiber our scheduler does. `recv` finds out at run time which it is in.

It is lent with `&mut`, and each thread and fiber has one. So code that holds it keeps everything it calls from waiting. That is all that a lock block
is made of (0134), and a block over data that the fibers of a thread share:

```proverb-loose
fn count(hits: &LocalMutex<u32>, inbox: &mut Receiver<u32>) -> Result<(), Stop> needs(&mut Suspend) {
    let n = inbox.recv()?;
    using hits.lock() as mut h { h.* += n; }     // no other fiber can run in here, so no lock is needed
    Ok(())
}
```

A program without fibers gets something from it too: a function that must not block, in an audio callback say, can't call one that does,
however deep.

The price is the entry in every signature from there up.

### Starting fibers

```proverb-loose
fn both(a: Addr, b: Addr) -> (Page, Page) needs(&mut Suspend, &Spawn, &Abort) {
    fiber::run([a, b] || needs(&mut Suspend, &Schedule, &Abort) {
        let left = fiber::spawn([a] || needs(&mut Suspend) { fetch(a) }).or_abort();
        let right = fetch(b);
        (left.join(), right)
    })
}
```

`fiber::run` starts a scheduler and returns when all its fibers have ended. They stay on its thread, so what they share needs no lock. One that
uses something tied to the thread is started with `fiber::spawn_on<t>`, which lends it the thread's `Current<t>`.
`fiber::pool(8)` is for fibers that may continue on another thread. Those take only what has `Send`, and can't get hold of
anything tied to a thread, since that asks for a `Current`, which they don't have.

A handle must be joined. Mostly one uses a group, which looks after its fibers:

```proverb-loose
using fiber::group() as mut g {
    let left = g.spawn([a] || needs(&mut Suspend) { fetch(a) }).or_abort();
    let right = fetch(b)?;            // on an error `left` is cancelled, then we leave
    Ok((left.join()?, right))
}
```

Fibers that use lent data are started in `fiber::scoped_group<k>()`, and only there. A fiber can get hold of its own handle by way of another fiber, so a handle alone doesn't keep the loan alive. The block does.

Leaving a group cancels what still runs and waits for it. `g.wait()` lets the fibers finish. If one forgets it, the work is
cancelled each time, which shows in the first run. If groups waited instead, a forgotten cancel would hang the program, and only
when the error happens. The other side of it: a server whose `accept` fails leaves its block, and its open connections are cancelled. If they should finish, it calls `g.wait()` on that way out too. The compiler can't warn of a missing `g.wait()`, since it doesn't know what a group is.

The locals of a block go before its end, so a value that is opened in the group's block is dropped while the fibers still run. Its `drop` may use them, to say goodbye through a fiber that writes, for example. If it waits for a
fiber that only ends when it is cancelled, it has to be opened before the group:

```proverb-loose
let s = Session::open(..);            // its `drop` waits until the fiber below is gone
using fiber::group() as mut g {
    g.spawn(..).or_abort();
    let n = inbox.recv()?;            // on this way out too: first the group ends, then `s`
    ..
}
```

Cancelling before the locals are dropped would help the second kind of value and break the first. With this order the program can choose, by where it opens the value.

### No fiber keeps its thread to itself by waiting

A fiber gives its thread up where it waits. But a fiber that finds the next message there each time never has to. So std counts: after at most 128 waits in a row that found what they wait for, the next one
first lets the others run. Nothing shows in signatures, since each of these calls lists `&mut Suspend` anyway, and a program can't rely on it that one of them doesn't let others run.

A long computation doesn't wait at all. It calls `yield_now()` now and then, and lists `&mut Suspend` for it:

```proverb-loose
fn checksum(bytes: &[u8]) -> u32 needs(&mut Suspend) {
    let mut sum = 0u32;
    for i in 0..bytes.len() {
        sum = sum.rotate_left(5).wrapping_add(bytes[i] as u32);
        if i % 65536 == 65535 { yield_now(); }
    }
    sum
}
```

128 is a limit, which std may lower without changing what a program means. The count is of waits and not of time, so a simulated run (0151) can be repeated. In a simulation the seed decides before each wait whether others run first. So a run finds code that relied on the opposite, which 128 waits in a row would hide.

`yield_now` is in `std::task`, with the other functions that threads and fibers share.

### What a block needs and holds

A group's exit waits, and today an exit can need nothing but what the scope itself gave. So a scope states two more things, as types:

```proverb-loose
type NeedsMut = Suspend;     // a group: found at the start and lent to the exit. The body may use it too
type Holds = Suspend;        // a lock block: the same, but the body can't use it
```

With `Holds` anyone can write a block in which nothing waits. The language knows nothing of locks.

### Memory

A fiber keeps only what has to outlive a wait. Everything else is on the thread's stack, which all its fibers share. It starts with a small
block, 2 KB say, and gets another when calls that wait go deeper, and gives it back when they return. The compiler leaves the check out where the first block is sure to be enough.

If there is no memory at the start, `spawn` hands the job back. If there is none later, the process ends, as with a full
stack. Signatures don't show that, as they don't show the stack.

### C functions that wait

```proverb-loose
import c "db.h" {
    trusted "waits for the server's answer"
    fn db_query(c: &mut db, n: u32) -> i32 needs(&mut Suspend, &Host);
}
```

The declaration has to say it, as it has to say `&Abort`. In return the call does the right thing in a fiber: it runs on a helper
thread, which takes about 20 µs there and back, while other fibers go on. So its arguments must have `Send`. A function that depends on its thread lists
that thread's `Current` and isn't moved. C that lies about this blocks the thread. That is as with every claim about C, and the build lists them all.
`&Host` is there because the function talks to the system by itself (0151).

If C calls back into Proverb and that waits, the whole thread waits, fibers included. C's frames lie on the thread's stack, and a scheduler can't leave them.

### Cancelling

The fiber is told, and stops by itself:

```proverb-loose
let job = inbox.recv()?;                  // Err(Stop::Cancelled)
if let Err(back) = out.send(job) {        // cancelled while sending: here is the job again
    return save(back);
}
```

- Every wait for something that may never come reports it, and so does every later one. So ignoring one error doesn't keep a fiber alive.
- `lock()` and `join()` don't report it. A lock block is short, and what a `join` gives must not be lost. To wait for a fiber for a limited time, one uses `select` on its
  handle and a timer.
- What the fiber started is cancelled with it, whoever has the handle by then.
- A wait either happened or it didn't. `Err(Stop::Cancelled)` from `recv` says that no message was taken. If the message came first, `recv` gives it, and the next wait reports the request.
- Values stay with the fiber. One that must be used up can't be lost.
- `using timeout(d)` gives a block a limit. `using shield(d)` gives cleanup some time in which waits work again.
- A loop that never waits has to ask `cancelled()`.
- One can't kill a single fiber or thread, since it may hold a lock or lent memory. `using abort_after(d)` ends the process if something is stuck.

`?` doesn't convert errors (RFC 0002), so in a function with another error type one writes `inbox.recv().map_err(..)?`. `Result` gets that function.

### Waiting for the first of several things

```proverb-loose
let mut turns = Turns::new();
loop {
    match turns.select((&mut inbox, &mut tick))? {
        First::A(Some(msg)) => deliver(msg)?,
        First::A(None) => return Ok(()),
        First::B(_) => ping()?,
    }
}
```

`select` takes from exactly one source and leaves the others alone. If several are ready, it takes the one that went longest ago, and `turns` remembers that. If only one is ready, it goes again. So a source that is always ready waits for each other one at most
once, however busy they are, and runs can still be repeated. Nobody has gone yet in a new `Turns`, and then the order in the tuple decides:

```proverb-loose
Turns::new().select((&mut answer, &mut limit))?       // once: if both are there, the answer wins
Turns::new().select((&mut urgent, &mut normal))?      // the same line in a loop: always the urgent one first
```

The sources stand in one tuple, as the locks do in `(&from, &to).lock()`, so there is one `select` for two to eight of them.

A receiver gives an `Option`, which is `None` once nobody can send any more. Such a receiver is always ready. To go on with the others, a loop has an `Option<Receiver<T>>` and sets it to `None`, which is never ready. Any type can take part through the trait `Source`. `select` tries all, lets each note who waits, tries all again and only then sleeps, so nothing that happens in between is missed. Whoever writes a source changes its state first and wakes after that. If a wake reaches a fiber that has meanwhile taken from another
source, the next one that waits there is woken in its place.

### What `Deadlock` covers

Every wait is built on `wait_until_woken`, which needs `&Deadlock`. std's own waits do without it in their signature where they wait for an event, such as a message, or where no
holder can be waiting, as with a lock block. A lock written elsewhere shows it, and so does `Semaphore::acquire`, since a permit may be held over a wait. So only the
blocks of `Mutex` and `RwLock` come with a promise. The entry isn't a complete list of locks either: a channel with one message in it works as a lock, and shows nothing. Two fibers that each wait for the other's message still wait forever.

### Cleanup that waits

With RFC 0049 a `drop` lists what it borrows. That may be `&mut Suspend`, so a connection can say goodbye when it goes out of scope. Its owner then can't drop it
in a lock block, and the signature of every function that drops one says that it may wait.

In a fiber that was cancelled, a wait in a `drop` ends at once with an error, as everywhere else. A goodbye that should still be tried goes into a `using shield(d)`. Shielding every `drop` would keep a cancelled fiber alive for as long as anybody's cleanup likes to wait.

Closing a file or a connection is different, since it can't be left undone: the caller has no handle any more. It doesn't report a request, and returns when the system has closed the thing (`std.io.close` in 0151).

std doesn't use a `drop` where cleanup can fail and that matters. A buffered writer has to be ended by `w.finish()?`.

## Rules

| Rule | Examples |
|---|---|
| `perm.suspend` | `litmus-packages/fibers/second-suspend.reject.json`, `litmus-packages/fibers/wait-that-does-not.reject.json`, `litmus-packages/fibers/wait-that-says-so.accept.json` |
| `suspend.primitive` | `litmus-packages/fibers/message-that-serves-as-a-lock.accept.json`, `litmus-packages/fibers/own-lock-that-says-so.accept.json`, `litmus-packages/fibers/own-lock.reject.json`, `litmus-packages/fibers/semaphore-unmarked.reject.json`, `litmus-packages/fibers/semaphore.accept.json` |
| `suspend.where` | `litmus-packages/fibers/one-function-for-both.accept.json` |
| `suspend.foreign` | `litmus-packages/fibers/import-calls-back-into-a-wait.reject.json`, `litmus-packages/fibers/import-that-waits-on-its-thread.accept.json`, `litmus-packages/fibers/import-that-waits-with-a-right-of-its-thread.reject.json`, `litmus-packages/fibers/import-that-waits-with-local-data.reject.json`, `litmus-packages/fibers/import-that-waits.accept.json` |
| `fiber.run` | `litmus-packages/fibers/fiber-on-its-starters-thread.accept.json`, `litmus-packages/fibers/one-function-for-both.accept.json`, `litmus-packages/fibers/run-without-suspend.reject.json`, `litmus-packages/fibers/two-fibers.accept.json` |
| `fiber.schedule` | `litmus-packages/fibers/spawn-without-a-scheduler.reject.json`, `litmus-packages/fibers/two-fibers.accept.json` |
| `fiber.spawn` | `litmus-packages/fibers/fiber-asks-for-a-root.reject.json`, `litmus-packages/fibers/fiber-asks-for-its-starters-thread.reject.json`, `litmus-packages/fibers/fiber-forgotten.reject.json`, `litmus-packages/fibers/fiber-handle-to-a-thread.reject.json`, `litmus-packages/fibers/fiber-on-its-starters-thread.accept.json`, `litmus-packages/fibers/spawn-without-a-scheduler.reject.json`, `litmus-packages/fibers/two-fibers.accept.json` |
| `fiber.yield` | `litmus-packages/fibers/yield-in-a-lock-block.reject.json`, `litmus-packages/fibers/yield-in-a-long-computation.accept.json`, `litmus-packages/fibers/yield-unmarked.reject.json` |
| `fiber.group` | `litmus-packages/fibers/first-answer-wins.accept.json`, `litmus-packages/fibers/group-handle-leaves.reject.json`, `litmus-packages/fibers/group-over-lent-data.accept.json`, `litmus-packages/fibers/group-result-that-must-be-used.reject.json`, `litmus-packages/fibers/group.accept.json`, `litmus-packages/fibers/scoped-group-handle-leaves.reject.json`, `litmus-packages/fibers/value-opened-before-its-group.accept.json` |
| `fiber.pool` | `litmus-packages/fibers/pool-fiber-asks-for-its-thread.reject.json`, `litmus-packages/fibers/pool-job-shares-without-a-lock.reject.json`, `litmus-packages/fibers/pool.accept.json` |
| `fiber.memory` | `litmus-packages/fibers/deep-calls-that-wait.accept.json` |
| `fiber.local` | `litmus-packages/fibers/pool-job-shares-without-a-lock.reject.json`, `litmus-packages/fibers/set-while-open.reject.json`, `litmus-packages/fibers/shared-by-the-fibers-of-a-thread.accept.json`, `litmus-packages/fibers/wait-with-shared-data-open.reject.json` |
| `cancel.request` | `litmus-packages/fibers/cancel-a-thread.accept.json`, `litmus-packages/fibers/cancelled-while-sending.accept.json`, `litmus-packages/fibers/first-answer-wins.accept.json`, `litmus-packages/fibers/job-lost-when-cancelled.reject.json` |
| `cancel.report` | `litmus-packages/fibers/cancelled-while-sending.accept.json`, `litmus-packages/fibers/job-lost-when-cancelled.reject.json`, `litmus-packages/fibers/join-with-a-limit.accept.json`, `litmus-packages/fibers/semaphore.accept.json` |
| `cancel.thread` | `litmus-packages/fibers/cancel-a-thread.accept.json` |
| `cancel.scopes` | `litmus-packages/fibers/time-limit-and-cleanup.accept.json`, `litmus-packages/fibers/time-limit-without-a-clock.reject.json` |
| `cancel.abort` | `litmus-packages/fibers/end-the-process-if-stuck.accept.json`, `litmus-packages/fibers/end-the-process-unmarked.reject.json` |
| `select.source` | `litmus-packages/fibers/join-with-a-limit.accept.json`, `litmus-packages/fibers/own-source.accept.json`, `litmus-packages/fibers/select-after-the-senders-are-gone.accept.json`, `litmus-packages/fibers/select-on-a-number.reject.json`, `litmus-packages/fibers/select.accept.json` |
| `select.first` | `litmus-packages/fibers/first-answer-wins.accept.json`, `litmus-packages/fibers/own-source.accept.json`, `litmus-packages/fibers/select-after-the-senders-are-gone.accept.json`, `litmus-packages/fibers/select-three.accept.json`, `litmus-packages/fibers/select-without-suspend.reject.json`, `litmus-packages/fibers/select.accept.json` |
| `select.turns` | `litmus-packages/fibers/select-shares-between-busy-sources.accept.json`, `litmus-packages/fibers/select-urgent-first.accept.json`, `litmus-packages/fibers/select-with-turns-it-cannot-change.reject.json` |
| `drop.waits` | `litmus-packages/fibers/drop-that-waits-in-a-lock-block.reject.json`, `litmus-packages/fibers/drop-that-waits.accept.json`, `litmus-packages/fibers/value-opened-before-its-group.accept.json`, `litmus-packages/fibers/writer-not-finished.reject.json` |
| `ops.using.needs` | `litmus-packages/fibers/block-that-waits-holding-suspend.reject.json`, `litmus-packages/fibers/scope-exit-without-what-it-needs.reject.json`, `litmus-packages/fibers/scope-whose-exit-waits.accept.json` |

`suspend.where`, `fiber.memory` and `cancel.thread` have no refused example. They say what a wait does, how much memory a fiber takes, and when a call returns.
Tests of what runs come with the build.

## Evidence

Nothing here is built. On 2026-12-25 and 26 I ran programs on today's compiler with stand-ins for std's types, trusted and without real fibers:

| What | Result |
|---|---|
| a wait in a function that doesn't list `Suspend`, or while something holds it | refused, P0224 |
| `?` on a cancelled wait, in a closure and in a function | leaves with the error |
| a `send` that is cancelled | gives back a value that must be used up; losing it is P0311 |
| `?` while a `Fiber` handle is held | refused, P0311, which is why groups exist |
| `select` over a tuple of any length, by the order of a `Turns`, and a timer of the user's own as a `Source` | run |
| a writer that must be finished | forgetting it on one way out is P0311 |
| a `spawn` that fails | the job is handed back and runs |

And these in other languages, on a virtual machine with 4 cores:

| Measured | Result |
|---|---|
| waiting fiber in a prototype of split stacks | 1.8 KB, 1.5 ns for the check at a call, 21 ns for one more block |
| nested schedulers, in Rust | 85 ns to switch within one, 210 ns between two |
| fibers that move against ones that stay, 8 simulated threads, half busy | the slowest 1% of 20 µs jobs take 26 µs against 87 µs, and 26 µs against 836 µs if one in 1,000 jobs takes 1 ms |
| adding to a number without and with an uncontended mutex, in Rust | 2.3 ns and 15.5 ns |
| handing a call to a helper thread and back | about 20 µs |
| which source `select` takes, in a model: two that are always ready and one that is at every other call, 6,000 calls | 2,250, 2,250 and 1,500 by who went longest ago; 3,000, 3,000 and 0 if it goes on after the one that went last |

Not tried: blocks that state what they need or hold, which today's `Scope` can't say, and everything about real switching.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None in the type system. A function that starts to wait changes its signature, and so do its callers. |
| Contracts, logic and proofs | What a lent place holds is unchanged by a wait, as by any call. What a handle leads to may have changed. |
| Ownership and permissions | `Suspend` and `Schedule` are permissions that are only ever lent. The four traits of `using` blocks get `Needs`, `NeedsMut` and `Holds`. An implementation states them, as `()` where it needs nothing, so each of today's gets three more lines. |
| Erasure and runtime behavior | A program that starts no fiber pays one check of a thread's own pointer at each wait. In one that does, functions that may wait keep their long-lived data in the fiber's block. |
| Modules, compilation and caching | Whether a function may wait is in its signature. So how its data is laid out is decided without looking at other bodies. |
| C interoperability | An import that may wait says so. A Proverb function that C calls and that waits blocks its thread. |
| Diagnostics | An error for a wait where `Suspend` is held names the block that holds it, and what in the block waits. |
| Trust model and Lean model | See below. |

New trust:

- `std::task::wait_until_woken` and the switch between fibers: that a fiber goes on where it stopped, once for each time it is chosen, and with its data as it was.
- std's locks, channels, timers and `join` call that wait without `&Deadlock` in their signature. For the lock blocks the reason is `std.lock.order`. The others wait for an event, and
  nothing is promised of them.
- `LocalMutex`: that nobody else runs while a block holds the `Suspend` of its fiber. It rests on `perm.suspend` and on `rt.own.loop` of 0151.
- The compiler's layout of a fiber's memory. A model of the check is in PR 111, and becomes part of the backend's differential tests.

In Lean a fiber is a thread that takes steps only when it is chosen, so the theorem of 0134 covers it. `Suspend` needs no rule in
Core. It is a permission like any other. The rules for entering and leaving a block take the new permissions as arguments, and the entry holds the place of `Holds` until the
release. That change is made and proved in the model first.

## Alternatives

- **`async` and `await`.** Each function then exists in two kinds, closures and traits need to know which, and libraries choose a side.
- **Two sets of functions, without a mark on threads.** Shorter signatures for programs with threads only. Calling the wrong set in a fiber stops all the others, and nothing says so.
- **No mark, as in Go and Java.** Then a lock block can't refuse a wait. Java had to live with that: until JDK 24 a wait in a `synchronized` block kept the OS
  thread, and [services hung](https://infoq.com/articles/virtual-threads-after-jdk24) because of it.
- **Fibers only, no threads, as in Go.** Kernels, drivers and libraries for C would each need a scheduler. A C function that blocks holds a
  thread anyway: 1,000 goroutines that sleep in C used 1,005 threads.
- **A value `io` that is passed along, as in Zig.** It picks between threads and fibers explicitly. But every function that reads takes it, and code without it can still block.
- **Pool fibers that stay where they started.** See the numbers above. One can still have it: `thread::group()` with a `fiber::run` in each thread.
- **Dropping a cancelled fiber, as Rust does with futures.** Nothing to write, but what it held is gone.
- **`select` that goes by the order as written.** One source that is always ready would keep the rest from ever being taken. The owner chose it at first and changed it on 2026-12-26.
- **`select` that picks at random.** It is fair on average, but a program then can't be repeated without the seed, and no source has a limit to how long it waits.
- **Stopping a fiber that computes, by a signal.** Then other code of its thread could run at any point, also in the middle of a `LocalMutex` block, and `Suspend` would mean nothing.
- **Reserving the most that a fiber can ever need.** It could then never run out. 100,000 connections that each sometimes use a 64 KB buffer would take 6.4 GB in place of about 0.2 GB.
- **A run-time check for shared data, as `RefCell` has.** It has no rule against waiting. If a fiber waits while it has the value, the program aborts as soon as another one asks for it.

## Prior art

- **Zig 0.16's [`std.Io`](https://ziglang.org/download/0.16.0/release-notes.html):** one set of functions for threads and fibers, picked by a value. Cancelling is an error that the wait returns, once.
- **Java's virtual threads:** the same code for both, at scale, with no mark in signatures.
- **Rust before 1.0** had both behind one library, and [removed it](https://rust-lang.github.io/rfcs/0230-remove-runtime.html), since every program paid for the choice at each call of I/O and the two didn't fit together.
- **Trio, Swift and Kotlin:** groups that own their tasks. They can tell an error from a normal return, and cancel only on an error.
- **`select` in Go and Tokio** picks at random among those that are ready. Tokio has `biased` for the order as written.
- **Tokio** gives each task a [budget](https://docs.rs/tokio/latest/tokio/task/coop/index.html) of 128 operations (in version 1.55.0) before it has to let others run. Go can also stop a goroutine that computes, by a signal.

Languages with effect types, such as Koka, Flix and Unison, can show in a type that a function may wait. I know of no language for systems programming that does so and has one set of
functions for threads and fibers.

## Unresolved questions

The owner has answered the design choices in this text, one at a time, on 2026-12-25 and 26. The
[issue](../../issues/waiting-and-fibers.md) lists them, and also what came up only while the rules were written and reviewed.

The build settles the size of the first block, how blocks grow, and how a trait value's function that waits is called. It would come back
to the owner if one of these changed what a program has to write.

The build, after steps 1 to 5 of RFC 0134:

1. `Suspend`, waits on plain threads, and the entry on imports.
2. `Needs`, `NeedsMut` and `Holds` on the traits of `using` blocks, in Core and Lean first.
3. The switch and the memory of fibers, on x86-64 and aarch64, checked against the model of PR 111. A target without a switch has no `std::fiber` until it gets one, and naming it there is an error. Running each fiber on a thread of its own would break `spawn_on<t>` and `LocalMutex`. For each backend a test keeps a `ThreadLocal` and calls a C function that depends on its thread, before and after a wait.
4. `fiber::run`, `spawn`, groups and `LocalMutex`.
5. Cancelling, `select` and pools.
6. `drop` that waits, after RFC 0049.

Step 5 is tested with a source that is always ready beside others that are so now and then, with a fiber that finds a message at every `recv` beside one that sleeps, in one scheduler and in a scheduler that itself runs in a fiber, and with a request to stop that comes while a fiber lets the others run. Each wait must end after no more turns of the others than the rules allow. std is built for this with a limit of 1, 2 and 128 free waits, and with a timer of the outer scheduler. A `try_take` without a lock must not let others run at the limit, and one whose lock is taken by another thread must.

Each step is measured by its slowest 1% and by the memory that it keeps, not only by its average: many fibers that wait and are cancelled, a slow reader behind a fast writer, and more C calls that wait than there are helper threads.
