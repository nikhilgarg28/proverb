# RFC 0151: Runtimes, std's I/O and simulation

- **Status:** accepted
- **Issue:** issues/runtimes-io-and-simulation.md
- **Supersedes:** none

## Summary

Two small traits make a runtime for fibers. std has I/O, time and channels that work the same under every runtime and without one. And std has a
simulator, a runtime with made-up time, network and disks, that runs a program thousands of times and repeats any run exactly.

```proverb-loose
fiber::run(|| ..)                                              // std's own runtime
fiber::run_with(UrgentFirst::new(), Uring::new()?, || ..)      // your order, your I/O
sim::check(1000, |world| ..)                                   // the same program, simulated
```

All of it is std, with one change to the language. An imported C function that goes to the operating system by itself has
to list `&Host`, so that the simulator can refuse it.

It builds on [0150](0150-waiting-and-fibers.md), and on RFC 0019 for the roots `Net`, `Fs`, `Clock` and `Host`, which is still a proposal (PR 115). Nothing here is built.

## Motivation

Rust's std can't start a task, sleep in one, or read a socket without blocking a thread. So a library has to pick somebody's
version, and libraries fit together only if they pick the same. That one is Tokio: of 111 popular crates, 48 use it, mostly for `sleep`, `spawn`,
timeouts, channels, `select` and sockets. If std has what two libraries have to agree on, no package needs to take that place.

Bugs in distributed programs depend on the order of events, and tests can't repeat that order. FoundationDB and TigerBeetle found theirs by simulating the whole system, and had to write
all their code for it. Here every wait and all I/O already go through one place.

## Design

### Your own runtime

```proverb-loose
trait Policy<F> {                              // who runs next
    fn ready(&mut self, f: F);
    fn next(&mut self) -> Option<F>;
    fn end(self, back: &mut Returned<F>);      // every fiber has ended
}
trait Driver {                                 // everything outside the program
    fn now(&self) -> Instant;
    fn start(&mut self, op: Op) -> Result<(), Op>;
    fn cancel(&mut self, id: OpId);
    fn wait(&mut self, until: Option<Instant>) needs(&mut Suspend);
    fn waker(&self) -> Waker;
    fn end(&mut self) needs(&mut Suspend);     // every fiber has ended
}                                              // and `Needs`, `NeedsMut`: what the driver itself has to be lent
```

std keeps the rest: memory, switching, handles, groups, cancelling, timers. So those behave the same everywhere.

- One can replace just one part. A game brings a `Policy` and keeps std's `Driver`.
- An `F` is a fiber that can run and an `Op` an operation that a fiber waits for. Both must be used up. So a policy that drops a fiber or queues it twice doesn't compile, and neither
  does a driver that drops an operation. One can still keep them in a queue forever. `std::fiber::Queue` is such a queue, which needs no memory of its own.
- A driver may hand an `Op` back, and std does it on a helper thread. So a driver can be tiny, and std can add operations later. What the driver itself opened, such as a connection of a made-up network, can be used only with it. It can be dropped anywhere: outside, the `drop` doesn't wait, and leaves the closing to the runtime's next turn. Otherwise the code that runs the turns could wait for itself.
- `rt.finish()` gives the driver back, for another runtime. Before that it calls the driver's `end`, which clears away what is still open. By then no fiber is left that could use it.
- `wait` also collects results that are there already. The scheduler calls it at the latest after 64 turns while fibers run, so a busy program still gets its I/O. A `wake()` from another thread is never lost, also if it comes just before the driver sleeps.
- A program with its own loop calls `rt.run_for(Duration::millis(2))` in each frame, or `rt.run_turn()` if its clock stands still during a frame. Both need `&mut Suspend`, so they can't happen inside a lock block. A fiber that computes for longer isn't interrupted.
- A driver for the real system is made with `&Host`. Otherwise `System::new().now()` would read the clock without `&Clock`.

A fiber can run a scheduler of its own. So a library may use fibers inside, and its callers don't have to know.

### One read for threads and fibers

`f.read_at(&mut buf, 0)` is a plain system call in a thread, and an operation for the driver in a fiber. Which of the two is one check of a
pointer. A program without fibers contains no scheduler.

The kernel may write straight into `buf`, because a fiber that waits can't be thrown away. In Rust a future can, so libraries for
io_uring have to own the buffer. A driver must show that the number of bytes that it reports fits the buffer.

Closing is the one call that a cancelled fiber still finishes. When a read gives `Err(IoError::Cancelled)` and `?` leaves the function, the `drop` of the file closes it, and returns when that is done. A driver is never asked to cancel it. The handle is gone even if the system reports an error. Linux may give the number of the file to a new one before `close` returns, and a second try would close that one. So std tries again only on a system that promises that the number is still that of the old file.

A `drop` can't tell whether the closing went well. For that there is `file.close()?`, which closes the file in any case and gives the system's answer. Linux may report a failed write only then, for a disk quota or a file on a network. Whether the data is on the disk is what `file.sync()?` says.

There is one trait `Read` and one `Write`. What differs is what reading needs:

```proverb-loose
fn parse<R: ?Send + Read>(r: &mut R) -> Result<Msg, ParseError> needs(&R::Needs, &mut R::NeedsMut)

parse(&mut conn)            // needs(&mut Suspend)
parse(&mut bytes)           // needs only what the bytes are lent for, `&Alive<k>`
```

`?Send` is there so that `parse` also takes a reader that has to stay on its thread (0134).

A `write` that succeeds has taken at least one byte, which its author has to prove. So `write_all` always ends. An error of `write_all` doesn't say how much was written. Who needs to know calls `write`.

### Printing

A print can wait. Its output may go to a pipe, and the program that reads it may have stopped. If that program is waiting for a lock that the printing thread holds, both wait forever. So
printing lists `&mut Suspend`, as all other I/O does, and it is refused in the block of a lock:

```proverb-loose
using users.lock() as u {
    let n = u.len();
    debug!(f"{n} users");               // fine
    let _ = println(f"{n} users");      // error: it may wait
}
```

The functions are in `std::io` and take no `io` argument, unlike those in [the older design for printing](../printing.md). That document changes when they are built.

`debug!` works everywhere, needs nothing, and never waits. It gives its line to the system if that can't block. Otherwise the line goes into a queue of a fixed size, and what doesn't fit is dropped and counted. A helper thread empties the
queue, and only it gets stuck when nobody reads.

| System | How it writes |
|---|---|
| Linux | directly, without blocking: `RWF_NOWAIT` for pipes, `MSG_DONTWAIT` for sockets, a second opening of a terminal. The queue is used only when the reader is late |
| macOS, Windows | always through the queue |

A program that ends would take its queue with it, and the last line before a crash is the one that one wants most. So the end waits for the queue, for a second at most: when `main` returns, on `abort`, and in a crash. For a crash std installs a handler
with the first line. In a program whose `main` isn't Proverb's it installs none, and a crash may lose lines.

The price is order. On macOS and Windows a line of `debug!` may come after one that was printed later in another way. In exchange a fiber that writes one never keeps the others of its thread waiting.

The helper thread belongs to the diagnostic path, so starting it needs no `&Spawn`.

### io_uring

It is what the driver uses on Linux, with epoll where it is refused, as in Docker by default. It pays off with many operations at once: a read from disk took 29 to 38 µs with
`pread` and 7.5 µs with 32 in flight, while on sockets it was only 2 to 8% faster than epoll. So the two functions for it are about
memory and about many reads, and work without it too:

```proverb-loose
using conn.receive()? as data { parse(&data) }      // waits without holding a buffer
file.read_many(&mut pages, &offsets)                // all at once
```

`write_many` takes its offsets in rising order and without overlap, which costs one pass over them. Otherwise two writes of one call could race for the same bytes. If one fails, those listed before it are done, and those after it may be.

The ring itself is in `std::os::linux`, for those who want the rest. Only its user can promise that the kernel is done with a
buffer, so that is `trusted`.

### A library that does its own I/O

It waits for its descriptor with `fd.readable()?` and works under every runtime. A timer or a queue of one's own implements `Source` (0150). A library that needs
a fiber in the background takes a group from its caller.

### Simulation

```proverb-loose
#[test]
fn money_is_never_lost() -> TestResult needs(&mut Suspend) {
    sim::check(1000, |world| needs(&mut Suspend, &Net, &Clock) {
        let bank = world.machine("bank", || needs(&mut Suspend, &Net, &Fs) { serve() });
        world.lose_messages(2);
        world.after(Duration::secs(3), [bank] || bank.restart());
        transfer_and_check()
    })
}
```

Each run takes its order of fibers, delays, losses and crashes from one number. A failed run prints it, and `sim::replay` does the same again. When everything waits,
the clock jumps, so an hour of timeouts takes no time. `Net`, `Fs`, `Clock`, `Random` and `Env` are the world's own, and the test needs none of them. Everything else, such as `Abort`, the
test has to have and lend.

This is honest only if the program can't reach the real world behind the simulator's back. A C function that reads the clock could. So one that goes to the operating system by itself lists
`&Host`, and the simulator never lends that. Then the error is at compile time, not in a run that can't be repeated.

It finds no error between two threads that both run at the same moment, such as a wrong order on an atomic. The proofs of 0134 are for those. Threads of a simulated program are real ones that take turns, one at a time, and change only where one of them waits. So a thread that spins until another one changes an atomic never gets on there.

Each machine has its own copy of the program's statics, and gets fresh ones when it restarts, as a process would. Only one thread runs at a time, so std can put all statics into one block of memory and exchange its content when another machine has its turn. The statics of a C library stay shared, so a simulation that uses any runs each seed in a new process.

A seed belongs to one build of the program, and a failure names both. It also gives a number that sums up all events of the run. If a replay gets another number, it says so, in place of passing without the bug. Not covered are running out of memory, errors of the real standard output, and what depends on addresses.

## Rules

| Rule | Examples |
|---|---|
| `rt.parts` | `litmus-packages/runtimes/driver-that-only-has-a-clock.accept.json`, `litmus-packages/runtimes/ring-with-settings.accept.json`, `litmus-packages/runtimes/urgent-first.accept.json` |
| `rt.policy` | `litmus-packages/runtimes/policy-loses-a-fiber.reject.json`, `litmus-packages/runtimes/policy-runs-one-twice.reject.json`, `litmus-packages/runtimes/urgent-first.accept.json` |
| `rt.driver` | `litmus-packages/runtimes/driver-for-two-runtimes.accept.json`, `litmus-packages/runtimes/driver-forgets-an-operation.reject.json`, `litmus-packages/runtimes/driver-of-the-system-without-host.reject.json`, `litmus-packages/runtimes/driver-that-only-has-a-clock.accept.json`, `litmus-packages/runtimes/driver-without-an-end.reject.json` |
| `rt.nested` | `litmus-packages/runtimes/run-in-a-fiber.accept.json` |
| `rt.own.loop` | `litmus-packages/runtimes/a-loop-in-a-lock-block.reject.json`, `litmus-packages/runtimes/a-loop-of-its-own.accept.json`, `litmus-packages/runtimes/a-loop-that-counts-turns.accept.json`, `litmus-packages/runtimes/driver-for-two-runtimes.accept.json`, `litmus-packages/runtimes/runtime-in-its-own-fiber.reject.json`, `litmus-packages/runtimes/runtime-not-finished.reject.json` |
| `rt.io` | `litmus-packages/runtimes/file-dropped-between-two-turns.accept.json`, `litmus-packages/runtimes/one-read-for-both.accept.json`, `litmus-packages/runtimes/read-that-does-not-say-it-waits.reject.json` |
| `std.io.read` | `litmus-packages/runtimes/one-parser-on-a-connection-unmarked.reject.json`, `litmus-packages/runtimes/one-parser.accept.json`, `litmus-packages/runtimes/reader-that-stays-on-its-thread.accept.json`, `litmus-packages/runtimes/write-that-makes-no-progress.reject.json` |
| `std.io.modules` | `litmus-packages/runtimes/server.accept.json`, `litmus-packages/runtimes/sleep-without-a-clock.reject.json` |
| `std.io.close` | `litmus-packages/runtimes/file-closed-after-a-cancelled-read.accept.json`, `litmus-packages/runtimes/file-closed-for-its-answer.accept.json`, `litmus-packages/runtimes/file-dropped-in-a-lock-block.reject.json`, `litmus-packages/runtimes/file-used-after-its-closing-failed.reject.json` |
| `std.io.print` | `litmus-packages/runtimes/print-after-the-lock-block.accept.json`, `litmus-packages/runtimes/print-in-a-lock-block.reject.json`, `litmus-packages/runtimes/print-without-suspend.reject.json` |
| `text.debug.late` | `litmus-packages/runtimes/debug-in-a-lock-block.accept.json` |
| `std.io.ready` | `litmus-packages/runtimes/wait-for-a-descriptor-without-host.reject.json`, `litmus-packages/runtimes/wait-for-a-descriptor.accept.json` |
| `std.io.receive` | `litmus-packages/runtimes/receive-into-a-block.accept.json`, `litmus-packages/runtimes/received-bytes-leave.reject.json` |
| `std.io.many` | `litmus-packages/runtimes/many-reads-without-as-many-places.reject.json`, `litmus-packages/runtimes/many-reads.accept.json` |
| `std.io.linux` | `litmus-packages/runtimes/ring-with-settings.accept.json` |
| `sim.check` | `litmus-packages/runtimes/every-order-counts-once.accept.json`, `litmus-packages/runtimes/sim-without-a-simulated-world.reject.json`, `litmus-packages/runtimes/simulated-abort-without-the-real-one.reject.json`, `litmus-packages/runtimes/simulation-in-a-lock-block.reject.json` |
| `sim.world` | `litmus-packages/runtimes/every-order-counts-once.accept.json`, `litmus-packages/runtimes/machine-that-forgets-its-statics.accept.json`, `litmus-packages/runtimes/sim-without-a-simulated-world.reject.json` |
| `sim.repeat` | `litmus-packages/runtimes/every-order-counts-once.accept.json`, `litmus-packages/runtimes/machine-that-forgets-its-statics.accept.json`, `litmus-packages/runtimes/simulated-code-reads-the-real-clock.reject.json` |
| `trust.import.roots.direct` | `litmus-packages/runtimes/import-that-reads-the-clock.accept.json`, `litmus-packages/runtimes/import-that-waits-for-the-network.reject.json`, `litmus-packages/runtimes/simulated-code-reads-the-real-clock.reject.json` |

`rt.parts`, `rt.nested`, `std.io.linux` and `text.debug.late` say what std's parts do, and refuse nothing.

## Evidence

Nothing here is built. On 2026-12-26 I ran programs on today's compiler with stand-ins for std's types:

| What | Result |
|---|---|
| a policy that runs urgent fibers first | runs; dropping a fiber is P0311, queueing it twice P0310 |
| a driver that knows only files | runs; forgetting an operation is P0311 |
| one generic parser for bytes and a socket | runs; the socket without `Suspend` is refused, P0224 |
| a simulated clock, and a C clock with `&Host` | runs; the C clock in the simulation is refused, P0224 |

A model of the simulator in Rust, with a bank whose server crashes between two writes, found the planted bug in 363 of 1,000 runs. They
covered about 15 simulated hours and took 0.11 s.

For `debug!`, C programs ran on Linux, macOS 26 and Windows Server 2025. Each wrote 1 or 20 lines and then ended: by returning, by `abort`, by a crash or by a full stack. That was done 100 times each, 25 times on Windows:

| | Lines lost |
|---|---|
| queue, and nothing at the end | up to all of them |
| queue, and the end waits for it | none |

With a pipe that nobody read, a program wrote 20,000 lines. The first call took 10 to 120 µs, to start the helper, and all of them 0.13 to 0.2 µs on average. 11,807 lines were dropped, and the program ended after one second. The queue had 8,192 places.

The direct ways failed on macOS and Windows. On macOS (15 and 26), a write still blocked after the pipe was opened again with `O_NONBLOCK`, and on a socket also with `MSG_DONTWAIT`. Windows refused to open a pipe
again, and its mode `PIPE_NOWAIT` also changed the pipe for its other users.

A program has to be able to end while its helper is stuck and another process holds the reading end. It did, at once: on Linux, on macOS with both kinds of processor and on Windows, with a pipe and a terminal or console, and in
every way of ending that was tried.

The I/O numbers are from C programs on a Linux 6.18 virtual machine. A server for 64-byte messages had 16 and 1,000 connections on the same machine.
What crates take from Tokio was counted by names in their source.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | std gets the modules in `std.io.modules`. Its API is hard to change later, and there will be mistakes in it. |
| Contracts, logic and proofs | None new. |
| Ownership and permissions | `Needs` and `NeedsMut` on `Read`, `Write` and `Driver`. The simulator hands out `Net`, `Fs` and `Clock`, which are the same types as the real ones. |
| Erasure and runtime behavior | One check at each call of I/O. The driver is reached through a trait value, once for each operation. |
| Modules, compilation and caching | std is checked once, when the compiler is built. A program compiles what it uses. |
| C interoperability | An import that goes to the operating system by itself lists `&Host`. C libraries with their own event loop fit in through `readable()`, or as a `Driver`. |
| Diagnostics | The error for `&Host` in a simulation names the import that asks for it. |
| Trust model and Lean model | See below. |

New trust: std's drivers claim that the kernel is done with memory when it says so. That an import without `&Host` doesn't go to the operating system is part of what its declaration
asserts, as all of its effects are. One that lists `&Net` or the like without `&Host` is refused. `sim.repeat` rests on these claims, and on no proof. The Lean model doesn't change.

## Alternatives

- **One large interface for a runtime.** Zig's `Io` is a table of 110 functions. It gives more control, and each runtime builds cancelling, groups and timers again, a little differently.
- **An official package in place of std.** It could change faster. Two libraries with different versions of it wouldn't fit together, which is the problem to solve.
- **No runtime interface at first.** Then the simulator would be a special case in std, and nobody could write one for a device or a game.
- **Two traits for reading, one that waits.** Rust has that, and libraries write their parsers twice.
- **Printing that doesn't count as waiting.** Then a program can print anywhere, and the deadlock described above is possible in one without `&Deadlock`. It is rare and hard to find.
- **The simulator as a package.** It needs nothing private. But if it isn't there from the start, std's own parts won't be tested with it.

## Prior art

- **Java** has a prototype of custom schedulers for virtual threads. Timers and I/O stay outside it, and its mailing list (loom-dev, July 2025) names that as what blocks repeatable tests there.
- **FoundationDB and TigerBeetle** simulate the whole system from a seed. **turmoil** and **madsim** do it for Tokio programs, by replacing Tokio at build time.
- **[tokio-uring](https://github.com/tokio-rs/tokio-uring)** takes ownership of buffers. A [study of io_uring in databases](https://arxiv.org/abs/2512.04859) finds 1.06 to 1.10 times the speed as a
  replacement, and much more once a program is built around it.

## Unresolved questions

The owner has answered the design choices in this text, one at a time, on 2026-12-26. The
[issue](../../issues/runtimes-io-and-simulation.md) lists them, and also what came up only while the rules were written and reviewed.

Left for later: what `println` gives when writing fails, a `Policy` for pools, `sendfile` and other operations without a buffer, and one driver for a program and a C library with its own loop. The exact functions of
each std module are reviewed with their build PRs.

The build, after step 4 of RFC 0150 and after RFC 0019:

1. `Policy`, `Driver`, and std's own on Linux with epoll, on macOS with kqueue and on Windows with completion ports.
2. `Read`, `Write`, files, sockets, time and channels.
3. `sim::check`, and from then on std's tests of 2 run in it.
4. io_uring, `receive` and `read_many`.
5. Processes, signals and the rest of the table.

The tests of 2 have a driver and a helper thread that hold each closing back, and cancel the fiber before it and meanwhile. Each file must be closed once. In a third case the closing of A frees its number, B is opened and gets it, and only then A's closing reports an error. B must stay usable. In a fourth, an interrupted closing leaves the file open, on a made-up system that promises so, and std has to ask again. The program gets the handle back in neither. The third is tried with a driver's own numbers too, and with a file that a thread closes while the driver still has its number registered for events.

Something that a driver opened is also dropped between two turns by the code that runs them, in another thread, after `finish`, and with a driver that hands the closing back. The `drop` must return each time, the thing must be closed once in the first two cases and not at all by the `drop` in the others, and no other driver may be asked. In the others it is the driver's `end` that clears the thing away, once. Then the driver gets a second runtime and opens something with the same number, and only now the old handle is dropped. The new thing must stay usable. A made-up file whose `sync` goes well and whose closing fails gives the error from `close`, and none from `drop`. Both close it once.

Each driver is compared with the others at the same number of operations in flight, for reads, writes and connections. The slowest 1% and the memory that is kept count as much as the average, also when readers are slow, when shared buffers run out, and when all helper threads are busy.
