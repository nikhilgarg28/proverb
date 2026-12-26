# What makes a runtime, and what I/O does std have?

- **Kind:** decision
- **Status:** open
- **Blocks:** files, sockets and timers in std, runtimes of one's own, and simulation
- **Rules:** `rt.parts`, `rt.policy`, `rt.driver`, `rt.own.loop`, `rt.io`, `std.io.read`, `std.io.modules`, `std.io.receive`, `std.io.many`, `sim.check`, `sim.repeat`, `trust.import.roots.direct`

## Question

Is [RFC 0151](../design/rfcs/0151-runtimes-io-and-simulation.md) accepted, with chapter 151 and the examples in `litmus-packages/runtimes/`? It needs RFC 0019,
which gives the roots for files, network and clock.

## Log

### 2026-12-26, answered by the owner one at a time

1. A read is one function. In a plain thread it is a system call, and in a fiber the scheduler's I/O does it.
2. A runtime is a `Policy` and a `Driver`, and std keeps the rest.
3. `receive` and `read_many` are in std for what io_uring does well. The ring itself needs `trusted`.
4. Time, network, files, processes and channels are in std, with one `Read` and one `Write`. TLS and HTTP aren't.
5. Anyone can write a timer or another thing to wait for, and wait for a raw descriptor.
6. The simulator is in std, and a C function that goes to the operating system by itself lists `&Host`.

### 2026-12-26, found while the rules were written and reviewed

The owner hasn't seen these before the pull request:

1. A `Driver` also has a `waker`, so that another thread can end its wait, and a `Policy` has an `end`, which takes it apart.
2. `sim::check`, `rt.run_for` and `rt.finish` need `&mut Suspend`. They run other fibers, which must not happen in a lock block.
3. A driver for the real system is made with `&Host`, since it can read the clock.
4. A simulation makes its own `Net`, `Fs`, `Clock`, `Random` and `Env`. Other roots, such as `Abort`, are lent by the test.
5. `read` promises that the number it gives fits the buffer, and a driver has to prove it.
6. An import that lists `&Net`, `&Clock` or another such root without `&Host` is an error.
7. The machines of a simulation share the program's statics. (Replaced by 16.)
8. `Driver`, `Read` and `Write` state `Needs` beside `NeedsMut`, for what is lent with `&`, such as the lifetime of bytes in memory.
9. A policy keeps its fibers in `std::fiber::Queue`, which takes no memory of its own, so running out of it can't lose one.
10. The job of `rt.start` and its result reach no `Runtime`, not even by a weak handle, and no `ThreadLocal` holds one. Otherwise a runtime
    could be owned by its own fiber and be lost.
11. In a simulation each thread of a program is a real one, and one runs at a time.
12. `sim::check` gives a failure that names the seed. Only a run that aborts ends the process.

### 2026-12-26, from a second reader's review of the pull request

The owner hasn't seen these before:

13. A driver's `wait` also collects results that are there, and the scheduler calls it while fibers run. A wake is
    remembered until a `wait` has returned for it.
14. What is open belongs to the system or to one driver. A driver's own things are used only with it, and an operation
    on one that it hands back gives `IoError::Unsupported`.
15. `rt.run_turn()` takes one turn, for loops whose clock stands still during a frame.
16. Each machine of a simulation has its own statics and gets fresh ones at a restart. Those of C code are shared.
17. A failure names the build beside the seed, and a number that sums up the run, so that a replay which differs is
    noticed. What memory, real output and addresses do is not covered.
18. A `write` that succeeds takes at least one byte of a buffer that has any. A generic parser takes `R: ?Send + Read`.
19. `write_many` takes offsets in rising order and without overlap.
20. `receive` never waits for a shared buffer to become free.

### 2026-12-26, printing

The owner answered two more questions:

7. Printing lists `&mut Suspend`, like all other I/O. The first proposal was no, because otherwise no function can print in a lock block, or without the
   entry in its signature. But a pipe can stop the thread for good. If its reader then waits for a lock that the printing thread holds, both wait forever,
   which a lock block promises not to happen.
8. For quick debugging there is `debug!`, which works everywhere and never waits longer than a second. A helper thread and a queue of a fixed size are fine
   for that, and lines that don't fit may be dropped and counted.

Settled while writing it down, and not asked: a call waits for its own line, for at most that second, and doesn't only leave it in the queue. Otherwise the last
lines before a crash are lost (199 of 200 runs in a trial). The limit also holds for the messages of assertions and of `abort`.

### 2026-12-26, from the second reader's second look

A call of `debug!` doesn't wait at all any more. It leaves its line to the system or the queue, as the owner had suggested. A fiber that waits for its line would keep all fibers of its thread waiting. The lines before a
crash aren't lost either, because the end of a program waits for the queue, for at most a second. In a trial on Linux, macOS and Windows no line was lost.

The owner hasn't seen these before:

21. On macOS and Windows a line of `debug!` may come after one that was printed later in another way.
22. Closing a file or a connection doesn't report a request to stop, gives no error and is never tried a second time, since its number may be in use again before it returns.
23. If a driver doesn't close something of its own, that stays open until its runtime ends.
24. Something that a driver opened can be dropped outside its runtime. The `drop` doesn't wait, and the runtime closes the thing in its next turn, or before it ends.
25. Files and connections have `close(self) -> Result<(), IoError>` beside their `drop`, for errors that a system reports only at the closing.

### 2026-12-26, from the second reader's fourth look

The owner hasn't seen these before:

26. A `Driver` has an `end` too. It is called when its runtime ends, and clears away what the driver opened itself and what is still open. Before, a driver that serves a second runtime
    wasn't told that the first had ended, and could collect things that nobody can close.
27. After an interruption std closes a second time only on a system that promises that the number still belongs to the same file. This replaces "never tried a second time" in 22. The handle is gone in any case.

### 2026-12-26, accepted

The owner accepted RFC 0151 (08:30 UTC, [decision](../design/decisions/rfc-0151-accepted.md)). The issue stays open until it is built. What
`println` gives when writing fails is still to be decided.
