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
7. The machines of a simulation share the program's statics.
