# 151. Runtimes, std's I/O and simulation

[RFC 0151](../design/rfcs/0151-runtimes-io-and-simulation.md) proposes these rules, and
none is implemented. They build on [chapter 150](150-proposed-waiting-and-fibers.md) and on the
host's root permissions of RFC 0019 (`Net`, `Fs`, `Clock`, `Host`). The table at the end names the
rules that change.

## A runtime

r[rt.parts]
What runs fibers is made of three parts. std has the *scheduler*: the memory of fibers, switching
between them, handles, groups, pools, cancelling, timers, `select` and helper threads. A `Policy` says which
fiber runs next. A `Driver` is all that reaches outside the program. `fiber::run` uses std's own two.
`fiber::run_with(policy, driver, job)` is `fiber::run` with the two that it is given.

No function of std tells which policy or driver is in use, or takes one but those of this section. So a library
that uses fibers works under each.

r[rt.policy]
```proverb
trait Policy<F: ?Discard + Runnable> {
    fn ready(&mut self, f: F);                 // `f` was started or woken
    fn next(&mut self) -> Option<F>;           // the one to run now
}

trait Runnable {
    fn id(&self) -> u64;
    fn priority(&self) -> u8;                  // what `fiber::spawn_at(priority, job)` gave it, otherwise 0
}
```

An `F` stands for one fiber that can run. It is linear, so a policy that loses one or runs it twice is an error. A policy is
generic in `F` and cannot make one. If `next` gives `None` while the policy holds some, the scheduler waits as if there were
none. A fiber of a pool is run by std's own policy.

r[rt.driver]
```proverb
trait Driver {
    type Waker: Wake;
    fn now(&self) -> Instant;
    fn start(&mut self, op: Op) -> Result<(), Op>;
    fn cancel(&mut self, id: OpId);
    fn wait(&mut self, until: Option<Instant>) needs(&mut Suspend);
    fn waker(&self) -> Waker;
}

trait Wake { fn wake(&self); }                 // from any thread
```

An `Op` is one operation that a fiber waits for, such as a read or an accept, with the right to the memory
that it uses. It is linear, and `op.finish(result)` ends it and makes the fiber runnable. `start` takes one that the
driver will finish, or hands it back. What is handed back runs on a helper thread as an ordinary call. So a driver may know only
some of the kinds of `Op`, and std may add a kind without a change to any driver.

`cancel(id)` asks the driver to finish that operation early, which it may do with the result of the operation if that has come.
Until `finish`, the memory of an operation is the driver's, and the fiber does not run. `wait` returns when at least one operation
was finished, when `until` has come or when a `Waker` was used, whichever is first, or at any time before. The clock of the
scheduler is `now`, which never goes back.

A driver that hands memory to a kernel or a device needs `trusted` for the claim that it was given back.

r[rt.nested]
In a fiber, `fiber::run` uses a driver that passes each `Op` on to the outer scheduler, and that waits as any fiber does. So the inner
fibers share the thread and the I/O of the outer ones.

r[rt.own.loop]
`fiber::Runtime::new(policy, driver)` gives a runtime to a program that has a loop of its own. It is linear.
`rt.start(job)` starts a fiber. `rt.run_for(d)` runs what can run until `d` has passed or nothing can, and does not wait for more.
`rt.finish()` runs the rest to its end and gives back the policy and the driver.

r[rt.io]
A function of std that reads, writes, accepts or connects is one function for threads and fibers (`suspend.where`). On a thread outside a
fiber it is a call to the operating system. In a fiber it is an `Op` for the driver. What it means, its errors included, is the same.
An open file or a connection belongs to neither, and may be opened in one and used in the other.

A program in which no fiber is started contains no scheduler and no driver.

## std's I/O

r[std.io.read]
```proverb
trait Read {
    type NeedsMut: ?Send + ?Discard + Fungible;
    fn read(&mut self, buf: &mut [u8]) -> Result<usize, IoError> needs(&mut NeedsMut);
}
trait Write {
    type NeedsMut: ?Send + ?Discard + Fungible;
    fn write(&mut self, buf: &[u8]) -> Result<usize, IoError> needs(&mut NeedsMut);
}
```

These are the only traits of std for reading and writing bytes. `NeedsMut` is `Suspend` for what may wait, such as a file or
a connection, `()` for bytes in memory, and that of the inner one for a wrapper. A function that is generic in an `R: Read` lists
`&mut R::NeedsMut`, and so may wait only if `R` may.

r[std.io.modules]
std has one type for each thing that two libraries have to agree on:

| Module | What it has | Root to make one |
|---|---|---|
| `std::time` | `Instant`, `Duration`, `sleep`, `timeout`, `Interval` | `&Clock` |
| `std::net` | TCP, UDP and Unix sockets, name lookup | `&Net` |
| `std::fs` | files, directories, metadata | `&Fs` |
| `std::process` | starting programs, their pipes and results; signals to this one | `&Process` |
| `std::sync` | channels with one or many receivers, one-shot and latest-value channels, `Mutex`, `RwLock`, `Semaphore`, `Barrier` | none |

What waits lists `&mut Suspend`, and using what is open needs no root. Protocols above these, such as TLS and
HTTP, are not in std.

r[std.io.ready]
`readable()` and `writable()` on a raw descriptor wait until the system says that a read or a write would not wait. They
need `&Host`, as every use of a raw descriptor does. With them a library that does its own system calls works under every runtime
whose driver, or helper thread, can wait for a descriptor.

r[std.io.receive]
`conn.receive()` waits until bytes have come and gives a scope for a `using` block, in which they can be read as a `[u8]`. While it waits the
connection holds no buffer. Where the driver has buffers that connections share, the block's bytes are in one of them, which goes back
at the end of the block. Elsewhere `receive` waits until the connection is readable and then takes one of the scheduler's.

r[std.io.many]
`file.read_many(&mut bufs, &offsets)` and `write_many` do several reads or writes of one file and wait for all. In a
fiber the driver has them at once. On a thread they are done one after the other, or as the system's call for several does it.
If some fail, the result says which.

r[std.io.linux]
On Linux std's driver uses io_uring, and epoll where the system refuses io_uring. A program can tell only by its speed. Settings
of the ring are methods of the driver, for `fiber::run_with`. `std::os::linux::uring` has the ring itself, whose use needs `trusted`.

## Simulation

r[sim.check]
`std::sim::check(runs, |world| ..)` runs its closure `runs` times, as the first fiber of a scheduler whose policy and driver take every
choice from a number, the *seed*, that differs from run to run. If a run fails, it reports the seed. `sim::replay(seed, ..)` does that run again.
The program under test is not changed for it.

r[sim.world]
The driver of a simulation has a clock, a network and disks of its own. When nothing can run, the clock moves to the next time
that something waits for. `world` has

- `machine(name, job)`, which starts `job` as a machine: a scheduler of its own that shares no memory with the others, and has a name on the
  network and a disk. A thread that the job starts is a fiber there, with a `Current` and `ThreadLocal`s of its own;
- `lose_messages(percent)`, `delay(from, to)`, `cut(a, b)` and `heal(a, b)`, for the network;
- `after(d, f)`, which calls `f` when `d` has passed;
- for a machine, `restart()`. Its fibers never run again, nothing of theirs is dropped, and its job starts anew. Its disk keeps what
  was synced, and of what was only written an arbitrary part.

r[sim.repeat]
Two runs with one seed do the same, if the program was built from the same source with the same compiler and its trusted declarations are true. For
this the job of a simulation gets `Net`, `Fs`, `Clock`, `Random`, `Stdio`, `Heap`, `Abort`, `Spawn` and `Deadlock` where it lists them, and never
`Host` or `Process`. If it lists `Globals`, each run is in a new process. `Random` and what seeds a hash table come from the seed. What a
program computes from the address of an object may differ from run to run, and is not covered.

Threads of a simulation take turns only where one of them waits, so it finds no error that needs two threads to act at once between two waits.

r[trust.import.roots.direct]
An import that by itself has the operating system read a clock, give entropy or use a file, a socket or standard input or output lists `&Host`
beside the root of its row in `perm.root.host`. The functions of std do not, since they reach these through the driver. So code that lists
no `&Host` has no effect on the world that a driver does not see.

## Existing rules this chapter would revise

| Rule | Revision |
|---|---|
| `perm.root.host` (RFC 0019) | `Threads` is `Spawn` (`perm.root.spawn`); `Host` is also listed as `trust.import.roots.direct` says |
| `trust.import.roots.host` (RFC 0019) | "It borrows `Host` only for an operation that no other root authorizes" gains the exception of `trust.import.roots.direct` |
