# 151. Runtimes, std's I/O and simulation

[RFC 0151](../design/rfcs/0151-runtimes-io-and-simulation.md) proposes these rules, and none is
implemented. They build on [chapter 150](150-proposed-waiting-and-fibers.md) and on the host's
root permissions of RFC 0019 (`Net`, `Fs`, `Clock`, `Host`). The table at the end names the rules
that change.

## A runtime

r[rt.parts]
What runs fibers is made of three parts. std has the *scheduler*: the memory of fibers, switching
between them, handles, groups, pools, cancelling, timers, `select` and helper threads. A `Policy`
says which fiber runs next. A `Driver` is all that reaches outside the program. `fiber::run` uses
std's own two. `fiber::run_with(policy, driver, job)` is `fiber::run` with the two that it is
given, and with the permissions that the driver needs.

No function of std tells which policy or driver is in use, or takes one but those of this section.
So a library that uses fibers works under each.

The scheduler calls the functions of a policy and a driver one at a time and on its own thread. If
one of them wakes a fiber, `ready` is called after it has returned. `F`, `Op` and `Runtime` are
not `Send`, so they stay with their scheduler.

r[rt.policy]
```proverb
trait Policy<F: ?Send + ?Discard + Runnable>: ?Send {
    fn ready(&mut self, f: F);                 // `f` was started or woken
    fn next(&mut self) -> Option<F>;           // the one to run now
    fn end(self, back: &mut Returned<F>);      // every fiber has ended
}

trait Runnable: ?Send {
    fn id(&self) -> u64;
    fn priority(&self) -> u8;                  // what `fiber::spawn_at(priority, job)` gave it, otherwise 0
}
```

An `F` stands for one fiber that can run. It is linear, and only std can make one. The type that
std's scheduler uses is `fiber::ReadyFiber`, so a program that keeps a runtime can write its type,
as in `Runtime<UrgentFirst<ReadyFiber>, System>`. So a policy that drops an `F` or puts it in two
queues is an error. One that never gives an `F` out leaves that fiber waiting: if `next` gives
`None`, the scheduler waits for the next event. An `F` that belongs to another scheduler goes to
that one. `std::fiber::Queue<F>` is a queue for policies, with `push_back`, `push_front` and
`pop_front`. It links the fibers through their own memory, so none of these allocates or fails.
`end(self, back)` ends a queue and gives `back` what is left in it.

`end` takes the policy apart when every fiber of its scheduler has ended. An `F` that it finds in
a queue even so belongs to another scheduler of the thread, which cannot have ended before that
fiber has. `back.take(f)` gives it to that one. A fiber of a pool is run by std's own policy.

r[rt.driver]
```proverb
trait Driver: ?Send {
    type Waker: Wake;
    type Needs: ?Send + ?Discard + Fungible;
    type NeedsMut: ?Send + ?Discard + Fungible;
    fn now(&self) -> Instant;
    fn start(&mut self, op: Op) -> Result<(), Op> needs(&Needs, &mut NeedsMut);
    fn cancel(&mut self, id: OpId) needs(&Needs, &mut NeedsMut);
    fn wait(&mut self, until: Option<Instant>) needs(&Needs, &mut NeedsMut, &mut Suspend);
    fn waker(&self) -> Waker;
}

trait Wake { fn wake(&self); }                 // from any thread
```

An `Op` is one operation that a fiber waits for, such as a read or an accept, with the right to
the memory that it uses. It is linear, and `op.finish(result)` ends it and makes the fiber
runnable. `start` takes one that the driver will finish, or hands it back. What is handed back is
done as at the place where the scheduler itself runs: by the outer scheduler if that is a fiber,
by the simulation if that is a thread of one, and otherwise as an ordinary call on a helper
thread. So a driver may know only some of the kinds of `Op`, and std may add a kind without a
change to any driver.

What `finish` takes depends on the kind. For a number of bytes it needs a proof that the number is
at most the length of the buffer. For something that was opened it takes a raw descriptor, which
needs `&Host`, or a number of the driver's own, and std makes the `File` or the `TcpStream` of it.

`cancel(id)` asks the driver to finish that operation early, which it may do with the result of
the operation if that has come. Until `finish`, the memory of an operation is the driver's, and
the fiber does not run. `Needs` and `NeedsMut` are what the driver has to be lent for its work,
such as the `Current` of the thread whose event loop it uses, or `()`. `wait` returns when at
least one operation was finished, when `until` has come or when a `Waker` was used since `wait`
last returned, whichever is first, or at any time before. The clock of the scheduler is `now`,
which never goes back.

A driver is an open thing, like a file: who has one can use it with no root. So making one that
reaches the operating system needs `&Host`, as `System::new()` and `Uring::new()` do. `fiber::run`
needs none, since no program gets hold of the driver that it uses.

A driver that hands memory to a kernel or a device needs `trusted` for the claim that it was given
back.

r[rt.nested]
In a fiber, `fiber::run` uses a driver that passes each `Op` on to the outer scheduler, and that
waits as any fiber does. So the inner fibers share the thread and the I/O of the outer ones.

r[rt.own.loop]
`fiber::Runtime::new(policy, driver)` gives a runtime to a program that has a loop of its own. It
is linear, lacks `Send` and needs `&Spawn`. `rt.start(job)` starts a fiber, as `fiber::spawn`
does, and `rt.start_on<t>(job)` one as `fiber::spawn_on<t>` does. `rt.run_for(d)` runs what can
run until `d` has passed or nothing can, and does not wait for more. `rt.finish()` runs the rest
to its end, ends the policy, and gives back the driver.

`start`, `run_for` and `finish` borrow what the driver needs. `run_for` and `finish` need `&mut
Suspend`, although `run_for` does not wait. Other fibers run meanwhile, and a block that holds
`Suspend` relies on it that none does. Outside of these two nothing runs the fibers, so a `join`
there of one that has not ended never returns.

The types of a job of `rt.start` and of its result reach no `Runtime` (`types.class.send`), not
even by a bare handle, and what a `ThreadLocal` holds reaches none either. A type parameter or a
hidden type without `Send` counts as one that does. Otherwise a fiber could come to own the
runtime that runs it, and all that its fibers hold would be lost.

r[rt.io]
A function of std that reads, writes, accepts or connects is one function for threads and fibers
(`suspend.where`). On a thread outside a fiber it is a call to the operating system. In a fiber it
is an `Op` for the driver. What it means, its errors included, is the same. A file or a connection
may be opened in a thread and used in a fiber, or the other way round. One that another driver
opened, which has a network or files of its own, gives `IoError::OtherDriver`.

A program in which no fiber is started contains no scheduler and no driver.

## std's I/O

r[std.io.read]
```proverb
trait Read: ?Send {
    type Needs: ?Send + ?Discard + Fungible;
    type NeedsMut: ?Send + ?Discard + Fungible;
    fn read(&mut self, buf: &mut [u8]) -> (r: Result<usize, IoError>)
        needs(&Needs, &mut NeedsMut) gives(@(forall |n: usize| r === Ok(n) ==> n <= buf.len()));
}
trait Write: ?Send {
    type Needs: ?Send + ?Discard + Fungible;
    type NeedsMut: ?Send + ?Discard + Fungible;
    fn write(&mut self, buf: &[u8]) -> (r: Result<usize, IoError>)
        needs(&Needs, &mut NeedsMut) gives(@(forall |n: usize| r === Ok(n) ==> n <= buf.len()));
}
```

These are the only traits of std for reading and writing bytes. `NeedsMut` is `Suspend` for what
may wait, such as a file or a connection, `()` for bytes in memory, and that of the inner one for
a wrapper. `Needs` is `Alive<k>` for something that is lent for `k`, and mostly `()`. A function
that is generic in an `R: Read` lists `&R::Needs` and `&mut R::NeedsMut`, and so may wait only if
`R` may.

For every type with these traits std has `read_exact(&mut buf)`, which fills the buffer or gives
an error, and `write_all(&buf)`.

r[std.io.modules]
std has one type for each thing that two libraries have to agree on:

| Module | What it has | Root to make one |
|---|---|---|
| `std::io` | standard input, output and error; `Read` and `Write` | `&Stdio` |
| `std::time` | `Instant`, `Duration`, `sleep`, `Interval` | `&Clock` |
| `std::net` | TCP, UDP and Unix sockets, name lookup | `&Net` |
| `std::fs` | files, directories, metadata | `&Fs` |
| `std::process` | starting programs, their pipes and results; signals to this one | `&Process` |
| `std::sync` | channels with one or many receivers, one-shot and latest-value channels, `Mutex`, `RwLock`, `Semaphore`, `Barrier` | none |

What waits lists `&mut Suspend`, and using what is open needs no root. What `std.lock.block` and
`std.lock.order` say of a `Mutex` and its block holds for an `RwLock` and both of its blocks,
`read()` and `write()`. `Semaphore::acquire` needs `&Deadlock` (`suspend.primitive`). Protocols
above these, such as TLS and HTTP, are not in std.

r[std.io.ready]
`readable()` and `writable()` on a raw descriptor wait until the system says that a read or a
write would not wait. They need `&Host`, as every use of a raw descriptor does. With them a
library that does its own system calls works under every runtime whose driver, or helper thread,
can wait for a descriptor.

r[std.io.receive]
`conn.receive()` waits until bytes have come and gives a scope for a `using` block, in which they
can be read as a `[u8]`. While it waits the connection holds no buffer. Where the driver has
buffers that connections share, the bytes are in one of them, which goes back at the end of the
block. Where it has none, none is free, or no fiber runs, `receive` waits until the connection is
readable and takes memory for the time of the block then. If there is none, it gives an error.

r[std.io.many]
`file.read_many(&mut bufs, &offsets)` and `write_many` do several reads or writes of one file and
wait for all. They need as many offsets as places. In a fiber the driver has them at once. On a
thread they are done one after the other, or as the system's call for several does it. Each place
is filled or written whole. The result is `Ok(())`, or the index and the error of the first one in
order that failed, where the end of the file is an error too.

r[std.io.linux]
On Linux std's driver uses io_uring, and epoll where the system refuses io_uring. A program can
tell only by its speed. Settings of the ring are methods of the driver, for `fiber::run_with`.
`std::os::linux::uring` has the ring itself, whose use needs `trusted`.

## Simulation

r[sim.check]
`std::sim::check(runs, |world| ..)` runs its closure `runs` times, as the first fiber of a
scheduler whose policy and driver take every choice from a number, the *seed*, that differs from
run to run. A run fails if its closure gives a failure, if it can never go on (`sim.world`) or if
it aborts, as by an `assert!`. `check` does no run after one that failed, and gives a failure that
names the seed. An abort ends the process, as everywhere (`ops.abort`), after the seed was
reported. `sim::replay(seed, ..)` does that run again. The program under test is not changed for
it. A run is over when the closure has returned. What still runs on a machine then stops as by a
`restart` that starts nothing.

The closure is `Closed` and `Copy`, as is the job of each machine, since both run more than once.
`check` needs `&mut Suspend`, as everything does that runs fibers. What it lends to the closure
and to each job is of two kinds:

- `Net`, `Fs`, `Clock`, `Random` and `Env` of the simulated world, which the caller need not have;
- `Abort`, `Heap`, `Globals`, `Spawn`, `Deadlock` and `Stdio`, if the caller lends them, as to the
  first job of `fiber.run`.

It lends no `Host` and no `Process`.

r[sim.world]
The driver of a simulation has a clock, a network and disks of its own. When nothing can run, the
clock moves to the next time that something waits for. If there is no such time, the run fails.
`world` has

- `machine(name, job)`, which starts `job` as a machine: a scheduler of its own, with a name on
  the network and a disk;
- `lose_messages(percent)`, `delay(from, to)`, `cut(a, b)` and `heal(a, b)`, for the network;
- `after(d, f)`, which calls `f` when `d` has passed;
- for a machine, `env(name, value)`, which sets what it sees through `Env`, and `restart()`. After
  that its fibers never run again, nothing of theirs is dropped, and its job starts anew. Its disk
  keeps what was synced, and of what was only written an arbitrary part.

Each thread that a job starts, and each helper thread, is a thread of the process with a `Current`
and `ThreadLocal`s of its own. But only one thread of a simulation runs at a time. Each wait of
one, outside a fiber too, is a wait for something in the simulated world, and the policy says
which runs next.

Machines share no value, since their jobs are `Closed` and hold no handle that is `Copy` to shared
data. But they are in one process and see the same statics.

r[sim.repeat]
Two runs with one seed do the same, if the closure captured the same, the program was built from
the same source with the same compiler, and its trusted declarations are true. `Random` and what
seeds a hash table come from the seed. If the closure or a job lists `Globals`, each run is in a
new process, so that statics start with their first values. Standard output is the real one, and
standard input is empty. What a program computes from the address of an object may differ from run
to run, and is not covered.

Threads of a simulation take turns only where one of them waits, so it finds no error that needs
two threads to act at once between two waits. Code that runs until another thread changes an
atomic never ends there.

r[trust.import.roots.direct]
An import, or another trusted declaration outside std, that by itself has the operating system do
anything that `perm.root.host` names lists `&Host`, beside the root that it asks for there. That
includes using what is open, starting a thread, and waiting for what another process or a device
does. Not included are the functions of std, which reach these through the driver, memory from
`Heap`, and ending the process. Such a declaration that lists a root of that table other than
`Heap`, or `&Spawn`, and not `&Host`, is an error, unless a Proverb function that is passed to it
lists that root. So code that lists no `&Host` has no effect on the world that a driver does not
see.

An import that lists `&mut Suspend` and no `&Host` waits only for something in its own process. In
a simulation time stands still until it returns, and no other thread has a turn meanwhile. So it
never returns if it waits for another thread of the program.

## Existing rules this chapter would revise

| Rule | Revision |
|---|---|
| `perm.root.host` (RFC 0019) | `Threads` is `Spawn` (`perm.root.spawn`); `Host` is also listed as `trust.import.roots.direct` says |
| `fn.entry.roots` | `std::sim` also makes a `Net`, `Fs`, `Clock`, `Random` and `Env`, for the jobs of a simulation |
| `trust.import.roots.host` (RFC 0019) | "It borrows `Host` only for an operation that no other root authorizes" gains the exception of `trust.import.roots.direct` |
