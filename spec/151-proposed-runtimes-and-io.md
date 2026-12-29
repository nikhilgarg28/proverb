# 151. Runtimes, std's I/O and simulation

These rules are from [RFC 0151](../design/rfcs/0151-runtimes-io-and-simulation.md), which the owner
accepted on 2026-12-26. None is implemented yet. They build on [chapter
150](150-proposed-waiting-and-fibers.md) and on the host's root permissions of RFC 0019 (`Net`, `Fs`,
`Clock`, `Host`), which is still a proposal. The table at the end names the rules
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
    fn ready(&mut self, f: F);                 // `f` was started or woken, or let the others run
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
`end(self, back)` ends a queue and gives `back` what is left in it. std's own policy keeps no
fiber that can run waiting forever, whatever the others do.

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
    fn end(&mut self) needs(&Needs, &mut NeedsMut, &mut Suspend);     // its scheduler has ended
}

trait Wake { fn wake(&self); }                 // from any thread
```

An `Op` is one operation that a fiber waits for, such as a read or an accept, with the right to
the memory that it uses. It is linear, and `op.finish(result)` ends it and makes the fiber
runnable. `start` takes one that the driver will finish, or hands one back. The scheduler goes by
the `Op` that it gets, which is mostly the one that it gave. What is handed back is done as at the
place where the scheduler itself runs: by the outer scheduler if that is a fiber, by the
simulation if that is a thread of one, and otherwise as an ordinary call on a helper thread. One
on something that belongs to this driver (`rt.io`) can be done nowhere else, and gives its fiber
`IoError::Unsupported`. So a driver may know only some of the kinds of `Op`, and std may add a
kind without a change to any driver.

What `finish` takes depends on the kind. For a number of bytes it needs a proof that the number is
at most the length of the buffer. For something that was opened it takes a raw descriptor, which
needs `&Host`, or a number of the driver's own, and std makes the `File` or the `TcpStream` of it.
`finish` takes the `Op` itself, so it cannot be called while the driver has lent its memory on.

`cancel(id)` asks the driver to finish that operation early, which it may do with the result of
the operation if that has come. It is never called for an operation that closes something
(`std.io.close`). No two operations of a program have the same `OpId`, so a `cancel` that comes
late finds nothing and does nothing. Until `finish`, the memory of an operation is the driver's,
and the fiber does not run. `Needs` and `NeedsMut` are what the driver has to be lent for its
work, such as the `Current` of the thread whose event loop it uses, or `()`.

`wait` first finishes the operations whose results have come. Then it returns if it finished one,
if `until` has come, or if a `Waker` was used, and otherwise when one of these happens. It may
return without a cause. So a `wait` until a time that has passed only collects what is there. The
scheduler calls it so at the latest after 64 turns (`rt.own.loop`), and always before it takes it
that no fiber can run.

A `wake()` is not lost: if no `wait` returns for it at the time, because none has begun or one is
just returning, the next one returns at once. What a thread did before its `wake()` happens before
what follows that return. One return may be for several wakes. A `Waker` that is used after its
driver is gone does nothing. The clock of the scheduler is `now`, which never goes back.

std calls `end` once for each scheduler that had the driver, when the last fiber of it has ended
and what was returned is closed (`rt.io`). No `Op` is with the driver then. The driver now clears
away all that it opened with a number of its own and that is not closed, since nobody can use it
any more. Nothing checks that it does. After that it may be given to another scheduler, and use
its numbers again.

A driver is an open thing, like a file: who has one can use it with no root. So making one that
reaches the operating system needs `&Host`, as `System::new()` and `Uring::new()` do. `fiber::run`
needs none, since no program gets hold of the driver that it uses.

A driver that hands memory to a kernel or a device needs `trusted` for the claim that it was given
back.

r[rt.nested]
In a fiber, `fiber::run` uses a driver that passes each `Op` on to the outer scheduler, and that
waits as any fiber does. So the inner fibers share the thread and the I/O of the outer ones, and
use what belongs to an outer driver (`rt.io`).

r[rt.own.loop]
`fiber::Runtime::new(policy, driver)` gives a runtime to a program that has a loop of its own. It
is linear, lacks `Send` and needs `&Spawn`. `rt.start(job)` starts a fiber, as `fiber::spawn`
does, and `rt.start_on<t>(job)` one as `fiber::spawn_on<t>` does. `rt.finish()` runs the rest to
its end, closes what was returned (`rt.io`), ends the policy, calls the `end` of the driver, and
gives the driver back.

A *turn* runs one fiber until it is set aside, lets the others run (`fiber.yield`, chapter 150) or
ends. `rt.run_turn() -> bool` collects the I/O that has come, takes one turn, and says whether a
fiber could run. `rt.run_for(d)` takes turns until none can run or `d` has passed on the driver's
clock, and collects I/O before the first and in between. Neither waits for more. A turn is not cut
short, so one of a fiber that computes for long takes as long as it takes. A program whose clock
stands still during a turn counts turns instead.

`start`, `run_turn`, `run_for` and `finish` borrow what the driver needs. The last three need
`&mut Suspend`, although only `finish` waits. Other fibers run meanwhile, and a block that holds
`Suspend` relies on it that none does. Outside of these three nothing runs the fibers, so a `join`
there of one that has not ended never returns.

The types of a job of `rt.start` and of its result reach no `Runtime` (`types.class.send`), not
even by a bare handle, and what a `ThreadLocal` holds reaches none either. A type parameter or a
hidden type without `Send` counts as one that does. Otherwise a fiber could come to own the
runtime that runs it, and all that its fibers hold would be lost.

r[rt.io]
A function of std that reads, writes, accepts or connects is one function for threads and fibers
(`suspend.where`). On a thread outside a fiber it is a call to the operating system. In a fiber it
is an `Op` for the driver. What it means, its errors included, is the same.

What is open belongs to the operating system, or to the one scheduler whose driver opened it with
a number of its own (`rt.driver`). Something of the system's may be opened in a thread and used in
a fiber, or the other way round, and under any driver. Something of a driver's is used by the
fibers of its scheduler, and by those of a scheduler that passes its operations on to it. The
threads of a simulation count as such fibers (`sim.world`). At every other place, and after its
scheduler has ended, using it gives `IoError::OtherDriver`. std keeps beside the number which
scheduler it is. No two of a program count as one, also if one gets the driver that another had.

Where such a thing can't be used it can still be dropped. The `drop` then *returns* it to its
scheduler and waits for nothing. So the code that has to run this scheduler may drop it between
two turns, and so may another thread. The return wakes the driver. The scheduler closes the thing
in its next turn, by an `Op` that no fiber waits for. What a return needs is set aside when the
thing is opened, so it never fails for want of memory.

When its last fiber has ended, a scheduler closes what was returned until nothing is left, and in
the same step in which it finds that, it stops taking returns. Then the `end` of its driver clears
away what is still open (`rt.driver`), be it that a handle is left somewhere or that the driver
had handed the closing back. From this step on a `drop` of such a thing does nothing, in whatever
thread. So each thing is released once, by its closing or by that `end`, and never by another
driver or under another scheduler, also if the next one gets the same driver.

Numbers are used again (`std.io.close`), and a driver is told only of what its own fibers close.
So it knows a result by its `OpId`. What it keeps under a number from one operation to the next,
such as a registration for events, counts for the next one only if it is sure that the thing was
not closed in between.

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
        needs(&Needs, &mut NeedsMut)
        gives(@(forall |n: usize| r === Ok(n) ==> n <= buf.len() && (n == 0 ==> buf.len() == 0)));
}
```

These are the only traits of std for reading and writing bytes. `NeedsMut` is `Suspend` for what
may wait, such as a file or a connection, `()` for bytes in memory, and that of the inner one for
a wrapper. `Needs` is `Alive<k>` for something that is lent for `k`, and mostly `()`. A function
that is generic in an `R: ?Send + Read` lists `&R::Needs` and `&mut R::NeedsMut`, and so may wait
only if `R` may. Without `?Send` it takes no reader that stays on one thread (`types.class.send`),
so std writes the mark on all of its own.

`Ok(n)` says that the first `n` bytes of the buffer were read or written, and an error that none
were. A `read` into a buffer that is not empty gives `Ok(0)` only at the end of what there is.
With an empty buffer both give `Ok(0)` and do not wait. `write` moves at least one byte of a
buffer that has any or gives an error, so a loop over it ends.

For every type with these traits std has `read_exact(&mut buf)`, which fills the buffer, and gives
`IoError::UnexpectedEnd` if the end comes first, and `write_all(&buf)`. After an error of one of
these a part may have been read or written, and the error does not say how much. A program that
has to know calls `read` or `write` itself.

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

r[std.io.close]
The `drop` of a file, a connection, a listener or anything else of std that is open closes it. It
lists `&mut Suspend`. It is not a wait that a request to stop can end (`cancel.report`): it
returns when the closing is done, also in a fiber or a thread that was cancelled before, or is
cancelled meanwhile. It gives no error.

When it begins, no operation of the program uses the thing any more. Its handle is gone, and a
wait for I/O ends only with its operation. The handle is used up once, whatever the system
answers, and the program never gets it back.

The system may give the number to something new before the closing returns. After an error or an
interruption the number may thus already be that of another file, as on Linux, and then std does
not ask again. It does so only on a system that promises that after such an answer the number
still belongs to this thing and to nothing else. So a closing never hits anything but its own
thing.

In a fiber it is an `Op`, which belongs to the driver or to a helper thread until it is finished.
It ends the thing that it was made for, and its result is known by its `OpId`, not by the number.
If no helper thread can be started, the scheduler's own thread closes the thing.

All this holds of a number of a driver's own too, which that driver may use again as soon as it
has begun to close the thing. If it hands the closing back, nobody else can do it. Then the `drop`
returns, the driver is not asked again, and the thing is open until the `end` of the driver
(`rt.driver`). Outside that scheduler a `drop` only returns the thing to it (`rt.io`).

Each of these types has `close(self) -> Result<(), IoError>` as well. It does what the `drop`
does, and gives what the system answered. It reports no request to stop, and whatever it gives,
the handle is gone. For something of a driver's it gives `IoError::Unsupported` if the driver
hands the closing back, and `IoError::OtherDriver` where it only returns the thing.

So a `drop` says nothing of whether what was written before has arrived. `file.sync()` waits until
it is on the disk, and the `finish` of a buffered writer gives the rest of it to the system
(`drop.waits`). These are waits like others, and report a request. An error that a system has only
at the closing, as Linux may for a disk quota or a file on a network, comes from `close` alone,
also after a `sync` that gave none.

r[std.io.print]
Printing is I/O like any other. Whoever reads the output may have stopped reading, and then a print
waits. So each function of std that writes to standard output or standard error lists
`&mut Suspend`, and none can be called in the block of a lock (`std.lock.block`).
`std::io::print(f"..")` and `std::io::println(f"..")` write to standard output, and list `&Stdio` as
well.

r[text.debug.late]
`debug!` is for looking at a program while it is being written. It needs no permission and never
waits, so it also works in the block of a lock:

- When a call returns, its line has been handed to the operating system, or is kept in a queue of
  a fixed size, or was dropped because the queue was full. When output goes on, a line says how
  many are missing.
- The program waits for the lines that are kept only when it ends, and for at most one second:
  when `main` returns, on `abort`, and in a crash that the system reports to it.

So a line is lost only if whoever reads the output is late, or if this program is ended by another
one. The lines of one thread stay in order, and no line is written into the middle of another. What
is written to the same output in another way, by `println` too, may come before a line that is
still kept. The messages of assertions, of `abort` and of failed tests go the same way as those of
`debug!`. In a simulation the lines go to the real standard error.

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
readable and takes memory for the time of the block then. If there is none, it gives an error. It
never waits for a buffer to become free, so a block may wait, and may be in another `receive`,
without a circle. At the end of the stream the bytes are empty.

r[std.io.many]
`file.read_many(&mut bufs, &offsets)` and `write_many` do several reads or writes of one file and
wait for all. They need as many offsets as places. In a fiber the driver has them at once. On a
thread they are done one after the other, or as the system's call for several does it. Each place
is filled or written whole, in no fixed order. The result is `Ok(())`, or the index and the error
of the first one in the list that failed, where the end of the file is an error too. Those before
that index are done. Those after it may be, in whole or in part.

What `write_many` writes must not overlap, since nothing says which would win. So its offsets are
in rising order, and each write ends at or before the next offset. If not, or if one would pass
the largest offset, it gives an error and writes nothing. Reads may overlap and come in any order.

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
data. Each machine has its own copy of every static of the program's Proverb code, and so has the
closure of the run, as if each were a process. They start with their first values, and so they do
again after a `restart`. The statics of C code are those of the one process.

Nothing of a machine from before its `restart` acts later: its fibers, threads and helper threads
do not run again, what they had asked the driver for ends without an effect, no timer of theirs
comes, and what they had open belongs to nobody. Their memory is not used for anything else before
the run is over, so nothing that is still lent leads to something new.

r[sim.repeat]
Two runs with one seed do the same, if the closure captured the same, it is the same built program
on the same kind of machine, and its trusted declarations are true. `Random` and what seeds a hash
table come from the seed. If the closure or a job lists `Globals`, each run is in a new process,
so that the statics of C code start anew as well. Standard output is the real one, and standard
input is empty.

Not covered is what comes from outside the simulated world all the same: running out of memory or
of threads, an error of the real standard output, what a program computes from the address of an
object, and how long something takes. The time of a `timeout` or an `abort_after` is the simulated
one, so these find what waits too long and not what computes too long.

So that nobody is misled by a seed, a failure names the build that it belongs to beside the seed,
and a number that is worked out from every choice and event of the run. `replay` takes all three.
It gives an error for another build, and says so if its run gives another number.

Threads of a simulation take turns only where one of them waits, so it finds no error that needs
two threads to act at once between two waits. Code that runs until another thread changes an
atomic never ends there, unless it calls `yield_now` meanwhile.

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
| `text.debug` | The diagnostic sink never waits, and keeps or drops lines, as `text.debug.late` says. The informative paragraph on ordinary printing is replaced: printing is done by functions of `std::io` (`std.io.print`), and none takes the runtime as an argument |
| `fn.entry.roots` | `std::sim` also makes a `Net`, `Fs`, `Clock`, `Random` and `Env`, for the jobs of a simulation |
| `trust.import.roots.host` (RFC 0019) | "It borrows `Host` only for an operation that no other root authorizes" gains the exception of `trust.import.roots.direct` |
