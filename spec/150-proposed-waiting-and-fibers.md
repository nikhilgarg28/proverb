# 150. Waiting, fibers and cancelling

These rules are from [RFC 0150](../design/rfcs/0150-waiting-and-fibers.md), which the owner accepted
on 2026-12-26. None is implemented yet. They build on [chapter 134](134-proposed-threads.md), whose words *lent*, *job* and
*root* they use, on the lifetimes of [chapter 145](145-proposed-block-lifetimes.md), and for
`drop.waits` and `Merged` on RFC 0049. The table at the end names the rules that change.

## Waiting

r[perm.suspend]
`Suspend` is the right to wait: to stop until something outside the function happens, while other
code runs. Whoever runs a thread or a fiber has exactly one, and it is only ever lent with `&mut`.
`Suspend` is a sealed `Phantom` permission. It is `Fungible`, and not `Copy`, `Discard` or `Send`,
and has no `duplicate`. It comes to exist for `main`, a test entry, a defined `extern fn` that
lists `&mut Suspend`, and for the job of each thread and each fiber, and in no other way.

A function that may wait lists `&mut Suspend`, or `&mut Locked<A>`, with which it can wait only
for a lock (`std.lock.order`). There is no other mark: no `async`, no `await` and no second
version of the function. One that lists neither returns without having stopped its thread or its
fiber for anything but the time that it computes. A function may take a long time, or never end,
without `Suspend`.

A scope that holds `&mut Suspend` until its block ends (`ops.using.needs`) keeps the block from
waiting. A lock block (`std.lock.block`) and `fiber.local` are built on this alone, and the
language knows nothing else of them. While a function has lent its `Suspend` on, it cannot wait,
and so no other fiber of the thread runs.

r[suspend.primitive]
Everything that waits is written with two functions of `std::task`. `wait_until_woken(&a, old)`
stops the caller until another one wakes it with `wake_one(&a)` or `wake_all(&a)`. It does not
wait if the atomic `a` does not hold `old`, so no wake is lost, and it does not notice that the
caller is cancelled. `wait_until_woken_or_cancelled` does the same, and gives `Err(Cancelled)` if
the caller is cancelled or gets cancelled meanwhile. Both may also return without a cause, so what
is waited for is tested again.

Both need `&mut Suspend` and `&Deadlock`. A function that calls one lists `&Deadlock` too, unless
it is `trusted` for one of two reasons:

- It waits for an event, such as a message, the end of a thread or a time, and not for something
  that another one holds. Such waits may be in a circle, and nothing is promised of them.
- It waits for something that is held, and says why no holder can be waiting for its caller, as a
  lock block does.

So a lock that is written with these functions outside std shows `&Deadlock` in the signature of
its `lock`, and so does `Semaphore::acquire`, whose `Permit` may be held over a wait. This does
not find every lock. A channel with one message in it can serve as one, held by whoever took the
message, and its `recv` lists no `&Deadlock`. What a program without a `Deadlock` cannot have is
said in `std.lock.order`, of std's lock blocks alone.

r[suspend.where]
What a wait does depends on where it runs, which is found at run time. In a fiber it sets the
fiber aside, and the scheduler of the fiber runs another one. On a thread outside a fiber it stops
the thread, or in a simulation it lets another thread have its turn (`sim.world`, chapter 151).
The same holds for I/O (`rt.io`, chapter 151). Functions and types are the same for all of these.

A wait with `&mut Locked<A>` stops the thread in a fiber too. The fiber holds a lock, so if it
were set aside, another fiber of the thread could wait for that lock while the thread waits for
this one.

A function that C called, and what it calls, waits as outside a fiber, since a scheduler cannot
leave C's frames on the stack of its thread. `fiber::run` works there, and waits in this way when
it has nothing to run.

r[suspend.foreign]
An imported function that may stop its thread lists `&mut Suspend`, as one that may end the
process lists `&Abort`. That it does not is part of what its declaration asserts. One that calls
Proverb functions which list `&mut Suspend` lists it as well.

Called in a fiber, an imported function that lists `&mut Suspend` runs on a helper thread while
the fiber waits, with the arguments it was given. So its parameters, its result, and each entry of
its `needs` and `gives` except `Suspend` have types with `Send`, and otherwise the declaration is
an error. One that also lists the `Current` of a thread runs on that thread, may have types
without `Send`, and stops the other fibers there until it returns. Called outside a fiber, both
are ordinary calls. `Suspend` itself is not handed to C, nor to the helper thread.

## Fibers

r[fiber.run]
A fiber is a job that shares its thread with other jobs and gives the thread up only where it
waits. `fiber::run(job)` runs `job` as the first fiber of a new scheduler on the calling thread,
and returns its result when it and every other fiber of the scheduler have ended:

```proverb
fn run<J: ?Send + ?Discard + FirstJob>(job: J) -> J::Output
    needs(&mut Suspend, &Spawn, &J::Needs, &mut J::NeedsMut);

trait FirstJob: ?Send {
    type Needs: ?Send + ?Discard + Fungible;       // what the caller has and lends for the whole run
    type NeedsMut: ?Send + ?Discard + Fungible;    // the same, with `&mut`
    type Output: ?Send + ?Discard;
    fn run(self) -> Output needs(&Needs, &mut NeedsMut, &mut Suspend, &Schedule);
}
```

The `Suspend` that the job is lent is its fiber's own. `Spawn` is for helper threads. The first
job may borrow what the caller of `run` has, `&Abort` or `&Current<t>` say, since it ends before
`run` does.

When none of its fibers can run, a scheduler waits with the `Suspend` that `run` was given. So
`run` works inside a fiber too: that one is set aside, and its own scheduler runs others. A
scheduler reads the clock and asks the system what has happened only for a fiber that waits for
it, which had the root for that when it began to wait.

r[fiber.schedule]
`Schedule` is the right to start fibers on the innermost scheduler. It is a sealed `Phantom`
permission, `Fungible`, and not `Copy`, `Discard` or `Send`. It is only ever lent, by `fiber::run`
to its first job and by a scheduler to each of its fibers, except those of a pool.

r[fiber.spawn]
`fiber::spawn(job)` starts a fiber that runs `job` and gives a `Fiber<R>`. It needs `&Schedule`.
If there is no memory for the fiber it gives `Err(job)`. The new fiber runs at the earliest when
its starter waits. The job's method is lent `&mut Suspend` and `&Schedule`, and it owns all else
that it uses. Neither the job nor its result needs `Send`. Both are `Closed`.

`fiber::spawn_on<t>(job)` needs `&Current<t>` too and lends it to the job, which runs on the same
thread. The types of the job and of its result may mention `t`, and no other open name.

There is no such function for a job that uses what is lent. A fiber could get its own handle from
another fiber of its thread, and then the loan could end before the fiber does.
`fiber::scoped_group` (`fiber.group`) is for such jobs, since its block waits for them.

A `Fiber<R>` is linear and not `Send`. `join(self) -> R needs(&mut Suspend)` waits for its result.

r[fiber.yield]
A *free* wait is one that returns without its fiber having been set aside, because what it waits
for is there, or because it reports a request to stop. After at most 128 free waits in a row, the
next wait of a fiber begins by letting the others run. Its fiber then counts as woken, and goes on
when the policy has chosen it again (`rt.policy`, chapter 151). The count begins anew each time
that a fiber was set aside. So a fiber that finds a message at every `recv` does not keep its
thread to itself.

- A function that waits for several things, one after the other, counts once for each. One that
  never waits does not count and lets nobody run, whatever it lists: `try_lock`, and the functions
  of a `LocalMutex`.
- `try_take` and `watch` (`select.source`) do not count themselves. If one of them takes a lock on
  the state of its source, that is a wait like any other. It counts if the lock was free. If it
  was not, the fiber is set aside, and the count begins anew.
- The others run before the wait has done anything. So nothing was taken by then, and a request to
  stop that comes meanwhile is reported as any other.
- Where a wait stops the thread (`suspend.where`), it does not count and lets no other fiber run.
- A program can rely on this for no order. Any call that may wait may let others run, since std
  may do so after fewer free waits than 128. How many it takes is fixed when std is built. In a
  simulation the seed decides before each wait instead (`sim.check`, chapter 151).

`std::task::yield_now()` lets the others run once, whatever the count is. It needs `&mut Suspend`,
is for a loop that computes for long, and reports no request to stop, since it always returns. On
a thread outside a fiber it asks the system to run another thread, which that may decline, and in
a simulation another one has its turn. A fiber that computes, and neither waits nor calls
`yield_now`, keeps its thread to itself.

A scheduler that itself runs in a fiber lets the other fibers of the outer one run at the latest
after 64 of its own turns (`rt.own.loop`, chapter 151). `run_turn` and `run_for` do not, so a
program with a loop of its own calls `yield_now` in it. This limit, that for free waits and the
one for collecting I/O (`rt.driver`, chapter 151) are three separate ones.

r[fiber.group]
`using fiber::group() as mut g { .. }` is a block for fibers that do not outlive it.
`g.spawn(job)` starts one and gives a `ScopedFiber<g, R>`, where `g` is the key of this block, so
the handle does not leave it. It may be ignored if a value of type `R` may be dropped with no
permission. The group then drops the result when the fiber has ended. `g.spawn_on<t>(job)` is to
`g.spawn` what `fiber::spawn_on` is to `fiber::spawn`.

At every exit from the block the group cancels the fibers that still run and waits for all of
them. `g.wait()` waits for them without cancelling, so a block whose fibers should finish ends
with it. `g.cancel()` cancels them and does not wait. What is started after that is cancelled from
the start. A group and its handles are not `Send`.

The locals of the block are dropped before that, as those of every block are
(`values.drop.order`), while its fibers still run. So a `drop` that waits for one of them, where
that one ends only when it is cancelled, waits forever. A value with such a `drop` belongs before
the block. Then it is dropped after the group has ended, on every way out.

`fiber::scoped_group<k>()` is a group whose jobs may use what is lent for a lifetime `k`, as that
of `spawn_scoped<k>` may (`thread.scoped`). `k` may occur in the types of its jobs and results.
Its handles are `ScopedFiber<g, R>` too, with the key `g` of the group's own block and not `k`, so
none is left when that block has ended, although `k` lives on. The group holds `&Alive<k>` until
its block ends, so the lifetime cannot end before the fibers have.

```proverb
fn load(a: Addr, b: Addr) -> Result<(Page, Page), IoError> needs(&mut Suspend, &Schedule, &Abort) {
    using fiber::group() as mut g {
        let left = g.spawn([a] || fetch(a)).or_abort();
        let right = fetch(b)?;          // on an error `left` is cancelled
        Ok((left.join()?, right))
    }
}
```

r[fiber.pool]
`using fiber::pool(n) as mut p { .. }` is a group whose fibers run on `n` threads that the block
starts and stops. It needs `&Spawn`. When a fiber of a pool has waited, any of the threads may run
it on. So its job and its result have `Send`, and the job's method is lent `&mut Suspend` alone:
no `Current`, and no `Schedule`, whose fibers would have to stay on one thread. It may call
`fiber::run`. The fibers of that scheduler then move with it, all together, and have no `Current`
either. No two of them, nor one of them and the pool's fiber, ever run at the same time. What they
did on one thread happens before what they do on the next one (`mach.thread`), so what they share
among themselves needs no atomic step. `thread::group()` is the same block for threads, whose jobs
are those of `thread.start` and whose handles are `ScopedThread<g, R>`. `fiber::scoped_pool<k>(n)`
and `thread::scoped_group<k>()` are to these two what `fiber::scoped_group<k>()` is to
`fiber::group()`.

A fiber of `fiber::run` stays on the thread that called it, or with the pool's fiber that did. A
program that wants such fibers on several threads calls `fiber::run` in each of them.

r[fiber.memory]
A fiber starts with a block of memory of a fixed small size, and holds there only what has to
outlive a wait. If a call that may wait needs more, the fiber gets a further block. It gives
that back when the call returns, or at its next wait if it keeps it for another call. If there is no memory for one, the process ends, as when a thread has
no stack left. No signature shows this. A fiber for which the compiler can tell that the first
block is enough never needs another.

r[fiber.local]
`LocalMutex<T>` holds a value that the fibers of one thread share. It lacks `Send`. `c.lock()` is
a scope like that of a `Mutex` (`std.lock.block`). It gives a `RefMut<k, T>` and holds `&mut
Suspend` until its end, so that nothing in the block can wait or enter a second one. No other
fiber runs meanwhile, so entering tests nothing and cannot fail. The block has no `Locked`, so it
cannot take a lock either. `get`, for a `Copy` value, `set` and `replace` do the same for a single
step. They need `&mut Suspend` too, which keeps them out of the block, where the value is lent.

## Cancelling

r[cancel.request]
A fiber or a thread may be cancelled: by its group, by `cancel()` on its handle, or by a limit of
time. This is a request. From then on every wait of it that can report it (`cancel.report`) ends
with an error, and so does the one in progress, unless its event has happened (`cancel.report`).
What runs is never stopped: a value that it holds stays with it, and it leaves its functions as on
any other error.

A request goes on to all that *belongs to* the cancelled one and has not ended, and from there
further. What belongs to whom is fixed when it is started, and does not change when a handle goes
to somebody else:

- A fiber or a thread that a group starts belongs to the group, and the group to whoever opened
  its block. So what is started on a group that somebody else opened is not one's own.
- Any other fiber or thread belongs to the one that started it. If that one has ended, only its
  handle can cancel it.
- The fibers of a `fiber::run` belong to its first fiber, and that to the caller of `run`.

What is started by one that is cancelled is cancelled from the start, unless a `shield`
(`cancel.scopes`) covers it. A request that has reached something is not taken back, also when the
`timeout` that made it has ended.

r[cancel.report]
A wait for something that may never come reports it: `recv`, `send`, `sleep`, `select`,
`lock_when`, `Semaphore::acquire` and all I/O. Each says so in its own error type: `Cancelled`
itself, `Stop` for channels and `select`, which is `Closed` or `Cancelled`, and
`IoError::Cancelled`. A `send` that is cancelled gives back what was to be sent.

Each such wait has one step in which its event happens: a message is taken or handed over, a
permit is given, a connection is accepted or made, a read or a write is done. If that step comes
before the wait has ended for the request, the wait gives its result as if nobody had asked, and
the next wait that can report the request does. Otherwise the step never happens. So a wait that
gives an error for a request took nothing, sent nothing and moved no byte. A wait for I/O ends
only when its operation has ended in one of the two ways. A function that waits more than once,
such as `write_all`, may have done a part of its work before.

`lock`, `acquire` of a `Mutex`, `join`, `g.wait()`, the exit of a group and what closes something
(`std.io.close`) do not report it, and wait on. A lock block is short, since nothing in it waits,
and `acquire` shows `&Deadlock`. The others wait for something that has to be taken or ended in
any case, and `join` may be for one that nobody cancelled. A program that does not want to wait
longer than some time for a thread or a fiber waits with `select` for its handle or a timer first,
and may cancel it then. The `join` after that still takes as long as the other one needs to end.

r[cancel.thread]
A wait of a thread outside a fiber reports a request as soon as one in a fiber does, also when it
waits for a connection or a pipe. A read or a write of a file on a disk and an imported function
go on until they return, and give their result. The next wait reports the request.

r[cancel.scopes]
The scopes of this rule need `&Clock`, as everything that reads a clock does.

- `using timeout(d) as t { .. }` cancels its caller when `d` has passed and the block has not
  ended, with what was started in the block, as `cancel.request` says. After the block the caller
  itself is no longer cancelled by it. `t.expired()` says whether the time had passed.
- `using shield(d) as s { .. }` keeps waits in the block from reporting a request that came from
  outside it, for at most `d`. It covers what is started in the block too: a request from outside
  reaches that when `d` has passed or the block has ended. So code can clean up with functions
  that wait. A `timeout` in the block works as always.

`cancelled()` says whether a wait that can report a request would report one here, for a loop that
computes and never waits. So in a `shield` it is false for a request from outside. It needs
`&Suspend`.

r[cancel.abort]
There is no way to end one thread or one fiber from outside. `using abort_after(d) as w { .. }`
ends the process if the block is not done in time. It needs `&Abort`, `&Clock` and `&Spawn`, and
its clock runs on a thread of its own, since what hangs may hold the scheduler's.

## Waiting for several things

r[select.source]
What can be waited for implements `std::task::Source`:

```proverb
trait Source: ?Send {
    type Item: ?Send + ?Discard;
    fn try_take(&mut self) -> Option<Item> needs(&mut Suspend);   // takes it if it is there
    fn watch(&mut self, w: &mut Waiter) needs(&mut Suspend);      // says what should wake the waiter
}
```

Neither may wait for what the source gives, or for anything else but a lock that keeps the
source's state. They have `&mut Suspend` for that, and for a `LocalMutex`. Nothing checks this: an
implementation that waits longer keeps its caller from the other sources for so long. `watch`
changes nothing that `try_take` can see.

The `Item` of a `Receiver<T>` is an `Option<T>`, which is `None` once there is no message and no
sender left. That of a timer, a connection, a listener and the handle of a fiber or a thread is
`()`: the time has come, a read or an accept would not wait, or the job has ended, after which
`join` gives the result without waiting for it. An `Option<S>` is a source where `S` is one. `None` never
has anything, so a loop takes a receiver that is closed, or a timer that it is done with, out of
its `select` by setting it to `None`.

A source enters the waiter in a `std::task::WaitList`, which has `add(w)`, `wake_one()` and
`wake_all()`. Whoever changes a source, from any fiber or thread that may, first makes the change
and then calls one of the two. Of an `add` and a wake of the same list one comes first. If it is
the `add`, the waiter is woken. If it is the wake, what was done before it happens before what
follows the `add`, so a `try_take` after that sees it.

When a wait is over, its waiter leaves every list that it is in, whether something was taken or
the caller was cancelled. If a list had woken it and it took nothing from that source, the list
wakes the next one. So nothing is left lying while somebody waits for it.

r[select.first]
`turns.select((&mut a, &mut b))`, for a tuple of two to eight sources, waits until one of them has
something and takes from that one alone. It needs `&mut Suspend` and gives
`Result<First<A::Item, B::Item>, Stop>`, with a `First3` to `First8` in place of `First` for three
to eight sources. Each of these has a variant for every source. If the caller is cancelled before
something was taken, `select` gives `Err(Stop::Cancelled)` and takes nothing.

It tries the sources one after the other, in the order that `turns` says (`select.turns`), and
takes from the first one that has something. If none has, it lets each of them `watch`, tries all
once more in the same order, and then waits until a list has woken its waiter, which it does not
do if one has already. Then it begins again. So an event between a try and the wait is not missed,
and of two events it does not matter which came first.

r[select.turns]
A `std::task::Turns` remembers in which order its sources went. A source *goes* when `select`
takes from it. Of those that have something, `select` takes from the one that went longest ago.
One that has not gone yet comes before all that have, and of several such ones the one that stands
first in the tuple. Nothing but a source that goes changes a `Turns`, so a call that was cancelled
does not.

So in a loop that keeps its `Turns`

- a source that alone has something goes again;
- a source that has something at every call goes at the latest after each of the others went once.

`Turns::new()` is one with which no source has gone. With a new one for each call it is always the
place in the tuple that decides, and a source that has something at every call keeps all that stand
after it from being taken. That is right for a call that is made once, and for a source that is to
come first each time.

A source is known by its place in the tuple. So a `Turns` belongs to one loop and one `select`. To
use it with other sources, or with fewer, is no error, and they then have the history of their
places. An `Option<S>` that is `None` keeps its place. A `Turns` is `Discard` and `Send` and not
`Copy`, and holds nothing of the sources.

## Cleaning up

r[drop.waits]
A `drop` may list `&mut Suspend` in its `NeedsMut` (RFC 0049). A value with such a `drop` cannot
go out of scope where its function cannot wait, a lock block included.

A wait in a `drop` is a wait like any other. In a fiber that was cancelled, one that can report
the request does so at once (`cancel.report`), and nothing shields a `drop` from that. So one that
wants to send a last message uses a `shield`, which has a limit of time, and one that only closes
something needs none (`std.io.close`).

In std a type whose cleanup still has something of the program's to write has no such `drop`. It
is linear, and is ended by a function that gives the error, as a buffered writer is by
`finish(self) -> Result<(), IoError>`. A file or a connection has nothing left to write, so it has
one, and `close(self)` for who wants the system's answer (`std.io.close`).

r[ops.using.needs]
`Scope`, `ScopeMut`, `During` and `DuringMut` have three more associated types. Each is a
permission or a tuple of them, and `()` where a scope needs nothing:

| Type | Lent to `enter` and `exit` | In between |
|---|---|---|
| `Needs` | with `&` | the body may use it too |
| `NeedsMut` | with `&mut` | the body may use it too |
| `Holds` | with `&mut` | the block holds it, so the body cannot use it |

`During` and `DuringMut` also have a type `Body`, since the permission of their block is that of
the key (`ops.using.period`). A `Body` is the first entry that `enter` gives and the first that
`exit` needs. The block keeps it in between as it keeps a `Held` (`ops.using.deed`), and lends it
to the body with `&mut` only.

`enter` and `exit` list the three of the table after what they have today, in the order given
here. An implementation states each type and repeats it in the two signatures
(`gen.trait.contract`). The block finds `Needs`, `NeedsMut` and `Holds` at its start, by the rules
of a call. What it found must be there at every exit: the body may lend it on, and may not give it
away.

A lock block has `Holds = Suspend` and `Body = Locked<A>`. A group of fibers has `NeedsMut =
Suspend`, so its body may wait and its exit too.

A tuple of scopes that is one place is a scope (`gen.scope.tuple`). Its `Needs` and `NeedsMut` are
those of its components, each permission counted once with `Merged` (RFC 0049), and its `Holds` is
the tuple of theirs. A head that lists several components finds these for each on its own.

r[ops.using.kept]
`During` and `DuringMut` have one more associated type, `Kept`, for a value that a block keeps
from its start to its end:

```
type Kept<k: Key>: ?Discard;
logic fn kept<k: Key>(s: ModelOf<Self>, v: ModelOf<Kept<k>>) -> Prop;    // `During` only
```

`enter` returns `(x: Inside<k>, kept: Kept<k>)`, and `exit` takes `kept: Kept<k>` as its last
parameter. In `During`, the last entry that `enter` gives is `@(Self::kept<k>(self, kept))`, and
`exit` needs the same proposition right after `@(over(k))`. `DuringMut` promises nothing about the
value, since its body may write the scope.

The block owns the value. It has no name in the body, and a call there does not find it among the
permissions in scope. Every exit of the block passes it to `exit`. A tuple of scopes that is one place is a
scope whose `Kept` is the tuple of its components' values and whose `kept` is the conjunction of
theirs. A head that lists several components keeps the value of each on its own.

## Existing rules this chapter would revise

| Rule | Revision |
|---|---|
| `fn.entry.roots`, `test.permissions`, `trust.abi.definition` | an entry, a test and a defined `extern fn` may list `&mut Suspend` |
| `trust.import.roots` | a declaration also asserts that the function does not wait, unless it lists `&mut Suspend` |
| `foreign.roots`, `foreign.frame` (RFC 0115) | an imported function that calls a Proverb function which lists `&mut Suspend` lists it; without RFC 0115 no such function can be passed to C |
| `ops.using`, `ops.using.exclusive`, `ops.using.period` (RFC 0145) | the traits gain the types of `ops.using.needs`, and `enter` and `exit` the permissions |
| `ops.using.period` (RFC 0145) | the two traits also gain `Kept` and `kept` (`ops.using.kept`, RFC 0215) |
| `ops.using.deed`, `elab.hold` | the block also finds and lends these permissions, and holds `Holds` from its start until after its last exit |
| `core.check.enter`, `core.check.enter.key`, `core.check.enter.pinned` | the calls of `enter` and `exit` take these permissions as arguments, and the entry holds the place of `Holds` exclusively until the `release` |
| `gen.scope.tuple`, `core.check.enter.tuple` | the built-in implementation passes each component its own |
| `values.drop.contract` (RFC 0049) | `Suspend` may be among what a `drop` borrows |
