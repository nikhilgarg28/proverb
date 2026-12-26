# 150. Waiting, fibers and cancelling

[RFC 0150](../design/rfcs/0150-waiting-and-fibers.md) proposes these rules, and none is
implemented. They build on [chapter 134](134-proposed-threads.md), whose words *lent*, *job*
and *root* they use. The table at the end names the rules that change.

## Waiting

r[perm.suspend]
`Suspend` is the right to wait: to stop until something outside the function happens, while
other code runs. Whoever runs a thread or a fiber has exactly one, and it is only ever lent
with `&mut`. `Suspend` is a sealed `Phantom` permission. It is `Fungible`, and not `Copy`, `Discard`
or `Send`, and has no `duplicate`. It comes to exist for `main`, a test entry, a defined
`extern fn` that lists `&mut Suspend`, and for the job of each thread and each fiber, and in no other way.

A function that may wait lists `&mut Suspend`, or `&mut Locked<A>`, with which it can wait only for a lock
(`std.lock.order`). There is no other mark: no `async`, no `await` and no second version of the function. One that does not list it returns without having
stopped its thread or its fiber for anything but the time that it computes. A function may take a
long time, or never end, without `Suspend`.

A place that is borrowed from a `&mut Suspend` keeps its function from waiting for as long as it is
held. Scopes that must not be interrupted are built on this alone: a lock block (`std.lock.block`)
and `fiber.local` hold it, and the language knows nothing else of them. A function that is running is the only one
that can use its `Suspend`: while it is lent on, its owner cannot wait, and so no other fiber of the thread runs.

r[suspend.primitive]
Everything that waits is written with one function, `std::task::wait_until_woken`, which needs
`&mut Suspend` and `&Deadlock`. A function that calls it lists `&Deadlock` too, unless it is
`trusted` and says why nobody whom it waits for can be waiting for it. So a lock that is written
outside std shows `&Deadlock` in the signature of its `lock`.

r[suspend.where]
What a wait does depends on where it runs, which is found at run time. In a fiber it sets the
fiber aside, and the scheduler of the fiber runs another one. On a thread outside a fiber it stops
the thread. The same holds for I/O (`rt.io`, chapter 151). Functions and types are the same for
both.

r[suspend.foreign]
An imported function that may stop its thread lists `&mut Suspend`, as one that may end the process
lists `&Abort`. That it does not is part of what its declaration asserts. One that calls Proverb
functions which list `&mut Suspend` lists it as well.

Called in a fiber, a function that lists `&mut Suspend` runs on a helper thread while the fiber
waits, with the arguments it was given, whose types therefore have `Send`. One that also lists the `Current` of a thread runs on
that thread, and stops the other fibers there until it returns. Called outside a fiber, both are ordinary calls.

## Fibers

r[fiber.run]
A fiber is a job that shares its thread with other jobs and gives the thread up only where it waits.
`fiber::run(job)` runs `job` as the first fiber of a new scheduler on the calling thread, and returns its result when
it and every other fiber of the scheduler have ended:

```proverb
fn run<J: ?Send + ?Discard + FirstJob>(job: J) -> J::Output needs(&mut Suspend, &Spawn, &J::Needs);

trait FirstJob: ?Send {
    type Needs: ?Send + ?Discard + Fungible;       // what the caller has and lends for the whole run
    type Output: ?Send + ?Discard;
    fn run(self) -> Output needs(&Needs, &mut Suspend, &Schedule);
}
```

The `Suspend` that the job is lent is its fiber's own. `Spawn` is for helper threads. The first job may borrow what the caller
of `run` has, `&Abort` or `&Current<t>` say, since it ends before `run` does.

When none of its fibers can run, a scheduler waits with the `Suspend` that `run` was given. So `run`
works inside a fiber too: that one is set aside, and its own scheduler runs others.

r[fiber.schedule]
`Schedule` is the right to start fibers on the innermost scheduler. It is a sealed `Phantom` permission,
`Fungible`, and not `Copy`, `Discard` or `Send`. It is only ever lent, by `fiber::run` to its job and by a
scheduler to each of its fibers.

r[fiber.spawn]
`fiber::spawn(job)` starts a fiber that runs `job` and gives a `Fiber<R>`. It needs `&Schedule`. If there is no
memory for the fiber it gives `Err(job)`. The new fiber runs at the earliest when its starter waits.
The job's body has `&mut Suspend` and `&Schedule`. It may list `&Current<t>` too, if its starter has that: the new fiber
runs on the same thread. It owns all else that it uses. Neither the job nor its result needs `Send`. Both are `Closed`;
`fiber::spawn_scoped` is to `fiber::spawn` what `spawn_scoped` is to `spawn` (`thread.scoped`).

A `Fiber<R>` is linear and not `Send`. `join(self) -> R needs(&mut Suspend)` waits for its result.

r[fiber.group]
`using fiber::group() as mut g { .. }` is a block for fibers that do not outlive it. `g.spawn(job)`
starts one and gives a handle that may be ignored where `R` may be dropped: the group ends what is
ignored. The handle names the block, so it does not leave it.

At every exit from the block the group cancels the fibers that still run and waits for all of them.
`g.wait()` waits for them without cancelling, so a block whose fibers should finish ends with it.
`g.cancel()` cancels them and does not wait.

`fiber::scoped_group()` is a group whose jobs may use what is lent for a lifetime `k`, as those of
`fiber::spawn_scoped` may. It holds `&Alive<k>` until its block ends, so the lifetime cannot end before the
fibers have.

```proverb
fn load(a: Addr, b: Addr) -> Result<(Page, Page), IoError> needs(&mut Suspend, &Schedule, &Abort) {
    using fiber::group() as mut g {
        let left = g.spawn([a] || needs(&mut Suspend) { fetch(a) }).or_abort();
        let right = fetch(b)?;          // on an error `left` is cancelled
        Ok((left.join()?, right))
    }
}
```

r[fiber.pool]
`using fiber::pool(n) as mut p { .. }` is a group whose fibers run on `n` threads that the block starts and
stops. It needs `&Spawn`. When a fiber of a pool has waited, any of the threads may run it on. So
its job and its result have `Send`, and its body has `&mut Suspend` alone: no `Current`, and no `Schedule`, whose fibers would
have to stay on one thread. It may call `fiber::run`, and then the fibers of that scheduler move with it, all together, and
have no `Current` either. `thread::group()` is the same block for threads.

A fiber of `fiber::run` stays on its thread. A program that wants such fibers on several threads calls `fiber::run` in
each of them.

r[fiber.memory]
A fiber starts with a block of memory of a fixed small size, and holds there only what has to outlive a wait. If a
call that may wait needs more, the fiber gets a further block, and gives it back when the call returns.
If there is no memory for one, the process ends, as when a thread has no stack left. No signature shows this.
A fiber for which the compiler can tell that the first block is enough never needs another.

r[fiber.local]
`LocalMutex<T>` holds a value that the fibers of one thread share. It is not `Send`. `c.lock()` is a scope that
gives the value as a place for a `using` block and holds `&mut Suspend` until its end, so that nothing in the
block can wait or enter a second one. No other fiber runs meanwhile, so entering tests nothing and cannot fail.
`get`, for a `Copy` value, `set` and `replace` do the same for a single step. They need `&mut Suspend` too, which
keeps them out of the block, where the value is held.

## Cancelling

r[cancel.request]
A fiber or a thread may be cancelled: by its group, by `cancel()` on its handle, or by a limit of time. This is a
request. From then on every wait of it that can report it returns at once with an error that says
`Cancelled`, the one in progress included, and so does every later one. Its fibers and its groups are
cancelled with it. What runs is never stopped: a value that it holds stays with it, and it leaves its functions as
on any other error.

r[cancel.report]
A wait for something that may never come reports it: `recv`, `send`, `sleep`, `select`, `lock_when` and all I/O.
`Stop::Cancelled` is a value of the error type of each. A `send` that is cancelled gives back what was to be sent. `lock`,
`join`, `g.wait()` and the exit of a group do not report it. The first is held for a short time only, and what the
others wait for is cancelled itself.

r[cancel.thread]
On a thread outside a fiber a wait of std's own reports it at once. One inside a call to the operating system or
to an imported function reports it when that call returns.

r[cancel.scopes]
The scopes of this rule need `&Clock`, as everything that reads a clock does. `using timeout(d) as t { .. }` cancels what runs in the block when `d` has passed, and what the block did not start
is as before after it. `using shield(d) as s { .. }` keeps a cancelling from being reported in the block for
at most `d`, so that code can clean up with functions that wait. `cancelled()` says whether the caller is
cancelled, for a loop that computes and never waits. `t.expired()` says whether the time of `timeout` had passed.

r[cancel.abort]
There is no way to end one thread or one fiber from outside. `using abort_after(d) as w { .. }` ends
the process if the block is not done in time. It needs `&Abort`, `&Clock` and `&Spawn`, and its clock runs on a thread of its own, since what
hangs may hold the scheduler's.

## Waiting for several things

r[select.source]
What can be waited for implements `std::task::Source`:

```proverb
trait Source {
    type Item: ?Discard;
    fn try_take(&mut self) -> Option<Item>;        // takes it if it is there, and never waits
    fn watch(&mut self, w: &mut Waiter);           // says what should wake the waiter
}
```

Receivers, timers, connections and handles of fibers and threads do. `watch` changes nothing that `try_take` can see.

r[select.first]
`select(&mut a, &mut b)`, for two to eight sources, waits until one of them has something and takes from that one alone.
If several have, the first one listed is taken. It gives `Result<First<A, B>, Stop>`, with a variant for each source.

## Cleaning up

r[drop.waits]
A `drop` may list `&mut Suspend` in its `NeedsMut` (RFC 0049). A value with such a `drop` cannot go out of scope
where its function cannot wait, a lock block included. In std a type whose cleanup can fail with an
error that matters has no such `drop`. It is linear, and is ended by a function that gives the error, as a
buffered writer is by `finish(self) -> Result<(), IoError>`.

r[ops.using.needs]
`Scope` and `ScopeMut` have the associated types `ExitNeeds` and `ExitNeedsMut`, `()` unless the scope says
otherwise. `exit` takes them with `&` and `&mut` beside `Held<k>`. The block finds each at its start, by the rules of a call, and
at every exit lends it to `exit`. A type may state in `Inside<k>` that it borrows one of them, and then the block
holds it from its start.

## Existing rules this chapter would revise

| Rule | Revision |
|---|---|
| `fn.entry.roots` | an entry may list `&mut Suspend` |
| `types.class.send` | `Suspend`, `Schedule`, `Fiber<R>` and `LocalMutex<T>` lack `Send` too |
| `trust.import.roots` | a declaration also asserts that the function does not wait, unless it lists `&mut Suspend` |
| `foreign.frame` | an imported function that calls a Proverb function which lists `&mut Suspend` lists it |
| `ops.using`, `ops.using.exclusive` | the traits gain what the exit needs (`ops.using.needs`) |
| `values.drop.contract` (RFC 0049) | `Suspend` may be among what a `drop` borrows |
