# How does code wait, and how do fibers work?

- **Kind:** decision
- **Status:** open
- **Blocks:** fibers, cancelling, `select`, and cleanup that waits
- **Rules:** `perm.suspend`, `suspend.primitive`, `suspend.where`, `suspend.foreign`, `fiber.run`, `fiber.spawn`, `fiber.yield`, `fiber.group`, `fiber.pool`, `fiber.memory`, `fiber.local`, `cancel.report`, `select.first`, `select.turns`, `drop.waits`, `ops.using.needs`

## Question

Is [RFC 0150](../design/rfcs/0150-waiting-and-fibers.md) accepted, with chapter 150 and the examples in `litmus-packages/fibers/`?

## Log

### 2026-12-25 and 26, answered by the owner one at a time

1. A function that may wait lists `&mut Suspend`. Threads and fibers share one set of such functions.
2. Threads stay, and fibers are a library on top.
3. The wait below all others needs `&Deadlock` too, so that a lock written outside std shows it.
4. A C function that may wait lists `&mut Suspend`. Called from a fiber it runs on a helper thread.
5. `fiber::run` starts a scheduler, `fiber::spawn` gives a handle that must be joined, and a group looks after its fibers.
   A `Scope` can say what its exit needs.
6. Schedulers nest, and no type says which one a fiber belongs to.
7. Fibers of a pool may move between threads. Those of `fiber::run` stay.
8. Cancelling is an error that the wait returns. There is no way to end a single fiber from outside, only `abort_after`.
9. Leaving a group cancels its fibers. `g.wait()` lets them finish.
10. `select` is a function, and the first source listed wins.
11. `LocalMutex<T>` is for what the fibers of one thread share.
12. A `drop` may wait. A type whose cleanup can fail has a function to end it instead.
13. `spawn` hands the job back if there is no memory. A fiber starts small and grows. If it can't, the process ends.

### 2026-12-26, found while the rules were written and reviewed

The owner hasn't seen these before the pull request:

1. `get`, `set` and `replace` of a `LocalMutex` need `&mut Suspend`. Otherwise a function could change the value while a block has it open.
2. `timeout`, `shield` and `abort_after` need `&Clock`, as `sleep` does.
3. A fiber of a pool is lent no `Schedule`. It calls `fiber::run`, and those fibers move with it. They have no `Current`.
4. A scope states three things about its block and not only what its exit needs: `Needs`, `NeedsMut` and `Holds`. The last one is how a lock block keeps `Suspend`.
5. A fiber that uses something of its thread is started with `fiber::spawn_on<t>(job)`. `fiber::spawn` takes only jobs that name no thread.
6. `Semaphore::acquire` needs `&Deadlock`, since a permit may be held over a wait.
7. The types of a C function that waits must have `Send`, unless it lists a `Current`. The error is on the declaration.
8. If C calls Proverb code that waits, its whole thread waits, fibers included.
9. A `select` on a handle says only that the fiber has ended. The result comes from `join`.
10. `shield` holds back only requests from outside its block, and `timeout` cancels what was started in its block too.
11. Lent data goes to fibers only through `fiber::scoped_group<k>()`, `fiber::scoped_pool<k>(n)` or `thread::scoped_group<k>()`. There is no
    `fiber::spawn_scoped`: a fiber can get its own handle from another one, and nothing would then keep the loan alive.
12. What a `Receiver` gives to `select` is an `Option`, `None` once nobody can send any more.
13. `try_take` and `watch` of a `Source` have `&mut Suspend`, since a source may keep its state in a lock. Neither waits for the event.

### 2026-12-26, from a second reader's review of the pull request

The owner hasn't seen these before:

14. Each wait has one step in which its event happens. If a request to stop comes before it, the wait took, sent and
    moved nothing. If it comes after, the wait gives its result and the next one reports the request.
15. What belongs to whom is fixed at the start, and a handle that is passed on changes nothing. A request that has
    reached a fiber is not taken back.
16. `select` tries all sources, lets each note the waiter, tries all again and then waits. First means first in the
    list. An `Option<S>` is a source too, and `None` never has anything, so that a loop can leave out a receiver whose
    senders are gone.
17. Every handle of a group names the group's own block, also in a group for lent data. Before, the handle of such a
    group named the loan and could outlive the group.
18. A target that can't switch fibers has no `std::fiber`. One thread for each fiber would break `spawn_on<t>` and
    `LocalMutex`.
19. `&Deadlock` shows for a lock that is built on std's lowest wait, not for one that is made of a channel.
20. The fibers of a pool, and those of a `fiber::run` in one, have a fixed order from one thread to the next, so what
    they share among themselves needs no atomics.
21. A group that is left without `g.wait()` cancels its fibers, on a normal way out as well. The owner chose this. No
    warning is planned, since the compiler doesn't know what a group is.

### 2026-12-26, fairness

The owner asked whether `select` can keep a source waiting forever, and answered two more questions:

1. Of the sources that have something, `select` takes from the one that went longest ago. This replaces answer 10 above. The order as written decides only among those that have not gone yet.
   So there is no second `select` for a fixed order: a new `Turns` for each call gives that.
2. A fiber whose waits never have to wait lets the others run after 128 of them in a row, and a function lets a long computation do the same.

Settled while writing it down, and not asked:

3. The sources stand in one tuple, `turns.select((&mut a, &mut b))`. A function has a fixed number of parameters, so without the tuple there would be a `select` for each number of sources.
4. `yield_now` is in `std::task` and not in `std::fiber`, since a function that calls it may also run on a plain thread, and a target may have no `std::fiber`.
5. A scheduler that itself runs in a fiber lets the outer fibers run at the latest after 64 of its own turns, and any scheduler looks for finished I/O as often.
6. In a simulation the seed decides before each wait whether the others run first.
7. A waiting function that is written outside std counts only where it calls one of std's. One that mostly finds what it waits for before that calls `yield_now` now and then.
   A function that only counts, as Tokio has, can come later.

### 2026-12-26, from the second reader's fourth look

Settled without asking the owner:

8. 128 is the most free waits that a fiber can have in a row, and std may let others run earlier. The number isn't part of what a program means. The same goes for the 64 turns.
9. `try_take` and `watch` don't count themselves. A lock that one of them takes inside is a wait like any other.

### 2026-12-26, accepted

The owner accepted RFC 0150 (08:30 UTC, [decision](../design/decisions/rfc-0150-accepted.md)). The issue stays open until it is built.
