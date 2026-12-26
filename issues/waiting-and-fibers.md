# How does code wait, and how do fibers work?

- **Kind:** decision
- **Status:** open
- **Blocks:** fibers, cancelling, `select`, and cleanup that waits
- **Rules:** `perm.suspend`, `suspend.primitive`, `suspend.where`, `suspend.foreign`, `fiber.run`, `fiber.spawn`, `fiber.group`, `fiber.pool`, `fiber.memory`, `fiber.local`, `cancel.report`, `select.first`, `drop.waits`, `ops.using.needs`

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
