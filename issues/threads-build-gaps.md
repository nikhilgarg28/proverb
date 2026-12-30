# What the first build of `spawn` and `join` leaves out

- **Kind:** task
- **Status:** open
- **Blocks:** the end of milestone M5 of RFC 0134
- **Rules:** `thread.start`, `thread.join`, `thread.current`, `perm.root.duplicate`, `types.class.send`

## Task

`std::thread` has `spawn`, `Thread<R>` and `join` for a job that is a type of
its own with an `impl Job`, and each root has `duplicate`. Missing from what
chapter 134 says of them:

1. **Closures as jobs.** `spawn(|| ..)` needs a closure that lists permissions
   (RFC 0133) and one that names its thread (`fn.closure.generics`). So the
   examples in `litmus-packages/threads/` that start a thread don't run yet.
2. **`spawn_scoped`** and `ScopedThread<k, R>` need the lifetimes of RFC 0145.
3. **Cancelling.** `wait_until_woken` is there (`suspend.primitive`), and
   `wait_until_woken_or_cancelled` comes with cancelling.
4. **Random schedules.** `Arc` and the handles have run on real threads only,
   on x86-64. A build of std that switches threads at each atomic step, from a
   seed, is missing, and so are a sanitizer run and a run on ARM.
5. **Other systems.** Threads start through `pthread_create`. Only
   the C backend also has `CreateThread` for Windows, and only Linux has run.
   Waiting is a system call of Linux in the native backends. The C backend has
   it for macOS and Windows too, and elsewhere it lets others run instead.

Found beside it:

6. A bound `T: Closed` on the parameter of an `impl` makes every question about
   that trait unanswerable (P0200 for `<W<T> as Trait>::Output`). The bound on
   the function that needs it works, and std does that.
7. `#[derive(!Send)]` is accepted and does nothing. It should be an error that
   names `?Send` and `OneThread`.
8. A local that only an implicit `needs` or a proof search uses gets the
   warning W0003, "never used".
9. The release code of `spawn` still tests the tag of an `Option` that a proof
   has already excluded.
10. **A claim can hide a type without `Send`.** `types.owner` says that a
    `Holding` and a `Claim` are over every type until a proof says otherwise,
    and so lack `Send`. The compiler takes them to be over their type
    arguments. `Holding<HeapStake, Heap, { cell_of<T>(a, s) }>` names `T` only
    in a logical argument, so it passes for any `T`. Everything in std names
    its `T`. Of std's own types only `Current<t>` lacks `Send` so far, and no
    rule rests yet on it staying where it is. This must be closed before
    `Rc`, `LocalMutex` or `ThreadLocal`. RFC 0193 will say how.

## Log

### 2026-12-29, the build of the first part of milestone M5
Written with the build.
