p='/home/user/proverb/issues/waiting-and-fibers.md'; s=open(p).read()
a=s.index("### 2026-12-26, found while the rules were written")
s=s[:a]+'''### 2026-12-26, found while the rules were written and reviewed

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
'''
open(p,'w').write(s)
p='/home/user/proverb/issues/runtimes-io-and-simulation.md'; s=open(p).read()
a=s.index("### 2026-12-26, found while the rules were written")
s=s[:a]+'''### 2026-12-26, found while the rules were written and reviewed

The owner hasn't seen these before the pull request:

1. A `Driver` also has a `waker`, so that another thread can end its wait, and a `Policy` has an `end`, which takes it apart.
2. `sim::check`, `rt.run_for` and `rt.finish` need `&mut Suspend`. They run other fibers, which must not happen in a lock block.
3. A driver for the real system is made with `&Host`, since it can read the clock.
4. A simulation makes its own `Net`, `Fs`, `Clock`, `Random` and `Env`. Other roots, such as `Abort`, are lent by the test.
5. `read` promises that the number it gives fits the buffer, and a driver has to prove it.
6. An import that lists `&Net`, `&Clock` or another such root without `&Host` is an error.
7. The machines of a simulation share the program's statics.
'''
open(p,'w').write(s)
