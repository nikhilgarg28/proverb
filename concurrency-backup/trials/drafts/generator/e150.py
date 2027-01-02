import sys; sys.path.insert(0,'/tmp/gen')
from edit import *
d=Doc('/home/user/proverb/spec/150-proposed-waiting-and-fibers.md')
d.sub("""So a lock that is written outside std shows `&Deadlock` in the signature of its `lock`, and so
does `Semaphore::acquire`, whose `Permit` may be held over a wait.""",
"""So a lock that is written with these functions outside std shows `&Deadlock` in the signature of
its `lock`, and so does `Semaphore::acquire`, whose `Permit` may be held over a wait. This does
not find every lock. A channel with one message in it can serve as one, held by whoever took the
message, and its `recv` lists no `&Deadlock`. What a program without a `Deadlock` cannot have is
said in `std.lock.order`, of std's lock blocks alone.""")
d.sub("""The handle may be ignored if""","""The handle may be ignored if""")
d.sub("""`g.spawn(job)` starts one and gives a handle that names the block, so it does not leave it. The
handle may be ignored if a value of type `R` may be dropped with no permission.""",
"""`g.spawn(job)` starts one and gives a `ScopedFiber<g, R>`, where `g` is the key of this block, so
the handle does not leave it. It may be ignored if a value of type `R` may be dropped with no
permission.""")
d.sub("""`fiber::scoped_group<k>()` is a group whose jobs may use what is lent for a lifetime `k`, as that
of `spawn_scoped<k>` may (`thread.scoped`). Its handles are `ScopedFiber<k, R>`. It holds
`&Alive<k>` until its block ends, so the lifetime cannot end before the fibers have.""",
"""`fiber::scoped_group<k>()` is a group whose jobs may use what is lent for a lifetime `k`, as that
of `spawn_scoped<k>` may (`thread.scoped`). `k` may occur in the types of its jobs and results.
Its handles are `ScopedFiber<g, R>` too, with the key `g` of the group's own block and not `k`,
so none is left when that block has ended, although `k` lives on. The group holds `&Alive<k>`
until its block ends, so the lifetime cannot end before the fibers have.""")
d.sub("""It may call `fiber::run`. The fibers of that scheduler then move with it, all together, and have no `Current`
either.""","""It may call `fiber::run`. The fibers of that scheduler then move with it, all together, and have no `Current`
either. No two of them, nor one of them and the pool's fiber, ever run at the same time. What they
did on one thread happens before what they do on the next one (`mach.thread`), so what they share
among themselves needs no atomic step.""")
d.sub("""`thread::group()` is the same block for threads, whose jobs are those of `thread.start`.""",
"""`thread::group()` is the same block for threads, whose jobs are those of `thread.start` and whose
handles are `ScopedThread<g, R>`.""")
a=d.t.index("r[cancel.request]"); b=d.t.index("## Waiting for several things")
d.t=d.t[:a]+wrap("""
r[cancel.request]
A fiber or a thread may be cancelled: by its group, by `cancel()` on its handle, or by a limit of
time. This is a request. From then on every wait of it that can report it (`cancel.report`) ends
with an error, the one in progress included, and so does every later one. What runs is never
stopped: a value that it holds stays with it, and it leaves its functions as on any other error.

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

`lock`, `acquire` of a `Mutex`, `join`, `g.wait()` and the exit of a group do not report it, and
wait on. A lock block is short, since nothing in it waits, and `acquire` shows `&Deadlock`. The
other three wait for something that has to be taken or ended in any case, and `join` may be for
one that nobody cancelled. A program that does not want to wait longer than some time for a thread
or a fiber waits with `select` for its handle or a timer first, and may cancel it then. The `join`
after that still takes as long as the other one needs to end.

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
""")+"\n"+d.t[b:]
d.sub("""Neither waits for what the source gives. They have `&mut Suspend` because a source may keep its
state in a lock or a `LocalMutex`. `watch` changes nothing that `try_take` can see.""",
"""Neither may wait for what the source gives, or for anything else but a lock that keeps the
source's state. They have `&mut Suspend` for that, and for a `LocalMutex`. Nothing checks this:
an implementation that waits longer keeps its caller from the other sources for so long. `watch`
changes nothing that `try_take` can see.""")
d.sub("""`join` returns at once with the result.""","""`join` returns at once with the result. An `Option<S>` is a source where `S` is one. `None` never
has anything, so a loop takes a receiver that is closed, or a timer that it is done with, out of
its `select` by setting it to `None`.""")
d.sub("""A source enters the waiter in a `std::task::WaitList`, which has `add(w)`, `wake_one()` and
`wake_all()`. When a wait is over, its waiter leaves every list that it is in. If a list had woken
it and it took nothing from that source, the list wakes the next one. So nothing is left lying
while somebody waits for it.""",
"""A source enters the waiter in a `std::task::WaitList`, which has `add(w)`, `wake_one()` and
`wake_all()`. Whoever changes a source, from any fiber or thread that may, first makes the change
and then calls one of the two. Of an `add` and a wake of the same list one comes first. If it is
the `add`, the waiter is woken. If it is the wake, what was done before it happens before what
follows the `add`, so a `try_take` after that sees it.

When a wait is over, its waiter leaves every list that it is in, whether something was taken or
the caller was cancelled. If a list had woken it and it took nothing from that source, the list
wakes the next one. So nothing is left lying while somebody waits for it.""")
d.sub("""`select(&mut a, &mut b)`, for two to eight sources, waits until one of them has something and
takes from that one alone. If several have, the first one listed is taken. It gives
`Result<First<A::Item, B::Item>, Stop>`, with a variant for each source. If the caller is
cancelled it gives `Err(Stop::Cancelled)` and takes nothing.""",
"""`select(&mut a, &mut b)`, for two to eight sources, waits until one of them has something and
takes from that one alone. It gives `Result<First<A::Item, B::Item>, Stop>`, with a variant for
each source. If the caller is cancelled before something was taken, it gives
`Err(Stop::Cancelled)` and takes nothing.

It tries the sources in the order in which they are listed, and takes from the first one that has
something. If none has, it lets each of them `watch`, tries all once more in the same order, and
then waits until a list has woken its waiter, which it does not do if one has already. Then it
begins again. So an event between a try and the wait is not missed, and it is the place in the
list that decides between two events, not which of them came first. A source that has something
at every call, such as a receiver whose senders are gone, keeps all that are listed after it from
being taken.""")
d.save()
