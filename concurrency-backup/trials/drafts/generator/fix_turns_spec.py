p='/home/user/proverb/spec/150-proposed-waiting-and-fibers.md'
s=open(p).read()
def r(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a[:70]); s=s.replace(a,b)
r("""stops the caller until another one wakes it with `wake_one(&a)` or `wake_all(&a)`. It returns at
once if the atomic `a` does not hold `old`, so no wake is lost, and it does not notice that the
caller is cancelled.""","""stops the caller until another one wakes it with `wake_one(&a)` or `wake_all(&a)`. It does not
wait if the atomic `a` does not hold `old`, so no wake is lost, and it does not notice that the
caller is cancelled.""")
r("""r[fiber.group]
""","""r[fiber.yield]
A *free* wait is one that returns without its fiber having been set aside, because what it waits
for is there, or because it reports a request to stop. After 128 free waits in a row, the next
wait of a fiber begins by letting the others run. Its fiber then counts as woken, and goes on when
the policy has chosen it again (`rt.policy`, chapter 151). The count begins anew each time that a
fiber was set aside. So a fiber that finds a message at every `recv` does not keep its thread to
itself.

- A function that waits for several things, one after the other, counts once for each. One that
  never waits does not count and lets nobody run, whatever it lists: `try_take`, `try_lock`, and
  `get`, `set` and `replace` of a `LocalMutex`.
- The others run before the wait has done anything. So nothing was taken by then, and a request to
  stop that comes meanwhile is reported as any other.
- Where a wait stops the thread (`suspend.where`), it does not count and lets no other fiber run.
- A program can rely on this for no order. Any call that may wait may let others run. In a
  simulation the seed decides before each wait whether they do (`sim.check`, chapter 151).

`std::task::yield_now()` lets the others run once, whatever the count is. It needs `&mut Suspend`,
is for a loop that computes for long, and reports no request to stop, since it always returns. On
a thread outside a fiber it asks the system to run another thread, which that may decline.

A scheduler that itself runs in a fiber lets the other fibers of the outer one run at the latest
after 64 turns (`rt.own.loop`, chapter 151) of its own. A fiber that computes, and neither waits
nor calls `yield_now`, keeps its thread to itself.

r[fiber.group]
""")
r("""the time has come, a read or an accept would not wait, or the job has ended, after which
`join` returns at once with the result.""","""the time has come, a read or an accept would not wait, or the job has ended, after which
`join` gives the result without waiting for it.""")
a=s.index("r[select.first]\n"); b=s.index("## Cleaning up\n")
s=s[:a]+"""r[select.first]
`turns.select((&mut a, &mut b))`, for a tuple of two to eight sources, waits until one of them has
something and takes from that one alone. It gives `Result<First<A::Item, B::Item>, Stop>`, and for
three to eight sources a `First3` to `First8`, each with a variant for every source. If the caller
is cancelled before something was taken, it gives `Err(Stop::Cancelled)` and takes nothing.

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

"""+s[b:]
open(p,'w').write(s)

p='/home/user/proverb/spec/151-proposed-runtimes-and-io.md'
s=open(p).read()
r("""return without a cause. So a `wait` until a time that has passed only collects what is there. The
scheduler calls it so from time to time while fibers run, and always before it takes it that no
fiber can run.""","""return without a cause. So a `wait` until a time that has passed only collects what is there. The
scheduler calls it so at the latest after 64 turns (`rt.own.loop`), and always before it takes it
that no fiber can run.""")
r("""A *turn* runs one fiber until it waits or ends.""","""A *turn* runs one fiber until it is set aside, lets the others run (`fiber.yield`, chapter 150) or
ends.""")
open(p,'w').write(s)
