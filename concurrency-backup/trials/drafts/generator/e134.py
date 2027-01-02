import sys; sys.path.insert(0,'/tmp/gen')
from edit import *
d=Doc('/home/user/proverb/spec/134-proposed-threads.md')
d.sub("""It may assume
nothing else of the value there, and nothing of the value at another such location.""",
"""It may assume
nothing else of the value there, and nothing of the value at another such location. `d` is the
deposit of the write whose value the step sees. For a step that only loads this may be an older
write than the last one, whose deposit has been taken since, so the proof covers that case as well,
and the one where a value has come back to a place that held it before.""")
d.sub("""Nobody can take `d`
  any more, so the caller proves that `d` owns nothing.""","""Nobody can take `d`
  any more, so the caller proves that `d` owns nothing. In the books `d` stays valid beside all
  other stakes, as something that nobody has.""")
d.sub("""When `main` returns, the process ends. A thread that still runs then is one that was given its own
handle, by way of something shared. Its own result cannot hold the handle (`types.owner.circle`),
so it can only keep it or wait for itself. It never ends, and nothing that it holds is dropped or
freed early.""","""So whoever has a handle cannot forget it, which is not to say that each thread is joined in the end.
A handle may be with a thread that never ends. Two threads may have been sent each other's and wait
in the two `join`s, and one may have its own. Its result cannot hold a handle to itself
(`types.owner.circle`), so none of these ends.

When `main` returns, the process ends, whatever still runs. Nothing that the other threads hold is
dropped or freed before that.""")
d.sub("""It needs `&Alive<k>` itself and gives a `ScopedThread<k, R>`,
which is linear, names `k` and lacks `Send`.""","""It needs `&Alive<k>` itself and gives a `ScopedThread<k, R>`,
which is linear, names `k` and lacks `Send`.""")
d.sub("""trait Global {
    type Start;                                                    // what is written after `=`
    fn at(start: Ptr<Self::Start>) -> Self;                        // the handle to its storage
}
""","""trait Global {
    type Start;                                                       // what is written after `=`
    type State;                                                       // what else it needs, such as a lock's word
    fn at(place: Ptr<Stored<Self::Start, Self::State>>) -> Self;      // the handle to its storage
}
#[repr(C)] struct Stored<S, T> { start: S, state: T }
""",raw=True)
d.sub("""The storage exists for the whole run, at one address, and nothing is allocated. `NAME` is the
handle. It never changes, so `types.borrow.still` holds of it. A struct, a tuple or an array that
has parts, all of which implement `Global`, does so too, and its `Start` has the parts' `Start`s.
No code runs before `main` or at exit. Only the use of a static calls `at`, as only `using` calls
`enter` (`ops.using.only`), so there is one handle to each storage. An implementation outside std
is `trusted` for the claim that its handle is all that reaches the storage.""",
"""The storage is a `Stored`, whose `start` has the written value and whose `state` has only zero bytes
at first. It exists for the whole run, at one address, and nothing is allocated. (Each machine of a
simulation has its own, `sim.world`.) No code runs before `main` or at exit.

`NAME` is the handle. It never changes, so `types.borrow.still` holds of it, and any number of
threads may use it at once. As with every static that is not `static mut`, it can only be lent with
`&`. So `LOG.lock()` works any number of times, and `LOG.into_inner()` and `LOG.get_mut()` are
errors. A struct, a tuple or an array that has parts, all of which implement `Global`, does so too.
Its `Start` and its `State` have those of the parts.

Only the use of a static calls `at`, as only `using` calls `enter` (`ops.using.only`). `at` has no
`needs` and only works out the handle from the address, so every use gives the same one. An
implementation outside std is `trusted` for three claims: that its handle is all that reaches the
storage, that two calls of `at` for one place give one handle, and that zero bytes are a good
`State`.""")
d.sub("""`c` runs on the waiting thread, with the lock held, and has no `Suspend`.""",
"""`c` runs on the waiting thread, with the lock held, and has no `Suspend`. Nobody stays asleep in a
`lock_when` while the lock is free and `c` would give `true`: whoever was woken and finds that its
own `c` gives `false`, or is cancelled, passes the wake on to one that has not looked since the
value last changed. If `c` reads something other than the value, such as an atomic, a change of
that wakes nobody.""")
a=d.t.index("With it `n.lock_in<A>()` takes"); a=d.t.rindex("With it",0,a+7)
b=d.t.index("This is worked out for types with their arguments filled in. Types that differ")
d.t=d.t[:a].rstrip()+"\n"+wrap("""
With it `n.lock_in<A>()` takes the lock of a `Mutex<B>`, if `A` *comes before* `B`. One *step* of
this order leads from a type `X` to a type `Y` if

- `X` leads to `Y` (`types.owner`), by a way with an open permission on it, or
- the declaration of `X` itself has a field `MayLock<Y>`.

`A` comes before `B` if steps lead from `A` to `B` and none lead from `B` to `A`. So two types are
never each before the other, and what comes before a type comes before all that follow it.

A field `MayLock<B>` has no bytes. It owns nothing, so `types.owner` and `types.owner.circle` leave
it out. It states an order where neither type owns the other, and for the type that has it alone,
not for one that contains that type. It is an error if steps lead from `B` back to the type that
has it. So of two types that state opposite orders the second one declared is refused, and a `B`
that has an `A` in a plain field, whose lock does not lead to that of `B`, may be locked inside the
lock of an `A` that says `MayLock<B>`.

What a type owns shows in the order, also what its private fields own. So a change there may take
an order away that others use, and then their `lock_in` is an error, never a deadlock. A type that
wants others to rely on an order says `MayLock<B>` even where it owns a `B`.

A wait for such a lock stops the thread, in a fiber too, which is then not set aside
(`suspend.where`, chapter 150). So whoever holds a lock by a block is always what runs on its
thread, and never waits for a turn. The inner block holds `Locked<A>` and has a `Locked<B>`.
""")+"\n"+d.t[b:]
d.sub("""No thread stays
asleep for a lock that is free,""","""No thread stays
asleep in a `lock` or a `lock_in` for a lock that is free,""")
d.sub("""`clone` gives one more handle, and `downgrade` a
  `Weak<T>`, whose `upgrade` gives an `Option<Arc<T>>`, `None` once the last owner is gone.""",
"""`clone` gives one more handle, and `downgrade` a
  `Weak<T>`, whose `upgrade` gives an `Option<Arc<T>>`, `None` once the last owner is gone. A
  `Weak` has no right to the value, so `upgrade` takes one and is an acquire, unlike `clone`
  (`mach.atomic.step`).""")
d.sub("""The last `Arc` drops the value. A `Weak<T>` and a
  `Sender<T>` may always be dropped.""","""The last `Arc` drops the value. A `Weak<T>` and a
  `Sender<T>` may always be dropped.
- The counts of these handles never overflow, and nothing tests for it. A count is as wide as an
  address, each handle takes the bytes of one, and those are used again only when the handle was
  dropped. So there are never as many as a count can hold. std has this as one trusted claim.""")
d.sub("""`LOG: Mutex<Log>""","""`LOG: Mutex<Log>""") if 0 else None
d.save()
