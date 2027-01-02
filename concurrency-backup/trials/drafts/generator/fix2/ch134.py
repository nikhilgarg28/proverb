from lib import Ch
c=Ch('spec/134-proposed-threads.md')

c.sub('''An implementation proves that `reads`, `writes` and `stores` (`corp.trait`) hold only for accesses that the stake allows.''',
'''An implementation proves that `reads`, `writes` and `stores` (`corp.trait`) hold only for accesses that the stake allows, and that no exchange adds an access: what a stake is exchanged for allows no access that the stake does not.''')

c.set('mach.atomic.step','''
A Corp says what may lie with a value at a location that atomic steps use: `brings(l, v, d)` holds when the stake `d` may lie with the value `v` at `l`. Every atomic write leaves such a stake there, its *deposit*, which no thread has until a step takes it. The books say nothing of the value at such a location, because a thread learns it only by a step of its own.

An atomic step at `l` takes a claim to a stake `x` that allows it, and leaves a claim to a stake `y`. The caller proves what follows for every value `v` of the location's type and every deposit `d` with `brings(l, v, d)` that is valid together with `x`. It may assume nothing else of the value there, and nothing of the value at another such location.

- Before the step, an exchange that the Corp allows (`corp.trait`) makes of `x` a part that is *kept* and a part that is *sent*.
- A step that reads and writes in one, and writes `w`, makes of `d` and what is sent a part that is *taken* and a new deposit `d2` with `brings(l, w, d2)`, again by such an exchange.
- A `store` of `w` makes its deposit of what is sent alone and takes nothing. Nobody can take `d` any more, so the caller proves that `d` owns nothing (`corp.owns`).
- A step that only loads sends nothing and leaves `d` as it is. What it takes is a copy of the part of `d` that is equal to itself joined with itself.
- `y` is what is kept, joined with what is taken.

What the threads pass on this way needs an order:

- If something is sent, the step is a release: `Release`, `AcqRel` or `SeqCst`, or a `Relaxed` one after a `fence` with one of these orders by the same thread, which had what it sends at the fence and has not used it since.
- If something is taken, the step is an acquire: `Acquire`, `AcqRel` or `SeqCst`, or a `Relaxed` one, where what is taken can be used only after a `fence` with one of these orders by the same thread.
- What goes from `d` straight to `d2` needs neither. Nor does a stake that *adds no access*: joined with any stake that is valid with it, it allows only what that stake allows alone. So a count may be changed with `Relaxed`, as `Arc::clone` does.

A thread whose stake leaves no valid stake beside it that allows an access to `l` may use `l` with plain accesses, and with no order takes and leaves the deposit as a step that reads and writes in one does.

`SeqCst` gives a proof what `AcqRel` gives. A protocol that rests on one order of the steps at several locations, such as a lock of two flags where each thread sets one and then reads the other, has no proof by this rule, and its step is `trusted`.

A step for which this does not hold with the order it names has no proof, so a protocol with too weak an order is refused where it is written, and its users see nothing of it.
''')

c.set('types.class.send','''
`Send` is the class of types whose values and loans may be used on every thread. A type has it unless it *reaches* `std::marker::OneThread`, a type of std that has no bytes. A type reaches

- the type of each of its parts, which is a field, a payload, a component or an element, and what that reaches;
- for a closure, the type of each value that it captures, also by borrow;
- `T`, for `Ptr<T>`, and each type that a permission in it is over (`types.owner`). One that is over every type reaches `OneThread`.

So `Box<T, A>`, `Vec<T, A>` and `Ref<k, T>` lack `Send` where `T` does. `Snap<T>` and `ModelOf<T>` reach nothing. The compiler works this out for each instantiation, and no declaration states it.

A type parameter, an associated type, the `Self` of a trait and a hidden type of a trait value have `Send` unless they are marked `?Send`, as in `T: ?Send`. Only a marked one can stand for a type without `Send`, and a marked one counts as such a type. Beside the mark, a bound or a supertrait whose own `Self` is not marked is an error. A parameter of a closure type takes any closure and counts as lacking `Send`. What a closure is lent when it is called (`fn.closure.needs`) is not a part of it.

std marks every type parameter, associated type and `Self`, except those of values that go to another thread or that several may reach: a job and its result (`thread.start`), what an `Arc`, a `Mutex`, a `Once`, a `Lazy`, an `Atomic`, a channel or a static holds, and what is given to a pool of fibers.

In std these have a `OneThread`: `Current<t>`, `Locked<A>` (`std.lock.order`), `LocalCell<t, T>` (`static.thread`), `ScopedThread<k, R>` (`thread.scoped`), `Rc<T>`, and what chapters 150 and 151 list. There is no second class for what may be shared. What may be sent may be shared, since nothing changes behind `&` (`types.borrow.still`) and what does change behind a handle has a Corp that says who may do what (`corp.apart`).
''')

c.sub('''Otherwise a handle of a lent thread could leave its block inside one.''','''Otherwise a handle of a lent thread could leave its block inside one. Code that is given a job back runs it as `job.run<t>()`, with a `Current<t>` and a `Suspend` of its own.''')

c.set('thread.join','''
A `Thread<R>` is linear. `join(self) -> R needs(&mut Suspend)` waits until the thread has ended and gives its result, and any thread may call it. There is no `detach`. `abort` on any thread ends the process (`ops.abort`), with no destructor run on any thread, so `join` has no error to report, and a lock is never found held by a thread that is gone.

When `main` returns, the process ends. A thread that still runs then is one that was given its own handle, by way of something shared. It can only keep that handle or wait for itself, so it never ends, and nothing that it holds is dropped or freed early.
''')

c.set('thread.scoped','''
`spawn_scoped<k>(job)` starts a thread whose job may use what is lent for a lifetime `k`: the `run` of a `ScopedJob<k>` also has `&Alive<k>`. The types of the job and of its result may mention `k`, and no other open name (`gen.any.closed`), so not the key of another block either, which might end before the thread does. It needs `&Alive<k>` itself and gives a `ScopedThread<k, R>`, which is linear, names `k` and lacks `Send`. So only code that runs on the starting thread can join it, never the new thread itself. The block that made `k` cannot end while such a value exists, since every use of it, `join` included, needs `&Alive<k>`, and a value whose type names `k` cannot leave the block.

```proverb
fn index_both(a: &Doc, b: &Doc) -> (usize, usize) needs(&Spawn, &mut Suspend, heap: &Heap, &Abort) {
    using<k> (a.lend(), heap.lend()) as (d, h) {
        let t = spawn_scoped<k>([d, h] || needs(&Alive<k>) { index(&d.*) # (&h.*) })
            .or_abort();
        let n = index(b);
        (t.join(), n)
    }
}
```
''')

c.sub('''No part of it is a root permission, so a function that lists only `&Globals` finds no `Abort` in a static. A closure that is stored there may own one, which whoever stored it gave away.''',
'''It leads to no root permission (`types.owner`), so a function that lists only `&Globals` finds no `Abort` in a static. What a hidden type owns does not count here, where no method of its bounds gives something that leads to a root: a stored closure may own an `Abort`, which whoever stored it gave away, and nobody gets it out.''')

c.sub('''It gives a `LocalCell<t, T>`, or `None` if this thread has it out already. A `LocalCell` is linear, lacks `Send`, and gives the value with `get` and `get_mut`. `release<t>(cell)` needs `&Current<t>` and gives it back.''',
'''It gives a `LocalCell<t, T>` and the fact that its location is the one of this static on thread `t`, `NAME.loc<t>()`, or `None` if this thread has it out already. A `LocalCell` is linear, lacks `Send`, and gives the value with `get` and `get_mut`. `release<t>(cell)` needs `&Current<t>` and that fact, so no other static's cell fits, and gives it back.''')

c.set('types.owner','''
A type *leads to* the type of each of its parts, which is a field, a payload, a component or an element, and to every type that a permission in it is *over*. These are the types among the permission's type arguments. A `Holding` and a `Claim` (`corp.claim`) name what they own only in a logical argument. So each of them, and each permission that has one as a part, is over every type, unless the permission implements `foundation::marker::Over`. The one member of that trait is a proof that every value which the permission's stake owns (`corp.owns`) has a type among its type arguments.

A permission over a type is taken to be

- *shared*, so that several may own one value, unless it implements `foundation::marker::Sole`;
- *open*, so that the value may change while it is lent with `&`, unless it implements `foundation::marker::Still`.

One that implements `foundation::marker::Bare` owns none of what it names and is left out. Each of the three has one member, a proof about the permission's Corp: that no other stake that is valid together with this one owns the value, that no claim lets its holder write the value while this one is lent, and that the stake owns nothing (`corp.owns`).

`Box<T, A>` and `Vec<T, A>` are neither shared nor open. `Arc<T>` and `Rc<T>` are shared. `Mutex<T>`, `LocalMutex<T>`, `Once<T>` and an arena that is filled through `&` are open. `Receiver<T>` is both. `Weak<T>` and `Sender<T>` are bare.
''')

c.sub('''The check runs once over the declarations, with no instantiation, as that of `types.decl.finite` does. A generic type holds its arguments as its declaration holds its parameters, and a parameter itself leads to nothing. An associated type leads to its own arguments and to every type that an implementation defines it to be. So a type is refused if it could own itself at some use, and there is nothing left to check in the code that uses it.''',
'''The check runs once over the declarations, as that of `types.decl.finite` does. A generic type holds its arguments as its declaration holds its parameters, and a parameter itself leads to nothing. An associated type leads to what the implementation for its type defines. One of a type parameter, such as `S::Link`, is looked up where a declaration fills `S` in. If looking up leads to itself with arguments that grow, the associated type leads to every type that an implementation of its trait defines for it. An implementation is a declaration too, and is an error if the type that it defines closes the way. So a type is refused if it could own itself, and there is nothing left to check in the code that uses it.''')

c.sub('''fn push(queue: &Mutex<Vec<Job>>, job: Job, limit: usize) -> bool needs(&mut Suspend, &mut Malloc) {''',
'''fn push(queue: &Mutex<Vec<Task, Malloc>>, task: Task, limit: usize) -> bool needs(&mut Suspend, &Heap, &Abort) {''')
c.t=c.t.replace('        q.push(job).or_abort();','        q.push(task).or_abort();')
c.t=c.t.replace('-> bool needs(&mut Suspend, &Heap, &Abort) {\n    using queue.lock()','-> bool\n    needs(&mut Suspend, &Heap, &Abort)\n{\n    using queue.lock()')
c.sub('''`c` runs with the lock held and has no `Suspend`.''','''`c` runs on the waiting thread, with the lock held, and has no `Suspend`.''')

c.sub('''The inner block holds `Locked<A>` and has a `Locked<B>`.''','''A wait for such a lock stops the thread, in a fiber too, which is then not set aside (`suspend.where`, chapter 150). So whoever holds a lock by a block is always what runs on its thread, and never waits for a turn. The inner block holds `Locked<A>` and has a `Locked<B>`.''')
c.sub('''Nothing is said of threads that wait for messages, or that run until an atomic changes.''','''Nor does a thread stay asleep for a lock that is free, or a fiber that its scheduler could run: a fiber that is woken and cannot run, because nobody runs its `Runtime` (`rt.start`, chapter 151), passes the wake on. Nothing is said of threads that wait for messages or for a thread to end, or that run until an atomic changes.''')

c.add_after('std.lock.order','std.sync.own','''
`Arc::new(v)`, `Mutex::new(v)`, `Atomic::new(v)` and `channel(n)` take memory from `Malloc`, whose blocks any thread may free, so none of these types names an allocator. They need `&Heap`, and give the value back in an `Err` when there is no memory.

- `Arc<T>` leads to its value (`Deref`). `clone` gives one more handle, and `downgrade` a `Weak<T>`, whose `upgrade` gives an `Option<Arc<T>>`, `None` once the last owner is gone. `Arc::into_inner(self) -> Option<T>` ends a handle and gives the value to the one that is last.
- `Mutex<T>` and `Atomic<T>` have `into_inner(self) -> T` and `get_mut(&mut self)`. Whoever has the handle by `&mut` is the only one who can reach the value, so neither waits.
- Each of these handles may be dropped where a `T` may be, with the permissions that dropping a `T` needs, and is linear where `T` is. The last `Arc` drops the value. A `Weak<T>` and a `Sender<T>` may always be dropped.
- A `Receiver<T>` drops the messages that nobody took. `close(self)` gives them back as a `Vec<T, Malloc>` instead, which is the way for a linear `T`.
''')

c.sub('''| `corp.trait` | an implementation also proves `corp.apart` |''','''| `corp.trait` | an implementation also proves `corp.apart`, and states `brings` for the locations that atomic steps use |''')
c.save()
