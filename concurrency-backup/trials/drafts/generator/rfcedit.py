def ed(n,subs):
    p=f'/tmp/gen/rfc/{n}.md'; s=open(p).read()
    for a,b in subs:
        assert s.count(a)==1,(n,s.count(a),a[:80]); s=s.replace(a,b)
    open(p,'w').write(s)
ed('0134',[
("""A Corp also proves that whatever lies with an atomic can still be taken by somebody.""",
"""A step that only loads may see an old value, whose claim somebody has taken since. It can still learn from it what stays true for good. That is sound because a thread can't have both: a claim that rules the old value out reached it from whoever took that value's claim away, through a release and an acquire. After that the thread can't read the old value any more. The proof has to hold for every claim that may lie with the value, so a place that goes from A to B and back to A is covered. A `store` over a claim that owns nothing takes nothing out of the books: the claim stays there, and nobody has it.

A Corp also proves that whatever lies with an atomic can still be taken by somebody."""),
("""Whoever gives an owner's claim up needs a release, and the last one an acquire.""",
"""Whoever gives an owner's claim up needs a release, and the last one an acquire. `Weak::upgrade` needs an acquire as well, since a `Weak` has no right to the value.

The two counts of an `Arc` can't overflow, so `clone` doesn't test for it. Each handle takes the bytes of an address, and no handle can be forgotten without being dropped. Rust has to test, because `mem::forget` is safe there."""),
("""3. If neither owns the other, a field `order: MayLock<Log>` in the outer type states the order. Two types that state opposite
   orders are an error.""",
"""3. If neither owns the other, a field `order: MayLock<Log>` in the outer type states the order. Two types that state opposite
   orders are an error. The field says nothing about who owns what, so the check for circles doesn't look at it.

The compiler works out which type a lock leads to from all fields, private ones too, as it does for `Send`. A library that changes a private field can thereby take an order away that its users rely on. Then their code no longer compiles, and it never deadlocks. To promise an order a type writes `MayLock`, also where it owns the other type."""),
("""Two threads can still wait for each other's messages, or spin on two atomics. Only `Mutex` is covered.""",
"""Two threads can still wait for each other's messages, spin on two atomics, or have each other's handles and wait in two `join`s. Only `Mutex` and `RwLock` are covered.

`lock_when(c)` waits until the lock is free and `c` holds of the value. If the one that is woken finds that its `c` is false, the wake goes on to the next, so nobody sleeps while their condition is true."""),
("""Using one needs `&Globals`. `static mut` stays""","""Using one needs `&Globals`. Any number of threads may use it at once, and it is only ever lent with `&`. So `LOG.lock()` works, and `LOG.into_inner()`, which would end the lock, is an error. `static mut` stays"""),
("""Three parts of `mach.atomic.step` go beyond the spike: that a stake which tells its thread nothing new needs no order, as when an `Arc` is cloned, that a sole owner may use plain accesses, and that a plain `store` may only cover a deposit that owns nothing. They are proved in the model before anything is built on them.""",
"""Some parts of `mach.atomic.step` go beyond the spike. They are proved in the model before anything is built on them, each with its hard case:

- A stake that tells its thread nothing new needs no order. The case: one thread clones an `Arc`, another drops the last-but-one handle, and a third upgrades a `Weak`.
- A load may see an older write, whose deposit is gone, and a place may hold an earlier value again.
- A `store` may cover a deposit that owns nothing, which stays in the books. The case: a sole owner then goes back to plain accesses while another thread still has a stake that lets it observe the place.
- A sole owner may use plain accesses."""),
("""- An implementation of `Global` outside std: that its handle is all that reaches the storage.""",
"""- An implementation of `Global` outside std: that its handle is all that reaches the storage, that it is the same each time, and that zero bytes are a good first state.
- `Arc`, `Weak` and channels: that their counts can't overflow."""),
("""Steps 2 and 3 are measured for compile time on std and the LevelDB port. Each lock and counter of std is also run
under many random schedules on x86-64 and aarch64.""",
"""Steps 2 and 3 are measured for compile time on std and the LevelDB port. Each lock and counter of std is also run
under many random schedules on x86-64 and aarch64. Locks are measured with many threads that want them, `lock_in` inside a wanted lock and `lock_when` with many waiters included, by the slowest 1% and not only the average."""),
])
ed('0150',[
(", RFC 0049, which is still a proposal (PR 162)",", RFC 0049, which is still a proposal"),
("""- What the fiber started and hasn't joined is cancelled with it.
""","""- What the fiber started is cancelled with it, whoever has the handle by then.
- A wait either happened or it didn't. `Err(Stop::Cancelled)` from `recv` says that no message was taken. If the message came first, `recv` gives it, and the next wait reports the request.
"""),
("""If several are ready, the first listed wins, so runs can be
repeated, and the rare one should be listed first.""","""If several are ready, the first listed wins, not the one that was ready first. So runs can be
repeated, and the rare one should be listed first. A receiver that nobody can send to any more is always ready. To go on with the others, a loop has an `Option<Receiver<T>>` and sets it to `None`, which is never ready."""),
("""Any type can take part through the trait `Source`.""","""Any type can take part through the trait `Source`. `select` tries all, lets each note who waits, tries all again and only then sleeps, so nothing that happens in between is missed. Whoever writes a source changes its state first and wakes after that."""),
("""So only the
blocks of `Mutex` and `RwLock` come with a promise.""","""So only the
blocks of `Mutex` and `RwLock` come with a promise. The entry isn't a complete list of locks either: a channel with one message in it works as a lock, and shows nothing."""),
("""when the error happens.
""","""when the error happens. The other side of it: a server whose `accept` fails leaves its block, and its open connections are cancelled. If they should finish, it calls `g.wait()` on that way out too. The compiler can't warn of a missing `g.wait()`, since it doesn't know what a group is.
"""),
("""3. The switch and the memory of fibers, on x86-64 and aarch64, checked against the model of PR 111. Other targets run each fiber on a thread of its own at first.""",
"""3. The switch and the memory of fibers, on x86-64 and aarch64, checked against the model of PR 111. A target without a switch has no `std::fiber` until it gets one, and naming it there is an error. Running each fiber on a thread of its own would break `spawn_on<t>` and `LocalMutex`. For each backend a test keeps a `ThreadLocal` and calls a C function that depends on its thread, before and after a wait."""),
("""6. `drop` that waits, after RFC 0049.""","""6. `drop` that waits, after RFC 0049.

Each step is measured by its slowest 1% and by the memory that it keeps, not only by its average: many fibers that wait and are cancelled, a slow reader behind a fast writer, and more C calls that wait than there are helper threads."""),
])
ed('0151',[
("""- A driver may hand an `Op` back, and std does it on a helper thread. So a driver can be tiny, and std can add operations later.
- A program with its own loop calls `rt.run_for(Duration::millis(2))` in each turn. That needs `&mut Suspend`, so it can't happen inside a lock block.""",
"""- A driver may hand an `Op` back, and std does it on a helper thread. So a driver can be tiny, and std can add operations later. What the driver itself opened, such as a connection of a made-up network, can be used only with it.
- `wait` also collects results that are there already. The scheduler calls it now and then while fibers run, so a busy program still gets its I/O. A `wake()` from another thread is never lost, also if it comes just before the driver sleeps.
- A program with its own loop calls `rt.run_for(Duration::millis(2))` in each frame, or `rt.run_turn()` if its clock stands still during a frame. Both need `&mut Suspend`, so they can't happen inside a lock block. A fiber that computes for longer isn't interrupted."""),
("""fn parse<R: Read>(r: &mut R)""","""fn parse<R: ?Send + Read>(r: &mut R)"""),
("""parse(&mut bytes)           // needs only what the bytes are lent for, `&Alive<k>`
```
""","""parse(&mut bytes)           // needs only what the bytes are lent for, `&Alive<k>`
```

`?Send` is there so that `parse` also takes a reader that has to stay on its thread (0134).

A `write` that succeeds has taken at least one byte, which its author has to prove. So `write_all` always ends. An error of `write_all` doesn't say how much was written. Who needs to know calls `write`.
"""),
("""The ring itself is in `std::os::linux`,""","""`write_many` takes its offsets in rising order and without overlap, which costs one pass over them. Otherwise two writes of one call could race for the same bytes. If one fails, those listed before it are done, and those after it may be.

The ring itself is in `std::os::linux`,"""),
(""" So a thread that spins until another one changes an atomic never gets on there. And the machines share the program's statics, which real ones wouldn't.""",
""" So a thread that spins until another one changes an atomic never gets on there.

Each machine has its own copy of the program's statics, and gets fresh ones when it restarts, as a process would. Only one thread runs at a time, so std can put all statics into one block of memory and exchange its content when another machine has its turn. The statics of a C library stay shared, so a simulation that uses any runs each seed in a new process.

A seed belongs to one build of the program, and a failure names both. It also gives a number that sums up all events of the run. If a replay gets another number, it says so, in place of passing without the bug. Not covered are running out of memory, errors of the real standard output, and what depends on addresses."""),
("""One question is open: whether printing lists `&mut Suspend`. Writing to a terminal or a pipe may stop the thread for a moment, and then `println` couldn't be used in a lock block, or in any function that doesn't list it. I propose that it doesn't: std's output is a call that isn't handed to the driver, and only reading standard input waits. The text says nothing of it yet.""",
"""One question is open: whether printing lists `&mut Suspend`. I propose that it does, like all other I/O. Output may go to a pipe whose reader has stopped, and then a print waits for as long as that takes. If the reader waits for a lock that the printing thread holds, both wait forever, in a program without `&Deadlock`. The cost is that `println` doesn't work in a lock block, or in a function that doesn't list `&mut Suspend`. Code in a lock block formats into memory and prints afterwards. The text says nothing of it yet."""),
("""5. Processes, signals and the rest of the table.""","""5. Processes, signals and the rest of the table.

Each driver is compared with the others at the same number of operations in flight, for reads, writes and connections. The slowest 1% and the memory that is kept count as much as the average, also when readers are slow, when shared buffers run out, and when all helper threads are busy."""),
])
