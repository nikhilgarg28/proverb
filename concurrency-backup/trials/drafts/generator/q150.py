p='/tmp/gen/rfc/0150.md'; s=open(p).read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a[:90]); s=s.replace(a,b)
r('''Fibers, groups, pools, cancelling and `select` are std functions and types. The language gains `Suspend`
at the entries of a program, a rule about C functions that wait, and one addition to `Scope`: what its exit needs. The compiler learns to keep a
waiting fiber in little memory.
''','''Fibers, groups, pools, cancelling and `select` are std functions and types. The language gains `Suspend`
at the entries of a program, a rule about C functions that wait, and one addition to `using`: a scope says what its block needs and what it holds. The
compiler learns to keep a waiting fiber in little memory.
''')
r('''says how a runtime is made. Nothing here is built. Accepting
it authorizes the build and the trust listed at the end.
''','''says how a runtime is made. It uses the lifetimes of
[0145](0145-one-lifetime-per-block.md), `x.*` of [0148](0148-deref.md) and, for cleanup that waits, RFC 0049, which is still a proposal (PR 162). Nothing here is
built. Accepting it authorizes the build and the trust listed at the end.
''')
r("    using hits.lock() as mut h { h += n; }       // no other fiber can run in here, so no lock is needed","    using hits.lock() as mut h { h.* += n; }     // no other fiber can run in here, so no lock is needed")
r('''`fiber::run` starts a scheduler and returns when all its fibers have ended. They stay on its thread, so they may use what is tied to it.
''','''`fiber::run` starts a scheduler and returns when all its fibers have ended. They stay on its thread, so what they share needs no lock. One that
uses something tied to the thread is started with `fiber::spawn_on<t>`, which lends it the thread's `Current<t>`.
''')
r('''A `Scope` has to say what its exit needs for this, since a group's exit waits. Today an exit can need nothing but what the scope itself gave.
''','''### What a block needs and holds

A group's exit waits, and today an exit can need nothing but what the scope itself gave. So a scope states two more things, as types:

```proverb-loose
type NeedsMut = Suspend;     // a group: found at the start and lent to the exit. The body may use it too
type Holds = Suspend;        // a lock block: the same, but the body can't use it
```

With `Holds` anyone can write a block in which nothing waits. The language knows nothing of locks.
''')
r("    fn db_query(c: &mut db, n: u32) -> i32 needs(&mut Suspend);","    fn db_query(c: &mut db, n: u32) -> i32 needs(&mut Suspend, &Host);")
r('''The declaration has to say it, as it has to say `&Abort`. In return the call does the right thing in a fiber: it runs on a helper
thread, which takes about 20 µs there and back, while other fibers go on. A function that depends on its thread lists that thread's `Current` and
isn't moved. C that lies about this blocks the thread. That is as with every claim about C, and the build lists them all.
''','''The declaration has to say it, as it has to say `&Abort`. In return the call does the right thing in a fiber: it runs on a helper
thread, which takes about 20 µs there and back, while other fibers go on. So its arguments must have `Send`. A function that depends on its thread lists
that thread's `Current` and isn't moved. C that lies about this blocks the thread. That is as with every claim about C, and the build lists them all.
`&Host` is there because the function talks to the system by itself (0151).

If C calls back into Proverb and that waits, the whole thread waits, fibers included. C's frames lie on the thread's stack, and a scheduler can't leave them.
''')
r('''- Every wait that may take forever reports it, and so does every later one. So ignoring one error doesn't keep a fiber alive.
''','''- Every wait for something that may never come reports it, and so does every later one. So ignoring one error doesn't keep a fiber alive.
- `lock()` and `join()` don't report it. A lock block is short, and what a `join` gives must not be lost. To wait for a fiber for a limited time, one uses `select` on its
  handle and a timer.
- What the fiber started and hasn't joined is cancelled with it.
''')
r("- One can't kill a single fiber or thread, since it may hold a lock or lent memory. `using abort_after(d)` ends the process if something is stuck.\n","- One can't kill a single fiber or thread, since it may hold a lock or lent memory. `using abort_after(d)` ends the process if something is stuck.\n")
r('''repeated, and the rare one should be listed first. Any type can take part through the trait `Source`.
''','''repeated, and the rare one should be listed first. Any type can take part through the trait `Source`. If a wake reaches a fiber that has meanwhile taken from another
source, the next one that waits there is woken in its place.

### What `Deadlock` covers

Every wait is built on `wait_until_woken`, which needs `&Deadlock`. std's own waits do without it in their signature where they wait for an event, such as a message, or where no
holder can be waiting, as with a lock block. A lock written elsewhere shows it, and so does `Semaphore::acquire`, since a permit may be held over a wait. So only the
blocks of `Mutex` and `RwLock` come with a promise. Two fibers that each wait for the other's message still wait forever.
''')
a=s.index("Three rules have no refused example."); b=s.index("## Evidence")
s=s[:a]+'''`suspend.where`, `fiber.memory` and `cancel.thread` have no refused example. They say what a wait does, how much memory a fiber takes, and when a call returns.
Tests of what runs come with the build.

'''+s[b:]
r("| `select`, and a timer of the user's own as a `Source` | run |","| `select`, and a timer of the user's own as a `Source` | run |")
r("Not tried: groups whose exit needs a permission, which today's `Scope` can't say, and everything about real switching.","Not tried: blocks that state what they need or hold, which today's `Scope` can't say, and everything about real switching.")
r("`Scope` and `ScopeMut` get `ExitNeeds` and `ExitNeedsMut`, `()` by default, so that today's scopes stay as they are. |","The four traits of `using` blocks get `Needs`, `NeedsMut` and `Holds`. An implementation states them, as `()` where it needs nothing, so each of today's gets three more lines. |")
r('''- std's locks, channels and `join` call that wait without `&Deadlock` in their signature. For `Mutex` the reason is `std.lock.order`.
''','''- std's locks, channels, timers and `join` call that wait without `&Deadlock` in their signature. For the lock blocks the reason is `std.lock.order`. The others wait for an event, and
  nothing is promised of them.
- `LocalMutex`: that nobody else runs while a block holds the `Suspend` of its fiber. It rests on `perm.suspend` and on `rt.own.loop` of 0151.
''')
r('''In Lean a fiber is a thread that takes steps only when it is chosen, so the theorem of 0134 covers it. `Suspend` needs no rule in
Core. It is a permission like any other.
''','''In Lean a fiber is a thread that takes steps only when it is chosen, so the theorem of 0134 covers it. `Suspend` needs no rule in
Core. It is a permission like any other. The rules for entering and leaving a block take the new permissions as arguments, and the entry holds the place of `Holds` until the
release. That change is made and proved in the model first.
''')
r("I found no language that shares the code and shows reliably in the signature what may wait.","Languages with effect types, such as Koka, Flix and Unison, can show in a type that a function may wait. I know of no language for systems programming that does so and has one set of\nfunctions for threads and fibers.")
a=s.index("The owner has answered every choice in this text"); b=s.index("The build settles the size of the first block")
s=s[:a]+'''The owner has answered the design choices in this text, one at a time, on 2026-12-25 and 26. The
[issue](../../issues/waiting-and-fibers.md) lists them, and also what came up only while the rules were written and reviewed.

'''+s[b:]
r("2. `ExitNeeds` on `Scope`, in Core and Lean first.","2. `Needs`, `NeedsMut` and `Holds` on the traits of `using` blocks, in Core and Lean first.")
open(p,'w').write(s)
p='/tmp/gen/rfc/0151.md'; s=open(p).read()
r('''fiber::run_with(UrgentFirst::new(), Uring::new()?, || ..)      // your order, your I/O
sim::check(1000, |world| ..)                                   // the same program, simulated
```

All of it is std, with no change to the language but one. An imported C function that goes to the operating system by itself has
to list `&Host`, so that the simulator can refuse it.
''','''fiber::run_with(UrgentFirst::new(), Uring::new()?, || ..)      // your order, your I/O
sim::check(1000, |world| ..)                                   // the same program, simulated
```

All of it is std, with one change to the language. An imported C function that goes to the operating system by itself has
to list `&Host`, so that the simulator can refuse it.
''')
r('''    fn next(&mut self) -> Option<F>;
}
trait Driver {''','''    fn next(&mut self) -> Option<F>;
    fn end(self, back: &mut Returned<F>);      // every fiber has ended
}
trait Driver {''')
r('''- An `F` is a fiber that can run and an `Op` an operation that a fiber waits for. Both must be used up. A policy that forgets a fiber, or a driver that forgets an
  operation, would be a program that hangs now and then. Here it doesn't compile.
''','''- An `F` is a fiber that can run and an `Op` an operation that a fiber waits for. Both must be used up. So a policy that drops a fiber or queues it twice doesn't compile, and neither
  does a driver that drops an operation. One can still keep them in a queue forever.
''')
r('''- A program with its own loop calls `rt.run_for(Duration::millis(2))` in each turn.
''','''- A program with its own loop calls `rt.run_for(Duration::millis(2))` in each turn. That needs `&mut Suspend`, so it can't happen inside a lock block.
- A driver for the real system is made with `&Host`. Otherwise `System::new().now()` would read the clock without `&Clock`.
''')
r('''io_uring have to own the buffer.
''','''io_uring have to own the buffer. A driver must show that the number of bytes that it reports fits the buffer.
''')
r("file.read_many(&mut pages, &offsets)?;              // all at once","file.read_many(&mut pages, &offsets)                // all at once")
r('''fn money_is_never_lost() -> TestResult {''','''fn money_is_never_lost() -> TestResult needs(&mut Suspend) {''')
r('''the clock jumps, so an hour of timeouts takes no time.
''','''the clock jumps, so an hour of timeouts takes no time. `Net`, `Fs`, `Clock`, `Random` and `Env` are the world's own, and the test needs none of them. Everything else, such as `Abort`, the
test has to have and lend.
''')
r('''It finds no error between two threads that both run at the same moment, such as a wrong order on an atomic. The proofs of 0134 are for those.
''','''It finds no error between two threads that both run at the same moment, such as a wrong order on an atomic. The proofs of 0134 are for those. A thread that spins until another one changes
an atomic never gets on there. And the machines share the program's statics, which real ones wouldn't.
''')
r("| a policy that runs urgent fibers first | runs; losing a fiber is P0311, queueing it twice P0310 |","| a policy that runs urgent fibers first | runs; dropping a fiber is P0311, queueing it twice P0310 |")
r("asserts, as all of its effects are. `sim.repeat` rests on that, and on no proof.","asserts, as all of its effects are. One that lists `&Net` or the like without `&Host` is refused. `sim.repeat` rests on these claims, and on no proof.")
a=s.index("The owner has answered every choice in this text"); b=s.index("Left for later: a `Policy` for pools")
s=s[:a]+'''The owner has answered the design choices in this text, one at a time, on 2026-12-26. The
[issue](../../issues/runtimes-io-and-simulation.md) lists them, and also what came up only while the rules were written and reviewed.

'''+s[b:]
open(p,'w').write(s)
