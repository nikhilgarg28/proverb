# RFC 0134: Threads and shared memory

- **Status:** proposed
- **Issue:** issues/threads-and-shared-memory.md
- **Supersedes:** none

## Summary

Programs get threads, atomics, locks and globals that several threads use. A program that checks has no
data race, and its threads never wait for each other's `Mutex`es in a circle unless it says `&Deadlock`.

```proverb-loose
fn both(a: u32, b: u32) -> (u32, u32) needs(&Spawn, &mut Suspend, &Abort) {
    let left = spawn([a] || square(a)).or_abort();     // a thread that owns its `a`
    let right = square(b);
    (left.join(), right)                               // forgetting the join is an error
}
```

The language itself gains five things: steps of several threads in the machine model, a condition that every Corp proves, the class `Send`, a check that no type can own itself through a shared handle, and names for the generic parameters of a closure's method, `[n]<t> |x| ..`. `Mutex`, `Atomic`, `Arc` and the rest are std types that the language doesn't know.

This is the first of three RFCs. [0150](0150-waiting-and-fibers.md) adds waiting, fibers and
cancelling, [0151](0151-runtimes-io-and-simulation.md) runtimes, I/O and simulation. This one uses `Suspend` of 0150, the right
to wait. It needs RFC 0133 (`needs` on closures) and 0145 (lifetimes), which are accepted and not built. The examples also use RFC 0143, by which `push` and `new` give a `Result` when there is no memory, and RFC 0146, by which a statement may not ignore a value.
Nothing here is built. Accepting it authorizes the build and the trust listed at the end.

## Motivation

The machine model has one thread. So there is no way to use two cores, no atomic counter, no lock, and
RFC 0121 refuses every atomic instruction in asm. C code that calls a Proverb library from two threads gets
no promise at all.

Rust shows that data races can be refused at compile time. Three things it can't refuse are refused here: deadlocks
between locks, memory that leaks through a circle of `Arc`s, and an atomic whose order is too weak.

## Design

### `&` always means "doesn't change"

In Rust a `Mutex<T>` or `Cell<T>` can change behind `&`, and every tool has to know about that exception. Here it has none. A
`Mutex<T>` is a handle to a block of memory. The handle stays the same, and the block is what changes:

```proverb-loose
fn count(hits: &Atomic<u64>) { let _ = hits.fetch_add(1, Relaxed); }   // `hits` is the same handle afterwards
```

The cost is one allocation for each lock or atomic that is a field of something. A global one has none.

### What may go to another thread

Nearly everything may. A type lacks `Send` only if it reaches `OneThread`, a std type without bytes, through its fields or through what
it points to. So a `Box<Rc<u32>>` lacks it too. A library author who counts without atomics gets one in the handle by saying that the handle's rules hold on one thread only. One who writes a handle with a permission of their own says which types it may own or get at (`Over`), since otherwise it is taken to own anything. Nobody else writes anything.

Generic code takes only types with `Send`, unless its parameter says `T: ?Send`. std says so nearly everywhere: a `Vec` holds
anything, a `Mutex` only what may go to another thread.

There is no `Sync`. Rust needs it because a type may change behind `&`. Here a value that may be sent may
also be shared.

`Current<t>` is the opposite side: the right to do what has to happen on thread `t`, such as drawing in a window. Code that
has it is on that thread. Values stay free to travel, and only the calls that care ask for it.

A job that makes such a call has to name its own thread, because the language never guesses a parameter that only a permission mentions:

```proverb-loose
spawn([n]<t> || draw<t>(n))
```

`t` stands for the parameter of the method that the closure implements. The closure is generic in it, as a function `fn f<t>(x)` is, and each call says what it is. This works for every such trait, and also gives closures that can be kept anywhere, because what a call lends them is no part of their type:

```proverb-loose
let b = Button { on_click: [ten]<k> |x: Ref<k, u32>| x.get() < ten };     // each click lends for that call only
```

A closure that captures nothing is then written `[]<t> || ..`, because `<t> ..` would begin as `<T as Trait>::f` does.

### Starting and joining

A job owns what it uses. For the permissions, its starter makes a second one:

```proverb-loose
let own = abort.duplicate();                       // from `&mut Abort`
spawn([n, own] || { check(n) # (&own) })
```

or lends its own until the join, with a lifetime:

```proverb-loose
using<k> heap.lend() as h {
    let t = spawn_scoped<k>([h] || needs(&Alive<k>) { work() # (&h.*) }).or_abort();
    ..
    t.join()
}
```

`spawn` is no special function. It takes a value with a trait `Job`, whose one method is lent the
thread's `Current` and `Suspend` and nothing else. So a closure that asks for `&Heap` isn't a job, by the rules that closures have
anyway.

`duplicate` is safe because a root says what code may do, not that nobody else does it. The rights to memory, which do say that, have no
`duplicate`.

`abort` on any thread ends the process. So a lock is never found half-updated because its holder died, and `join` has no error.

### Races, in the proofs

Every access needs a claim today. A Corp now also says which claims allow which kind of access, and proves that two claims
held at the same time never allow two that collide. The three std needs:

| Claim | Allows |
|---|---|
| the whole of a place | plain reads and writes |
| a part of a place | plain reads |
| a place in a shared protocol | atomic steps |

A Corp may instead leave out this proof. Then its claims lack `Send`, and stay with code that runs one step after another. `Rc` and
0150's `LocalMutex` are made so.

A right to memory that is no claim of a Corp is either the whole place, or a lent handle whose loan ends before the whole is used again. So
a checked program has no race, for every type and every library, if the trusted functions listed below keep their contracts.

An atomic step moves claims. When a thread unlocks, the claim to the value goes *with* the write, and the thread that reads that write gets it. The proof of a step has to hold for every value that the step may find, since other threads change it at any time. It says what goes and what comes. What goes always needs a release, and what comes an acquire:

```proverb-loose
self.state.swap(0, Release)      // gives the value's claim up: fine
self.state.swap(0, Relaxed)      // error in the lock's own proof: nothing carries the claim over
```

Whoever writes a lock-free structure proves this once. Whoever uses it sees no proofs. For an `Atomic<u64>` on its own there is nothing to move, and every order is accepted. A new owner of an `Arc` gets a claim, but one that tells its thread nothing new, since the thread was already lent an owner's. So `Arc::clone` is `Relaxed`. Whoever gives an owner's claim up needs a release, and the last one an acquire. `Weak::upgrade` needs an acquire as well, since a `Weak` has no right to the value.

An `Arc` may be dropped where its value may, unless the value's `drop` gives something back (RFC 0049). Only the last of several owners drops the value, and which one that is isn't known before. So each owner of such a value calls `into_inner`, as with a linear one, and one of them gets it.

`clone` and whatever else makes one more handle test what their own step left in the count, as Rust's do. At half of what it can hold, or more, the process ends, as with a full stack. "Or more" matters: a thread may reach the half and be stopped by the system before its test, while others go on. A program with so many handles would need more memory than there is, mostly. But that is an argument about every place where a handle can be, and about every optimization that could leave one out. The test costs one comparison and needs neither.

A step that only loads may see an old value, whose claim somebody has taken since. So its proof can't use that claim as a whole. What it can use is the part of the claim that may be copied. That says what stays true for good, such as that a value was written once and never changes. It stays in the books when the rest is taken, so it fits everything that anyone has later. The proof has to hold for every claim that may lie with the value, so a place that goes from A to B and back to A is covered. A `store` over a claim that owns nothing takes nothing out of the books: the claim stays there, and nobody has it.

A Corp also proves that whatever lies with an atomic can still be taken by somebody. Otherwise a thread could leave a value that must not be lost there, together with the last right to get at it.

The rule looks at one location at a time. A lock made of two flags, where each thread sets its own and then reads the other's, is correct only because all `SeqCst` steps have one order. It has no proof here, and has to be `trusted`.

### Locks

```proverb-loose
using queue.lock() as mut q {
    q.push(job).or_abort();
    let _ = inbox.recv();     // error: the block holds `Suspend`, so nothing in it can wait
}
```

`lock()` borrows `&mut Suspend` for the block. That is the whole mechanism, and the language knows nothing of it. A thread in such a block
never waits, so it can't be part of a circle.

`q` is a `RefMut`. Its fields and methods work as on the value, and `q.* = x` replaces the value as a whole (RFC 0148).

To hold two locks:

1. `using (&a, &b).lock() as (mut x, mut y)` takes both at once, given a proof that they are different ones. While it waits for one, it doesn't keep
   the other.
2. `user.lock_in<Users>()` takes a lock inside the block of another, if the outer type owns the inner one. The compiler
   knows that from the types.
3. If neither owns the other, a field `order: MayLock<Log>` in the outer type states the order. Two types that state opposite
   orders are an error. The field says nothing about who owns what, so the check for circles doesn't look at it.

The compiler works out which type a lock leads to from all fields, private ones too, as it does for `Send`. A library that changes a private field can thereby take an order away that its users rely on. Then their code no longer compiles, and it never deadlocks. To promise an order a type writes `MayLock`, also where it owns the other type.

```proverb-loose
using users.lock() as u {
    let all = &u.all;                                        // a `Vec<Arc<Mutex<User>>, Malloc>`
    if i < all.len() {
        using all[i].lock_in<Users>() as mut x { x.visits = x.visits.wrapping_add(1); }
    }
}
```

A library that locks inside can offer a second function for callers that hold a lock, `log_in<O: Above<Lines>>(..)`.

In generic code only a bound such as this one says that a type comes before another. Otherwise the compiler works it out from the types.

A wait for such an inner lock stops the whole thread, in a fiber too. If the fiber were set aside with the outer lock, others on its thread could wait for that one, and the holder of the inner lock might be behind them.

For the rest there is `acquire()`, which gives a guard that must be released, may be kept over a wait, and needs `&Deadlock`.

Two threads can still wait for each other's messages, spin on two atomics, or have each other's handles and wait in two `join`s. Only `Mutex` and `RwLock` are covered.

`lock_when(c)` waits until the lock is free and `c` holds of the value. If the one that is woken finds that its `c` is false, the wake goes on to the next, so nobody sleeps while their condition is true.

### Allocation

`Arc::new`, `Mutex::new` and channels take memory from `Malloc`, and their types name no allocator, unlike `Vec` and `Box`. The last owner may be any thread, and it frees the block. An arena belongs to one place in the program, so it couldn't be used for them anyway. A value that must be used up may be shared too: the last `Arc` gets it back from `into_inner`, and an `Arc` of one can't be dropped.

### Types that can't own themselves

```proverb-loose
struct Node { next: Option<Arc<Mutex<Node>>> }      // error
struct Node { next: Option<Weak<Mutex<Node>>> }     // fine
```

A circle of `Arc`s is never freed. It needs a value that several owners share and that can change after it was made, so exactly
that is refused, at the declaration. Lists and trees with one owner for each link are fine, and so is everything that
can't change.

This rule is why a lock can hold a value that must not be lost, such as an open file: every such value can still be reached from the program
(`corp.owns`). With it, checked code frees all that it allocates, unless the program aborts, a thread never ends or the value sits in a static.

Hidden closures own nothing shared unless their type says so. A callback that keeps a handle to a log is an
`Any<|F: Handler + Keeps<Mutex<Log>>| -> Box<F>>`, and the check for circles then takes it to own one.

The check looks at declarations only, and at each once. A generic type is judged for whatever it could be given, so one that some
implementation of a trait could close into a circle is refused at that implementation.

What gets harder than in Rust is a general graph, and an interpreter whose closures hold their own scope. Both use
indices into a table.

### Globals

```proverb-loose
static NEXT: Atomic<u64> = 0;
static LOG: Mutex<Log> = Log { lines: 0 };
static CONFIG: Once<Config> = Unset;
static TABLE: Lazy<[u32; 256]> = make_table;        // runs on first use
static DEPTH: ThreadLocal<u32> = 0;                 // one for each thread
```

What is written is the starting value. The static is a handle to storage that the program always has, so nothing is allocated and no
code runs before `main`. In an array or a struct of locks each lock has its own storage, with its state beside its value, and the static is an array or a struct of handles. Using one needs `&Globals`. Any number of threads may use it at once, and it is only ever lent with `&`. So `LOG.lock()` works, and `LOG.into_inner()`, which would end the lock, is an error. `static mut` stays as RFC 0128 has it, and its `acquire` becomes an atomic step.

The function of a `Lazy` has no `needs`. If it could use globals, it could wait for itself, or two of them for each other. A value that
is loaded from a file or takes a permission to make goes into a `Once`, which `main` sets.

No global holds a root such as `Abort`. Otherwise a function that lists only `&Globals` could take it from there.

### Asm

An atomic instruction promises what one call of std promises, on every CPU. So asm, ordinary code and C can use one lock together. That needs
compilers to choose instructions that work together. This is what Clang emits. GCC on x86-64 emits the same. Cranelift has only `SeqCst` atomics:
on aarch64 they are the instructions of the `SeqCst` rows, and on x86-64 its store is a `mov` with an `mfence`, which also works with this
table.

| | x86-64 | aarch64 (8.3) | RISC-V |
|---|---|---|---|
| load, `Relaxed` | `mov` | `ldr` | `ld` |
| load, `Acquire` | `mov` | `ldapr` | `ld`, `fence` |
| load, `SeqCst` | `mov` | `ldar` | `fence`, `ld`, `fence` |
| store, `Release` | `mov` | `stlr` | `fence`, `sd` |
| store, `SeqCst` | `xchg` | `stlr` | `fence`, `sd` |
| add, `Relaxed` | `lock xadd` | `ldadd` | `amoadd` |
| add, `SeqCst` | `lock xadd` | `ldaddal` | `amoadd.aqrl` |

## Rules

| Rule | Examples |
|---|---|
| `types.borrow.still` | `litmus-packages/threads/shared-counter.accept.json`, `litmus-packages/threads/write-from-two-threads.reject.json`, `litmus-packages/threads/write-through-a-shared-loan.reject.json` |
| `mach.thread` | `litmus-packages/threads/shared-counter.accept.json`, `litmus-packages/threads/spawn-and-join.accept.json` |
| `mach.race` | `litmus-packages/threads/lent-to-a-thread.accept.json`, `litmus-packages/threads/write-from-two-threads.reject.json` |
| `corp.apart` | `litmus-packages/threads/lent-to-a-thread.accept.json`, `litmus-packages/threads/write-from-two-threads.reject.json` |
| `mach.atomic` | `litmus-packages/threads/exchange-that-stores-on-failure.reject.json`, `litmus-packages/threads/load-with-release.reject.json`, `litmus-packages/threads/shared-counter.accept.json` |
| `mach.atomic.step` | `litmus-packages/threads/lock-block.accept.json` |
| `mach.atomic.size` | `litmus-packages/threads/asm-half-of-an-atomic.reject.json`, `litmus-packages/threads/plain-access-to-an-atomic.accept.json` |
| `types.class.send` | `litmus-packages/threads/claim-that-does-not-say-what-it-owns.reject.json`, `litmus-packages/threads/counted-without-atomics.reject.json`, `litmus-packages/threads/generic-code-takes-a-local-handle.accept.json`, `litmus-packages/threads/generic-code-without-the-mark.reject.json`, `litmus-packages/threads/local-handle-in-a-box.reject.json`, `litmus-packages/threads/marked-parameter-goes-to-a-thread.reject.json`, `litmus-packages/threads/spawn-and-join.accept.json`, `litmus-packages/threads/thread-local-goes-to-another-thread.reject.json` |
| `thread.start` | `litmus-packages/threads/current-of-the-new-thread.accept.json`, `litmus-packages/threads/current-of-the-starter.reject.json`, `litmus-packages/threads/job-asks-for-a-root.reject.json`, `litmus-packages/threads/job-owns-a-duplicate.accept.json`, `litmus-packages/threads/scoped-job-in-a-plain-spawn.reject.json`, `litmus-packages/threads/spawn-and-join.accept.json`, `litmus-packages/threads/start-fails.accept.json` |
| `fn.closure.generics` | `litmus-packages/threads/closure-for-any-loan.accept.json`, `litmus-packages/threads/closure-parameter-without-a-list.reject.json`, `litmus-packages/threads/current-of-the-new-thread.accept.json`, `litmus-packages/threads/job-that-names-too-much.reject.json` |
| `thread.current` | `litmus-packages/threads/current-by-value.reject.json`, `litmus-packages/threads/current-of-the-new-thread.accept.json`, `litmus-packages/threads/current-of-the-starter.reject.json`, `litmus-packages/threads/start-fails.accept.json` |
| `thread.join` | `litmus-packages/threads/forgotten-join.reject.json`, `litmus-packages/threads/result-holds-its-own-thread.reject.json`, `litmus-packages/threads/spawn-and-join.accept.json` |
| `thread.scoped` | `litmus-packages/threads/lent-to-a-thread.accept.json`, `litmus-packages/threads/lent-value-in-two-threads.reject.json`, `litmus-packages/threads/scoped-handle-goes-to-another-thread.reject.json`, `litmus-packages/threads/scoped-job-of-another-block.reject.json`, `litmus-packages/threads/scoped-thread-leaves-its-block.reject.json` |
| `perm.root.spawn` | `litmus-packages/threads/spawn-and-join.accept.json`, `litmus-packages/threads/spawn-without-the-right.reject.json` |
| `perm.root.deadlock` | `litmus-packages/threads/guard-without-deadlock.reject.json`, `litmus-packages/threads/guard.accept.json` |
| `perm.root.duplicate` | `litmus-packages/threads/duplicate-of-a-shared-loan.reject.json`, `litmus-packages/threads/job-owns-a-duplicate.accept.json` |
| `static.shared` | `litmus-packages/threads/second-handle-to-a-storage.reject.json`, `litmus-packages/threads/static-array-of-locks.accept.json`, `litmus-packages/threads/static-atomic.accept.json`, `litmus-packages/threads/static-lock-around-a-vec.accept.json`, `litmus-packages/threads/static-lock-moved-out.reject.json`, `litmus-packages/threads/static-of-another-handle.reject.json`, `litmus-packages/threads/static-storage-of-ones-own-form.reject.json` |
| `static.shared.globals` | `litmus-packages/threads/static-array-of-locks.accept.json`, `litmus-packages/threads/static-atomic-unmarked.reject.json`, `litmus-packages/threads/static-atomic.accept.json` |
| `static.shared.class` | `litmus-packages/threads/static-holds-a-permission.reject.json`, `litmus-packages/threads/static-holds-a-thread.reject.json`, `litmus-packages/threads/static-lock-around-a-vec.accept.json`, `litmus-packages/threads/static-of-a-local-handle.reject.json`, `litmus-packages/threads/static-with-a-way-to-an-abort.reject.json` |
| `static.mut.shared` | `litmus-packages/threads/static-mut-from-two-threads.accept.json`, `litmus-packages/threads/static-mut-held-elsewhere.reject.json` |
| `static.lazy` | `litmus-packages/threads/lazy-that-reads-a-global.reject.json`, `litmus-packages/threads/lazy-without-suspend.reject.json`, `litmus-packages/threads/lazy.accept.json` |
| `static.thread` | `litmus-packages/threads/thread-local-given-back-to-another.reject.json`, `litmus-packages/threads/thread-local-goes-to-another-thread.reject.json`, `litmus-packages/threads/thread-local-without-current.reject.json`, `litmus-packages/threads/thread-local.accept.json` |
| `types.owner` | `litmus-packages/threads/claim-that-does-not-say-what-it-owns.reject.json`, `litmus-packages/threads/links-that-cannot-close.accept.json`, `litmus-packages/threads/node-owns-itself.reject.json`, `litmus-packages/threads/result-holds-its-own-thread.reject.json` |
| `types.owner.circle` | `litmus-packages/threads/callback-keeps-its-owner.reject.json`, `litmus-packages/threads/circle-in-a-union.reject.json`, `litmus-packages/threads/circle-through-a-hidden-type.reject.json`, `litmus-packages/threads/circle-through-a-parameter.reject.json`, `litmus-packages/threads/circle-through-an-associated-type.reject.json`, `litmus-packages/threads/circle-through-once.reject.json`, `litmus-packages/threads/circle-through-two-fields.reject.json`, `litmus-packages/threads/links-that-cannot-close.accept.json`, `litmus-packages/threads/node-owns-itself.reject.json`, `litmus-packages/threads/order-of-a-part-and-its-whole.accept.json`, `litmus-packages/threads/result-holds-its-own-thread.reject.json` |
| `types.owner.hidden` | `litmus-packages/threads/callback-keeps-its-owner.reject.json`, `litmus-packages/threads/callback-keeps-more.reject.json`, `litmus-packages/threads/callback-of-any-type.reject.json`, `litmus-packages/threads/callback-that-says-what-it-keeps.accept.json` |
| `std.lock.block` | `litmus-packages/threads/lock-block.accept.json`, `litmus-packages/threads/lock-in-a-lock-block.reject.json`, `litmus-packages/threads/lock-in-a-try-lock-block.reject.json`, `litmus-packages/threads/wait-in-a-lock-block.reject.json` |
| `std.lock.guard` | `litmus-packages/threads/guard-not-released.reject.json`, `litmus-packages/threads/guard-without-deadlock.reject.json`, `litmus-packages/threads/guard.accept.json` |
| `std.lock.order` | `litmus-packages/threads/inner-lock-first.reject.json`, `litmus-packages/threads/inner-lock-of-the-owner.accept.json`, `litmus-packages/threads/links-of-one-type.reject.json`, `litmus-packages/threads/order-of-a-part-and-its-whole.accept.json`, `litmus-packages/threads/order-that-a-bound-does-not-state.reject.json`, `litmus-packages/threads/order-that-a-field-states.accept.json`, `litmus-packages/threads/orders-both-ways.reject.json`, `litmus-packages/threads/two-locks-in-one-step.accept.json`, `litmus-packages/threads/two-locks-that-may-be-one.reject.json` |
| `std.sync.own` | `litmus-packages/threads/last-owner-ends-a-value-that-gives-something.accept.json`, `litmus-packages/threads/last-owner-gets-the-value.accept.json`, `litmus-packages/threads/receiver-of-values-that-give-something.reject.json`, `litmus-packages/threads/shared-value-lost.reject.json`, `litmus-packages/threads/shared-value-that-gives-something-dropped.reject.json` |
| `asm.instr.atomic` | `litmus-packages/threads/asm-exchange.accept.json`, `litmus-packages/threads/asm-exclusive-pair.reject.json`, `litmus-packages/threads/asm-half-of-an-atomic.reject.json` |

`mach.thread`, `mach.race`, `corp.apart`, `mach.atomic.step` and `mach.atomic.size` are about the machine model and the proofs of a Corp. The programs above reach only a part of them. `mach.thread` refuses nothing: it says what runs. What refuses a step with too weak an order, a lock of two flags, or a Corp whose stakes collide is the proof of that Corp. Those examples are programs in Core's own form, and come with the Lean model.

## Evidence

Nothing here is built. On 2026-12-25 and 26 I ran programs on today's compiler in which small stand-ins, trusted and without real threads,
take the place of std's types. They test whether the types and permissions refuse what they should:

| What | Result |
|---|---|
| a lock block that holds `Suspend` | a wait, a second lock, and a function that locks inside are refused, P0224 |
| `duplicate`, and `Thread`/`ScopedThread` handles | run; a forgotten join is P0311 |
| `lock_in` and `MayLock`, with the order written by hand as trait implementations | run; a wrong or missing order is refused, P0224 and P0225 |
| the same lock blocks with `q.*`, and `[n]<t> \|x\| ..` | not run: neither is built. The form for closures was added to a copy of the parser. The 6,109 programs and tests in the repository then give the same trees and messages as before |
| a `Vec` freed by its owner's `drop` | runs with the default allocator, refused with another |

The rule for loads was too generous at first: it let a proof assume that the whole claim of an old write is still there. [A small proof in Lean](../../spikes/atomic-loads/README.md), without axioms, now shows for any Corp and any number of steps that what may be copied stays valid beside every claim that a thread can have later, and has an example in which the rest doesn't. It treats one order of all steps. PR 260 has the same fact for the graphs of C++20, where each thread sees steps in an order of its own.

For the counts of an `Arc` I ran every order of the steps of three threads that clone, downgrade, upgrade and drop, with counts that hold up to 7 and end the process at 4. No handle was wrong in 429,644 states. Without the test, a value was dropped while 8 owners were left. The same happened with two threads and a test for exactly 4, where the thread that reaches 4 is stopped before its test.

Not tried: the check for circles, `Send` and the shared statics, which need the compiler, and every proof about atomic steps.

For atomic steps there is a Lean spike (PR 260). It proves that threads whose claims fit together have no race. Of the hardware this
assumes only that no two accesses each happen before the other, so it covers C++20 and `mach.thread`. It proves a lock, reference counts, a
stack without locks, and two ways to free memory that others may still read. Those last three also use facts about the order of reads and writes
that C++20 states less strictly, and the proofs have to be looked at again for `mach.thread`. Some parts of `mach.atomic.step` go beyond the spike. They are proved in the model before anything is built on them, each with its hard case:

- A stake that tells its thread nothing new needs no order. The case: one thread clones an `Arc`, another drops the last-but-one handle, and a third upgrades a `Weak`.
- A load may see an older write, whose deposit is gone, and a place may hold an earlier value again. The case: one thread publishes a value, a second one takes its claim and publishes the value again with another claim, and a third one reads the first write only then. A `compare_exchange` that fails is such a load.
- A `store` may cover a deposit that owns nothing, which stays in the books. The case: a sole owner then goes back to plain accesses while another thread still has a stake that lets it observe the place.
- A sole owner may use plain accesses. The spike is a model on its own, and isn't connected to Core.

I also counted in the source of 111 popular Rust crates, by names, so roughly:

- 25 groups of about 19,000 types would be refused by an earlier, stricter form of `types.owner.circle`. About half are a pointer
  back to an owner, and become a `Weak`. The count doesn't cover associated types and hidden closures.
- Of 1,742 lock guards kept in a variable, 282 have a wait or a second lock directly after them.
- In 196 places a second lock is taken while one is held. In 59 it is found through the first.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | The class `Send`, on by default, with `?Send` on parameters. An interface shows whether a type has it only through its fields' types, so a private field that lacks it has to be named there. The check for circles runs once over the declarations, as the one for types of infinite size does. |
| Contracts, logic and proofs | A load gives what was read, and no fact about what the place holds later. Proofs of steps can use release and acquire. An algorithm that needs the one order of all `SeqCst` steps, as hazard pointers do, needs `trusted` until there is a rule for it. The spike has one for fences. |
| Ownership and permissions | Two new roots, `Spawn` and `Deadlock`. Roots have `duplicate`. `Locked<A>` and `Current<t>` are only ever lent. |
| Erasure and runtime behavior | A lock or an atomic is one pointer. Orders, `OneThread`, `MayLock` and all permissions have no bytes. `static mut` pays one atomic swap for `acquire`. |
| Modules, compilation and caching | `Send` and "leads to" are worked out from declarations and, for associated types, implementations, and are cached with them. No body is looked at. |
| C interoperability | Exported functions may be called on any thread that C starts, and may take a root by value. C may use the same atomics, since the orders are C's. |
| Diagnostics | An error for a type without `Send` names the path to its `OneThread`. One for a circle prints the path. One for a wait in a lock block names the lock. |
| Trust model and Lean model | See below. |

New trust, each with a contract in the source:

- `foundation::atomic`: that the backend compiles each step to an instruction with its order.
- `mach.thread`: that LLVM, Cranelift and the C compilers keep C++20's meaning for the plain and atomic accesses that we give them.
- `std::thread`: that the operating system starts a thread once, that `join` returns after it ended, and that each thread gets a `Current` of its own.
- `mach.thread`'s promise that no value comes out of a cycle of `Relaxed` reads and writes, which C++20 only recommends.
- `std::sync`: that the operating system's wait and wake do what they say. The locks themselves are proved.
- `static mut` (`trusted.statics`) for several threads, and `ThreadLocal`: that a thread's storage is found by no other thread, and that its value is dropped once, when the thread ends.
- An implementation of `Global` outside std: that its handle is all that reaches the storage, that it is the same each time, and that zero bytes are a good first state.
- `Arc`, `Weak` and channels: that a process has fewer threads than half of what a count can hold, so that a count which is tested right after each step up never wraps.
- `trusted.lifetimes` for several threads: that a loan has ended only after every thread that used it has.

The Lean model gets threads, the condition `corp.apart`, and the theorem that a checked program has no race, before the
compiler is changed.

## Alternatives

- **Locks and atomics that change behind `&`, as in Rust.** Saves an allocation for each. Then `&x` promises nothing about `x`
  unless one knows its type, `Sync` is needed, and the compiler can't rely on `&` for its optimizations.
- **Only `SeqCst` at first.** Simpler proofs. Everyone who writes a counter would pay for it on Arm and RISC-V.
- **A struct with its own `impl Job` in place of `[n]<t> || ..`.** No new syntax, and about five more lines for each job that calls something tied to its thread.
- **Other places for the names of a closure:** between the bars, `|<t>, x|`, where nobody expects them, or in front, `for<t> [n] |x| ..` as in Rust, where `for` begins a loop. C++20 has them where they are here.
- **Leaving hidden types out of the check for circles.** Shorter types for callbacks, but a list of callbacks is where circles are most common.
- **An allocator for each `Arc` and `Mutex`.** `Arc<T, A>` in every signature, for a choice that hardly anyone would make. A type of its own can offer it later.
- **`detach`.** A thread whose handle is dropped can't be waited for, so `main` returns while it works. A program that wants such a thread keeps the handle in a list.
- **`Abort`, `Heap` and the others as `Copy`** (RFC 0137, withdrawn). Shorter at `spawn`. But every function would then be able to keep what it was only meant to use.
- **Allow waiting under a lock, as everyone else does.** Then every function that takes a lock could deadlock, and `&Deadlock` would be everywhere and mean nothing.
- **Ranks for locks,** `Mutex<d, T>` with a proof of `d < e`. This can order two locks of one type, such as a parent and a child in a tree, which types can't. I ran it with
  stand-ins. But every type that mentions the lock carries the rank, and modules have to agree on numbers. It can be added later beside this.
- **Allow circles, and free them by a collector or not at all.** Swift, C++ and Rust leak them. A value that must not be lost could then be lost, which `corp.owns` excludes.
- **CPU-specific promises for asm.** Arm orders a load after the load that gave its address. Using that saves an `ldapr`, but needs a
  second memory model for each CPU, and rules for mixing it with the first.

## Prior art

- **Rust:** `Send`, scoped threads, `Mutex<T>` that owns its value, `LazyLock`. Its guards may be held over an `.await`, which a lint warns of.
- **C++20's memory model**, and its [mapping to instructions](https://www.cl.cam.ac.uk/~pes20/cpp/cpp0xmappings.html).
- **Iris, RustBelt and GPS:** protocols whose steps move ownership along release and acquire. `corp.apart` and `mach.atomic.step` are this, with a Corp for the protocol.
- **Abseil:** [`LockWhen`](https://abseil.io/docs/cpp/guides/synchronization) in place of condition variables, and lock order found at run time.
- Inline asm with weak memory has been [worked out for x86](https://people.mpi-sws.org/~viktor/papers/oopsla2024-inline.pdf) only.

## Unresolved questions

The owner has answered every choice in this text, one at a time, on 2026-12-25 and 26. The
[issue](../../issues/threads-and-shared-memory.md) lists them, with the points that came up only while the rules were written and reviewed.

Left for later, and refused until then: `ldxr`/`stxr` pairs, atomic accesses to parts of a location, ranks for locks of one type, proofs that use the order of all `SeqCst` steps, and a `Lazy` whose function has `needs`. `Vec` in a static waits for RFC 0049, and `Lazy` for
traits on structs with a function pointer.

The build, each step with its Lean part first:

1. Threads, races and `corp.apart` in the model, with the Heap's proof of it.
2. `Send`, and the check for circles.
3. `foundation::atomic` with `Atomic<T>` and `Arc<T>` on it, and the backends' orders.
4. `spawn`, `join` and the roots.
5. `Mutex`, `lock_in` and the check of `MayLock`.
6. Shared statics, `Once`, `Lazy` and `ThreadLocal`.
7. Atomic instructions in asm.

Step 3 starts with the proof of `mach.atomic.step` in the model, where each thread sees the steps in an order of its own. Core gets the rule as it is proved there, and no protocol of std is checked by it before. The proof covers:

- a load, such as a failed `compare_exchange`, that sees a write whose deposit was taken since, also after the same value was written again: it gives the copyable part of that deposit, and nothing that somebody else has;
- a `Relaxed` step that takes what says nothing new, as in `Arc::clone`;
- a `store` that covers a deposit which stays in the books, and what then still allows the block to be freed, or to be used with plain accesses.

The tests of `Arc` have a thread that is stopped between the step that reaches the half and its test, while another one raises the count further. The other one ends the process and never gets a handle. Step 6 checks the offsets of an array of two locks, and of a struct whose parts have different alignments, on every backend.

Steps 2 and 3 are measured for compile time on std and the LevelDB port. Each lock and counter of std is also run
under many random schedules on x86-64 and aarch64. Locks are measured with many threads that want them, `lock_in` inside a wanted lock and `lock_when` with many waiters included, by the slowest 1% and not only the average.
