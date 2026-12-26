# RFC 0134: Threads and shared memory

- **Status:** draft
- **Issue:** issues/threads-and-shared-memory.md
- **Supersedes:** none

## Summary

Programs get threads, atomics, locks and globals that several threads use. A program that checks has no
data race, and none of its threads wait for each other's locks in a circle unless it says `&Deadlock`.

```proverb-loose
fn both(a: u32, b: u32) -> (u32, u32) needs(&Spawn, &mut Suspend, &Abort) {
    let left = spawn([a] || square(a)).or_abort();     // a thread that owns its `a`
    let right = square(b);
    (left.join(), right)                               // forgetting the join is an error
}
```

The language itself gains four things: steps of several threads in the machine model, a condition
that every Corp proves, the class `Send`, and a check that no type can own itself through a shared
handle. `Mutex`, `Atomic`, `Arc` and the rest are std types that the language doesn't know.

This is the first of three RFCs. [0150](0150-waiting-and-fibers.md) adds waiting, fibers and
cancelling, [0151](0151-runtimes-io-and-simulation.md) runtimes, I/O and simulation. This one uses `Suspend` of 0150, the right
to wait. It needs RFC 0133 (`needs` on closures) and 0145 (lifetimes), which are accepted and not built.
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
fn count(hits: &Atomic<u64>) { hits.fetch_add(1, Relaxed); }     // `hits` is the same handle afterwards
```

The cost is one allocation for each lock or atomic that is a field of something. A global one has none.

### What may go to another thread

Nearly everything may. A type lacks `Send` only if it has `OneThread` somewhere in it, a std type without bytes. A
library author who counts without atomics puts one into the handle. Nobody else writes anything.

There is no `Sync`. Rust needs it because a type may change behind `&`. Here a value that may be sent may
also be shared.

`Current<t>` is the opposite side: the right to do what has to happen on thread `t`, such as drawing in a window. Code that
has it is on that thread. Values stay free to travel, and only the calls that care ask for it.

### Starting and joining

A job owns what it uses. For the permissions, its starter makes a second one:

```proverb-loose
let own = abort.duplicate();                       // from `&mut Abort`
spawn([n, own] || { check(n) # (&own) })
```

or lends its own until the join, with a lifetime:

```proverb-loose
using<k> heap.lend() as h {
    let t = spawn_scoped([h] || needs(&Alive<k>) { work() # (&h.deref()) }).or_abort();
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

From this it follows that a checked program has no race, for every type and every library, since no other kind of
claim exists.

An atomic step moves claims. When a thread unlocks, the claim to the value goes *with* the write, and the thread that reads that write gets it. The proof of a step says
what goes and what comes, and asks for an order that is strong enough:

```proverb-loose
self.state.swap(0, Release)      // gives the value's claim up: fine
self.state.swap(0, Relaxed)      // error in the lock's own proof: nothing carries the claim over
```

Whoever writes a lock-free structure proves this once. Whoever uses it sees no proofs. For an
`Atomic<u64>` on its own there is nothing to move, and every order is accepted.

### Locks

```proverb-loose
using queue.lock() as mut q {
    q.push(job).or_abort();
    inbox.recv();             // error: the block holds `Suspend`, so nothing in it can wait
}
```

`lock()` borrows `&mut Suspend` for the block. That is the whole mechanism, and the language knows nothing of it. A thread in such a block
never waits, so it can't be part of a circle.

To hold two locks:

1. `using (&a, &b).lock() as (mut x, mut y)` takes both at once, given a proof that they are different ones.
2. `user.lock_in<Users>()` takes a lock inside the block of another, if the outer type owns the inner one. The compiler
   knows that from the types.
3. If neither owns the other, a field `order: MayLock<Log>` in the outer type states the order. Two types that state opposite
   orders are an error.

```proverb-loose
using users.lock() as mut u {
    let user = u.find(id);                                   // an `&Arc<Mutex<User>>`
    using user.lock_in<Users>() as mut x { x.visits += 1; }
}
```

A library that locks inside can offer a second function for callers that hold a lock, `log_in<O: Above<Lines>>(..)`.

For the rest there is `acquire()`, which gives a guard that must be released, may be kept over a wait, and needs `&Deadlock`.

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

Callbacks need one word more. A lock may hold a list of hidden closures only if their type says what they may own: `F: Handler + Keeps<()>`.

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
code runs before `main`. Using one needs `&Globals`. `static mut` stays as RFC 0128 has it, and its `acquire` becomes an atomic step.

### Asm

An atomic instruction promises what one call of std promises, on every CPU. So asm, ordinary code and C can use one lock together. That needs all
compilers to choose matching instructions. This is what Clang emits. GCC on x86-64 and Cranelift on x86-64 and aarch64 match it:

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
| `types.borrow.still` | `litmus-packages/threads/shared-counter.accept.json`, `litmus-packages/threads/write-through-a-shared-loan.reject.json` |
| `mach.thread` | `litmus-packages/threads/spawn-and-join.accept.json`, `litmus-packages/threads/write-from-two-threads.reject.json` |
| `mach.race` | `litmus-packages/threads/lent-to-a-thread.accept.json`, `litmus-packages/threads/write-from-two-threads.reject.json` |
| `corp.apart` | `litmus-packages/threads/lent-to-a-thread.accept.json`, `litmus-packages/threads/write-from-two-threads.reject.json` |
| `mach.atomic` | `litmus-packages/threads/load-with-release.reject.json`, `litmus-packages/threads/shared-counter.accept.json` |
| `mach.atomic.step` | `litmus-packages/threads/lock-block.accept.json` |
| `mach.atomic.size` | `litmus-packages/threads/asm-half-of-an-atomic.reject.json`, `litmus-packages/threads/plain-access-to-an-atomic.accept.json` |
| `types.class.send` | `litmus-packages/threads/counted-without-atomics.reject.json`, `litmus-packages/threads/spawn-and-join.accept.json` |
| `thread.start` | `litmus-packages/threads/current-of-the-new-thread.accept.json`, `litmus-packages/threads/current-of-the-starter.reject.json`, `litmus-packages/threads/job-asks-for-a-root.reject.json`, `litmus-packages/threads/job-owns-a-duplicate.accept.json`, `litmus-packages/threads/scoped-job-in-a-plain-spawn.reject.json`, `litmus-packages/threads/spawn-and-join.accept.json`, `litmus-packages/threads/start-fails.accept.json` |
| `thread.current` | `litmus-packages/threads/current-by-value.reject.json`, `litmus-packages/threads/current-of-the-new-thread.accept.json`, `litmus-packages/threads/current-of-the-starter.reject.json` |
| `thread.join` | `litmus-packages/threads/forgotten-join.reject.json`, `litmus-packages/threads/spawn-and-join.accept.json` |
| `thread.scoped` | `litmus-packages/threads/lent-to-a-thread.accept.json`, `litmus-packages/threads/scoped-thread-leaves-its-block.reject.json` |
| `perm.root.spawn` | `litmus-packages/threads/spawn-and-join.accept.json`, `litmus-packages/threads/spawn-without-the-right.reject.json` |
| `perm.root.deadlock` | `litmus-packages/threads/guard-without-deadlock.reject.json`, `litmus-packages/threads/guard.accept.json` |
| `perm.root.duplicate` | `litmus-packages/threads/duplicate-of-a-shared-loan.reject.json`, `litmus-packages/threads/job-owns-a-duplicate.accept.json` |
| `static.shared` | `litmus-packages/threads/static-atomic.accept.json`, `litmus-packages/threads/static-lock-around-a-vec.accept.json`, `litmus-packages/threads/static-plain-handle.reject.json` |
| `static.shared.globals` | `litmus-packages/threads/static-atomic-unmarked.reject.json`, `litmus-packages/threads/static-atomic.accept.json` |
| `static.shared.class` | `litmus-packages/threads/static-holds-a-thread.reject.json`, `litmus-packages/threads/static-lock-around-a-vec.accept.json` |
| `static.mut.shared` | `litmus-packages/threads/static-mut-from-two-threads.accept.json`, `litmus-packages/threads/static-mut-held-elsewhere.reject.json` |
| `static.lazy` | `litmus-packages/threads/lazy-without-suspend.reject.json`, `litmus-packages/threads/lazy.accept.json` |
| `static.thread` | `litmus-packages/threads/thread-local-without-current.reject.json`, `litmus-packages/threads/thread-local.accept.json` |
| `types.owner` | `litmus-packages/threads/links-that-cannot-close.accept.json`, `litmus-packages/threads/node-owns-itself.reject.json` |
| `types.owner.circle` | `litmus-packages/threads/circle-through-a-parameter.reject.json`, `litmus-packages/threads/circle-through-once.reject.json`, `litmus-packages/threads/links-that-cannot-close.accept.json`, `litmus-packages/threads/node-owns-itself.reject.json`, `litmus-packages/threads/orders-both-ways.reject.json` |
| `types.owner.hidden` | `litmus-packages/threads/callback-in-a-lock.reject.json`, `litmus-packages/threads/callback-keeps-more.reject.json`, `litmus-packages/threads/callback-that-says-what-it-keeps.accept.json` |
| `std.lock.block` | `litmus-packages/threads/lock-block.accept.json`, `litmus-packages/threads/lock-in-a-lock-block.reject.json`, `litmus-packages/threads/lock-in-a-try-lock-block.reject.json`, `litmus-packages/threads/wait-in-a-lock-block.reject.json` |
| `std.lock.guard` | `litmus-packages/threads/guard-not-released.reject.json`, `litmus-packages/threads/guard-without-deadlock.reject.json`, `litmus-packages/threads/guard.accept.json` |
| `std.lock.order` | `litmus-packages/threads/inner-lock-first.reject.json`, `litmus-packages/threads/inner-lock-of-the-owner.accept.json`, `litmus-packages/threads/links-of-one-type.reject.json`, `litmus-packages/threads/order-that-a-field-states.accept.json`, `litmus-packages/threads/orders-both-ways.reject.json`, `litmus-packages/threads/two-locks-in-one-step.accept.json`, `litmus-packages/threads/two-locks-that-may-be-one.reject.json` |
| `asm.instr.atomic` | `litmus-packages/threads/asm-exchange.accept.json`, `litmus-packages/threads/asm-exclusive-pair.reject.json`, `litmus-packages/threads/asm-half-of-an-atomic.reject.json` |

`mach.thread`, `mach.race`, `corp.apart`, `mach.atomic.step` and `mach.atomic.size` are about the machine model and the proofs of a Corp. The programs
above reach only a part of them. What refuses a step with too weak an order is the proof of the Corp that makes it, so that example is a program
in Core's own form, and comes with the Lean model.

## Evidence

Nothing here is built. On 2026-12-25 and 26 I ran programs on today's compiler in which small stand-ins, trusted and without real threads,
take the place of std's types. They test whether the types and permissions refuse what they should:

| What | Result |
|---|---|
| a lock block that holds `Suspend` | a wait, a second lock, and a function that locks inside are refused, P0224 |
| `duplicate`, and `Thread`/`ScopedThread` handles | run; a forgotten join is P0311 |
| `lock_in` and `MayLock`, with the order written by hand as trait implementations | run; a wrong or missing order is refused, P0224 and P0225 |
| a `Vec` freed by its owner's `drop` | runs with the default allocator, refused with another |

Not tried: the check for circles, `Send` and the shared statics, which need the compiler, and every proof about atomic steps.

For atomic steps there is a Lean spike (PR 260). It proves that threads whose claims fit together have no race. Of the hardware this
assumes only that no two accesses each happen before the other, so it covers C++20 and `mach.thread`. It proves a lock, reference counts, a
stack without locks, and two ways to free memory that others may still read. Those last three also use facts about the order of reads and writes
that C++20 states less strictly, and the proofs have to be looked at again for `mach.thread`. The spike
is a model on its own, and isn't connected to Core.

I also counted in the source of 111 popular Rust crates, by names, so roughly:

- 25 groups of about 19,000 types would be refused by `types.owner.circle` as the RFC first had it, which was stricter. About half are a pointer
  back to an owner, and become a `Weak`.
- Of 1,742 lock guards kept in a variable, 282 have a wait or a second lock directly after them.
- In 196 places a second lock is taken while one is held. In 59 it is found through the first.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | The class `Send`, on by default, with `?Send` on parameters. An interface shows whether a type has it only through its fields' types, so a private field that lacks it has to be named there. The check for circles runs once for each declaration and each set of type arguments. |
| Contracts, logic and proofs | A load gives what was read, and no fact about what the place holds later. Proofs of steps can use release and acquire. An algorithm that needs the one order of all `SeqCst` steps, as hazard pointers do, needs `trusted` until there is a rule for it. The spike has one for fences. |
| Ownership and permissions | Two new roots, `Spawn` and `Deadlock`. Roots have `duplicate`. `Locked<A>` and `Current<t>` are only ever lent. |
| Erasure and runtime behavior | A lock or an atomic is one pointer. Orders, `OneThread`, `MayLock` and all permissions have no bytes. `static mut` pays one atomic swap for `acquire`. |
| Modules, compilation and caching | `Send` and "leads to" are worked out from declarations alone and cached with them. No body is looked at. |
| C interoperability | Exported functions may be called on any thread that C starts, and may take a root by value. C may use the same atomics, since the orders are C's. |
| Diagnostics | An error for a type without `Send` names the path to its `OneThread`. One for a circle prints the path. One for a wait in a lock block names the lock. |
| Trust model and Lean model | See below. |

New trust, each with a contract in the source:

- `foundation::atomic`: that the backend compiles each step to an instruction with its order.
- `mach.thread`: that LLVM, Cranelift and the C compilers keep C++20's meaning for the plain and atomic accesses that we give them.
- `std::thread`: that the operating system starts a thread once, that `join` returns after it ended, and that each thread gets a `Current` of its own.
- `std::sync`: that the operating system's wait and wake do what they say. The locks themselves are proved.

The Lean model gets threads, the condition `corp.apart`, and the theorem that a checked program has no race, before the
compiler is changed.

## Alternatives

- **Locks and atomics that change behind `&`, as in Rust.** Saves an allocation for each. Then `&x` promises nothing about `x`
  unless one knows its type, `Sync` is needed, and the compiler can't rely on `&` for its optimizations.
- **Only `SeqCst` at first.** Simpler proofs. Everyone who writes a counter would pay for it on Arm and RISC-V.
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
[issue](../../issues/threads-and-shared-memory.md) lists them, with four points that came up only while the rules were written.

Left for later, and refused until then: `ldxr`/`stxr` pairs, atomic accesses to parts of a location, ranks for locks of one type, and
proofs that use the order of all `SeqCst` steps. `Vec` in a static waits for RFC 0049, and `Lazy` for traits on
structs with a function pointer.

The build, each step with its Lean part first:

1. Threads, races and `corp.apart` in the model, with the Heap's proof of it.
2. `Send`, and the check for circles.
3. `foundation::atomic` with `Atomic<T>` and `Arc<T>` on it, and the backends' orders.
4. `spawn`, `join` and the roots.
5. `Mutex`, `lock_in` and the check of `MayLock`.
6. Shared statics, `Once`, `Lazy` and `ThreadLocal`.
7. Atomic instructions in asm.

Steps 2 and 3 are measured for compile time on std and the LevelDB port. Each lock and counter of std is also run
under many random schedules on x86-64 and aarch64.
