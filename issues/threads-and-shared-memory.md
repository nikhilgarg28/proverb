# How do threads share memory?

- **Kind:** decision
- **Status:** open
- **Blocks:** threads, atomics, locks, shared globals, and atomic instructions in asm code
- **Rules:** `types.borrow.still`, `types.class.send`, `thread.start`, `fn.closure.generics`, `thread.current`, `thread.join`, `perm.root.duplicate`, `static.shared`, `types.owner.circle`, `std.lock.block`, `std.lock.order`, `asm.instr.atomic`

## Question

Is [RFC 0134](../design/rfcs/0134-threads-and-shared-memory.md) accepted, with chapter 134 and the
examples in `litmus-packages/threads/`? It settles the native threads of [threads.md](threads.md).

## Log

### 2026-12-25 and 26, answered by the owner one at a time

1. `&x` always means that `x` doesn't change. A lock or an atomic in a struct is a handle to a block of its own.
2. All orders from the start. One that is too weak is a compile error where the structure is written.
3. `Send` is on by default, and there is no `Sync`.
4. `Current<t>` is the right to do what has to happen on thread `t`.
5. A thread must be joined. There is no `detach`.
6. An abort on any thread ends the process.
7. A thread has the permissions that its job owns, each made by `duplicate`, or lent until the join. `Abort`, `Heap` and the others
   aren't `Copy`; RFC 0137, which made them so, was withdrawn.
8. The right to start a thread is `Spawn`.
9. `Thread<R>` and `ScopedThread<k, R>` are two types with two functions, and `spawn` is no special function.
10. A lock is taken by a `using` block, or by `acquire` and `release`.
11. Nothing in the block can wait. What may wait with a lock held needs `&Deadlock`.
12. Lock order: both at once, an inner lock of the outer type, or a field `MayLock<B>`. Ranks may be added later.
13. No type owns itself through a shared handle to something that changes. Hidden types say what they keep, with `Keeps<..>`.
14. Globals may be atomics, locks, `Once`, `Lazy`, structs of these, and `ThreadLocal<T>`.
15. An atomic instruction in asm promises what one call of std does.
16. A closure may name the generic parameters of the method that it implements, `spawn([n]<t> || draw<t>(n))`, as C++20 writes it. The first
    proposal was `|<t>|`. Without captures it is `[]<t> || ..`, because `<t> ..` begins as `<T as Trait>::f` does.

### 2026-12-26, found while the rules were written and reviewed

The owner hasn't seen these before the pull request, except for 3:

1. `try_lock` keeps its caller from waiting too, and `try_acquire` needs `&Deadlock`. Otherwise two threads that each
   got one lock without waiting could wait for the other's.
2. `lock_in` is refused where the inner type leads back to the outer one, as in a list whose links each hold a lock.
   Two threads could otherwise take two such locks in opposite order.
3. The check for circles needs a handle that is shared and one that is open to change, so a chain of locks with one
   owner each is accepted. The two may be in different fields.
4. `Send` and `Current<t>` are defined in this RFC. RFC 0115 has them too and will refer to these.
5. `Send` looks through pointers, so a `Box<Rc<T>>` lacks it. Generic code says `T: ?Send` to take such a type, and std does so
   wherever nothing goes to another thread.
6. Taking two locks at once gives the first one back before it waits for the second. A thread that did not could be part of a
   circle with one that uses `lock_in`.
7. A hidden type keeps nothing shared unless its bound says `Keeps<S>`. The answer had it the other way round, with
   `Keeps<()>` for "nothing", and then every ordinary callback would have needed the word.
8. Inside a lock block the name is a `RefMut`. `q.push(x)` and `q.field = x` are as shown to the owner, and replacing the whole value is `q.* = x`.
9. The function of a `Lazy` has no `needs`. With `&Globals` it could wait for itself.
10. No static holds a root permission, or something that belongs to one thread.
11. A `ScopedThread` lacks `Send`. Otherwise a thread could be given its own handle, and the block could end while it still uses the loan.
12. The job of `spawn_scoped<k>` names `k` and no other key. The block of another one may end first.
13. A wait for an inner lock, by `lock_in`, stops the whole thread, also in a fiber. Otherwise two fibers of two threads could wait for each other.
14. A permission that a library makes counts as owning anything, and lacks `Send`, unless it says which types it is over (`Over`).
15. `Arc`, `Mutex`, `Atomic` and channels take their memory from `Malloc`, and their types name no allocator, unlike `Vec` and `Box`.
16. The proof of an atomic step holds for every value that the step may find. A lock that rests on the one order of all `SeqCst` steps has no proof
    and is `trusted`.
17. `ThreadLocal::release` takes only the cell that `acquire` of the same static gave.
18. What an atomic step sends always needs a release, and what it takes an acquire, unless it tells the thread nothing that it didn't know.
    An earlier text let through what "adds no access" without an order. A proof could then exclude a value that the machine still returns.
19. Where something of value lies with an atomic, a right to get at it is left with somebody. Otherwise a value could be lost by one store.
20. A permission counts as over what it can take from an atomic's place too, not only over what it owns. Otherwise a home-made slot could
    pass an `Rc` between threads.
21. A thread's or fiber's handle counts as shared and open, so the result of a thread can't hold the thread's own handle.
22. No static reaches a root, not even through a `Weak`.

### 2026-12-26, from a second reader's review of the pull request

The owner hasn't seen these before:

23. `MayLock<B>` states an order of locks and no ownership, so the check for circles leaves it out. It speaks for the
    type that has it and not for one that contains that type.
24. The order of locks is worked out from private fields too, like `Send`. A change of one can break a user's `lock_in`
    at compile time. A type that promises an order writes `MayLock` even where it owns the other type.
25. `Global` has a second type, `State`, for what a lock or a `Once` needs beside its starting value. It starts as zero
    bytes. A shared static can only be lent with `&`.
26. The counts of `Arc`, `Weak` and channels can't overflow, since each handle takes the bytes of an address. No code
    tests for it, and std has it as a trusted claim.
27. `Weak::upgrade` is an acquire. A load may see an older write, and the proof covers its deposit. A deposit that a
    `store` covers stays in the books.
28. Nobody stays asleep in a `lock_when` while the lock is free and the condition holds.
29. Two threads may have each other's handles, and then neither is ever joined. The earlier text said that only a thread
    with its own handle could be left when `main` returns.

### 2026-12-26, from the second reader's second look

The owner hasn't seen these before. 32 and 33 replace a part of 25 to 27:

30. A step that only loads may assume of an old write's deposit only what can be copied, and not that the whole deposit is still there.
31. A dropped `Arc`, `Mutex` or `Receiver` drops its value only where that value's `drop` gives nothing. Otherwise the handle is linear.
32. `Arc`, `Weak` and `Sender` test their count whenever it is raised, and the process ends at half of what it can hold, or more.
33. `Global` names its whole storage, `Storage`, and not only a second part of it. An array or a struct of handles has the storage of each part in its place.

### 2026-12-26, accepted

The owner accepted RFC 0134 (08:30 UTC, [decision](../design/decisions/rfc-0134-accepted.md)). The issue stays open until it is built.
