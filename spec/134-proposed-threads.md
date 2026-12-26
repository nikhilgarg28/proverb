# 134. Threads and shared memory

[RFC 0134](../design/rfcs/0134-threads-and-shared-memory.md) proposes these rules, and
none is implemented. They use `Current<t>`, `ThreadId` and the class `Send` of
[RFC 0115](115-proposed-foreign-boundary.md), closures that list their permissions
(chapter 133), lifetimes made by `using` (chapter 145) and the permission `Suspend` of
chapter 150. The table at the end names the rules that change.

## What a borrow promises

r[types.borrow.still]
While a place is held with `&`, no thread changes a byte or a logical part of the value
in it. No type is an exception, and no declaration makes one. Something that changes
while it is shared lies behind a pointer in the shared value, which itself stays the same.
So `Atomic<T>`, `Mutex<T>` and `Arc<T>` are handles: each is a pointer with a right to
use what it leads to, and a copy of its bytes would be the same handle.

## Steps of several threads

r[mach.thread]
A program runs on one or more threads that share the memory of chapter 82. Each
operation there is a step of one thread. Its accesses are *plain*. An *atomic* step
(`mach.atomic`) is indivisible. Which value an access reads, and which accesses *happen
before* which, is what C++20 says of a program with the same accesses, where a plain
access is a non-atomic one. A value never comes from a cycle of reads and writes that
justify each other. Starting a thread happens before its first step, and its last step
happens before the return of its join.

r[mach.race]
Two accesses *conflict* when they are of different threads, reach a common byte, at least
one of them writes, and they are not two atomic accesses of the same bytes. An execution
faults when two conflicting accesses happen and neither happens before the other. This
adds to the faults of `mach.model`, so a checked program never has a race, provided the
contracts of its trusted declarations are true.

r[corp.apart]
A Corp says which accesses each stake allows: `allows(x, l, a)` holds when the stake `x`
allows the access `a`, a plain read, a plain write or an atomic step, at the location `l`.
An implementation proves that two stakes which are valid together never allow two
conflicting accesses, and that `reads`, `writes` and `stores` (`corp.trait`) hold only for
accesses that the stake allows. Nothing else is asked of a Corp for its claims to be used
on several threads, and every claim may move to another thread.

r[mach.atomic]
`foundation::atomic` declares one trusted function for each atomic step: `load`, `store`,
`swap`, `compare_exchange`, `fetch_add`, `fetch_sub`, `fetch_and`, `fetch_or`, `fetch_xor`,
`fetch_min` and `fetch_max` at a location, and `fence`. A step is on an integer, a `bool`
or a `Ptr<T>`, and exists for a type only on a target that has such a step for its size.
Naming one that the target lacks is an error at the call. `fetch_add` and `fetch_sub` wrap.

Each takes its order as an argument of a type that has no bytes. `Relaxed`, `Acquire`,
`Release`, `AcqRel` and `SeqCst` are the orders of C++20. The traits `LoadOrder`,
`StoreOrder` and `StepOrder` say which a function takes, so `load(Release)` is an error in
the types of the call. `SeqCst` is an order like the others, and no operation has a default.

r[mach.atomic.step]
An atomic step at a location of the Corp `K` takes a claim to a stake `x` in `K`'s books
and leaves a claim to a stake `y`. The caller proves, for every value that the location may
hold, that the step turns each memory that the books accept with `x` and some rest into one
that they accept with `y` and the same rest. Then

- what `x` had and `y` has not is *given up*. It is with the value that the step writes. The
  step has to be a release: `Release`, `AcqRel` or `SeqCst`, or a `Relaxed` one after such a
  `fence` of the same thread;
- what `y` has and `x` had not is *received*. It was with the value that the step reads. The
  step has to be an acquire: `Acquire`, `AcqRel` or `SeqCst`, or a `Relaxed` one, where what
  is received can be used only after such a `fence`;
- a step that only loads receives nothing but what may be had more than once, which is the
  part of a stake that is equal to itself joined with itself.

A step for which this does not hold with the order it names has no proof, so a protocol
with too weak an order is refused where it is written, and its users see nothing of it.

r[mach.atomic.size]
Two atomic accesses that overlap and are not of the same bytes conflict. A location may be
used with plain accesses at one time and atomic ones at another: `corp.apart` asks only that
no two claims allow both at once.

## Starting and joining

r[thread.start]
`std::thread::spawn(job)` starts a thread that runs `job` and gives a `Thread<R>`, where `R`
is the job's result. It needs `&Spawn`. If the system cannot start one, it gives `Err(job)`,
and nothing the job holds is lost.

```proverb
fn count(doc: Doc) -> Result<Thread<usize>, Doc> needs(&Spawn, heap: &mut Heap) {
    let own = heap.duplicate();
    spawn([doc, own] || index(&doc) # (&own))
}
```

The type of the job

- has `Send`;
- names no lifetime: it is `Closed`, and so is `R`. Without this a handle of a lent thread
  could leave its block inside a job;
- lists in its `needs` nothing but `&Current<t>` for a `t` that it does not choose, and
  `&mut Suspend`. Every other permission that it uses it owns, as it owns its other captures.

So a thread can do no more than the function that started it could.

r[thread.current]
Each thread has a `Current<t>` for a `t` of its own (`foreign.thread.current`), which is lent
to its job. `R` does not mention `t`. The entry of `Suspend` is `perm.suspend`'s.

r[thread.join]
A `Thread<R>` is linear. `join(self) -> R needs(&mut Suspend)` waits until the thread has
ended and gives its result, and any thread may call it. There is no `detach`. `abort` on any
thread ends the process (`ops.abort`), with no destructor run on any thread, so `join` has no
error to report, and a lock is never found held by a thread that is gone.

r[thread.scoped]
`spawn_scoped(job)` starts a thread whose job may use what is lent for a lifetime `k`: its
`needs` may also list `&Alive<k>`. It needs `&Alive<k>` itself and gives a
`ScopedThread<k, R>`, which is linear and names `k`. The block that made `k` cannot end while
such a value exists, since every use of it, `join` included, needs `&Alive<k>`, and a value
whose type names `k` cannot leave the block.

```proverb
fn index_both(a: &Doc, b: &Doc) -> (usize, usize) needs(&Spawn, &mut Suspend, &Heap, &Abort) {
    using<k> (&a, &heap).lend() as (d, h) {
        let t = spawn_scoped([d, h] || needs(&Alive<k>) { index(&d.deref()) # (&h.deref()) })
            .or_abort();
        let n = index(&b);
        (n, t.join())
    }
}
```

## Permissions of a program

r[perm.root.spawn]
`Spawn` is a root permission (`perm.root`). Holding it authorizes starting threads. It
replaces the name `Threads` that RFC 0019 reserves.

r[perm.root.deadlock]
`Deadlock` is a root permission. Holding it authorizes waiting for something that may in turn
wait for the holder: taking a lock while another is held in an order that is not proved
(`std.lock.order`), and the wait below all others (`suspend.primitive`, chapter 150).

r[perm.root.duplicate]
Every root permission but those that name one thread or one task has the method
`duplicate(&mut self) -> Self`, which gives a second one. No root is `Copy`. A contract cannot
rely on there being only one: the memory rights that a root helps to obtain are separate
values, and none of them can be duplicated.

## Values that several threads reach

r[static.shared]
A static may have a type that implements `std::thread::Shared`, and its initial value is then
that of `Shared::Start`, a type with a constant for each value that the static may start with:

```proverb
trait Shared {
    type Start;                    // what is written after `=`
    // the static is a handle to storage that starts as `Start` says
}

static NEXT: Atomic<u64> = 0;
static LOG: Mutex<Log> = Log { lines: 0 };
static CONFIG: Once<Config> = Unset;
static STATS: Stats = Stats { hits: 0, misses: 0 };     // each field is an `Atomic<u64>`
```

The storage exists for the whole run, at one address, and nothing is allocated. `NAME` is the
handle. It never changes, so `types.borrow.still` holds of it. A struct, a tuple or an array
whose parts are `Shared` is, and its `Start` has the parts' `Start`s. No code runs before
`main` or at exit.

r[static.shared.globals]
Code that names a static of such a type needs `&Globals`, as `acquire` of a `static mut` does.
A function that is given the handle, as with `add_line(&LOG)`, needs no root for that.

r[static.shared.class]
What a shared static, a `static mut` or a `ThreadLocal` holds has a type that may be dropped
with no permission but those that `Shared` names. It is never dropped at exit. A linear type is
refused.

r[static.mut.shared]
`static mut NAME: T = e;` is a static of the type `StaticMut<T>`. `acquire` is an atomic step
that gives the right to the storage to one caller at a time, on whatever thread, and `None` to
the others; `release` gives it back.

r[static.lazy]
`Lazy<T>` starts as a function without parameters and holds its result. The first use runs it.
Other threads that use the value meanwhile wait. A use from inside that function is an abort,
so a use needs `&mut Suspend` and `&Abort` beside what the function needs. `Once<T>` starts as
`Unset`, is set at most once with `set(v) -> Result<(), T>`, and gives `Option<&T>`.

r[static.thread]
`ThreadLocal<T>` is a static with one value for each thread. A thread's value starts as written,
at the thread's first use of it, also on a thread that C started. `acquire` needs `&Globals` and
`&Current<t>`. It gives the value to the caller, or `None` if this thread has it out already.
`release` gives it back. No step of either is atomic. When the thread ends, its value is dropped,
with no permission, so a `T` whose `drop` needs one is refused.

## What shared values may hold

r[types.owner]
A type *leads to* every type of a part of it, which is a field, a payload, a component or an
element, and to every type that a permission in it names as the type of a stored value. A
permission that owns none of what it names, which `corp.owns` can say of each of its stakes, is
left out: `Weak<T>` and `Sender<T>` lead to nothing. A permission over a stored value is

- *shared* unless its declaration proves that no other one owns that value at the same time;
- *open* unless its declaration proves that nobody changes the value while it is lent with `&`.

`Box<T>` and `Vec<T>` are neither, `Arc<T>` is shared, `Mutex<T>` is open, and `Receiver<T>` is
both.

r[types.owner.circle]
A struct or an enum may not lead back to itself by a way on which a permission is shared and a
permission is open, the same one or two. It is an error at the declaration. A type parameter leads
to nothing there. The declaration of a type that is put for it is checked in turn, with the whole
type in which it stands.

```proverb
struct Node { next: Option<Arc<Mutex<Node>>> }      // error: a node could own itself
struct List { next: Option<Arc<List>> }             // nothing in it can change
struct Chain { next: Option<Mutex<Chain>> }         // each link has one owner
enum Msg { Subscribe(Sender<Msg>) }                 // a sender owns no queue
struct Child { parent: Weak<Mutex<Parent>> }        // nor does a `Weak` own a parent
```

So a value that must not be lost is never lost in a circle, and a store into a shared place needs no
proof of it (`corp.owns`).

r[types.owner.hidden]
A hidden type of a trait value, and a closure in one, leads to every type, unless its bounds include
`Owns<S>`. With `Owns<S>` it leads to no shared or open permission over a type other than those that
`S` lists, `()` for none, and to what those lead to. A type that is made into such a trait value is
checked against it. A permission that is open may not be over a type that leads to every type.

## Locks

r[std.lock.block]
`m.lock()` is a scope for a `using` block. Entering it takes the lock, waiting if it has to,
and gives the value as a place. Every exit from the block releases the lock. The scope holds the
`&mut Suspend` that it needs until the block ends, so no call in the block can wait or take
another lock, except as `std.lock.order` says.

```proverb
fn push(queue: &Mutex<Vec<Job>>, job: Job, limit: usize) -> bool needs(&mut Suspend, &mut Malloc) {
    using queue.lock() as mut q {
        if q.len() >= limit { return false; }
        q.push(job).or_abort();
        true
    }
}
```

r[std.lock.guard]
`m.acquire()` gives a `Guard<k, T>` for a lock that is lent for `k`. It is linear, gives the value with
`get` and `get_mut`, and is ended by `release(self)`. `try_acquire` gives an `Option` and does not wait.
A guard may be kept while its holder waits, so `acquire` needs `&Deadlock` with `&mut Suspend`.

r[std.lock.order]
Inside a lock block on a `Mutex<A>` the permission `Holding<A>` stands in for the `Suspend` that the block
holds. `n.lock_in<A>()`, for a `Mutex<B>`, takes the second lock with it if `A` *comes before* `B`: `A` leads
to `B` through an open permission, or a field of `A` or of a type that it leads to is a `MayLock<B>`, or there is
a type `C` between them. `MayLock<B>` has no bytes. It counts in `types.owner.circle` as an owner of `B`
that is shared and open, so no type comes before itself. The inner block gives `Holding<B>`.

`(&a, &b).lock()` takes two locks as one step, in an order that all programs share, given a proof that they
are different, which `a.same(&b)` can give. A function that takes a lock inside the block of another
function's lock says so with `needs(&mut Holding<A>)`, or with a type parameter `A: Above<B>`.

A program in which no thread has `Deadlock` has no circle of threads that wait for each other's locks.

## Atomic instructions in asm

r[asm.instr.atomic]
An instruction that reads or writes memory atomically has the contract of one function of
`foundation::atomic`, its order included, and takes the same claim. Where an instruction set makes
one ordering stronger than its name says, the contract does not. `pause`-like hints have no contract.
Pairs such as `ldxr` and `stxr`, stores that bypass the cache, and atomic accesses to parts of a location
have no declaration.

## Existing rules this chapter would revise

| Rule | Revision |
|---|---|
| `mach.model` | "Memory is sequential: one thread, no atomics" goes; `mach.thread` and `mach.race` say what holds instead |
| `corp.trait` | an implementation also proves `corp.apart` |
| `corp.owns` | a store into a place that others own is allowed where the stored type does not lead back (`types.owner.circle`) |
| `perm.root` | the table gains `Spawn` and `Deadlock`; a root has `duplicate` |
| `static.class`, `static.mut`, `static.mut.acquire` | as `static.shared.class` and `static.mut.shared` say |
| `fn.entry.roots` | `main` may list `&mut Suspend`; a defined `extern fn` may take a root by value, a new one at each call |
| `foreign.thread`, `foreign.thread.current` | Proverb code starts threads, and `thread.current` is one more way for a `Current` to exist |
| chapter 12 | threads, `Mutex`, atomics and reference counting leave the list of what is deferred |
