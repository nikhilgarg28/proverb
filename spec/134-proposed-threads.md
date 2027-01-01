# 134. Threads and shared memory

These rules are from [RFC 0134](../design/rfcs/0134-threads-and-shared-memory.md), which the owner
accepted on 2026-12-26. What `mach.atomic.step` says of a step that takes something without an
acquire, and which accesses `corp.apart` compares and asks for, is from [RFC 0160](../design/rfcs/0160-relaxed-steps-that-take.md),
and that no step sees a later write is from [RFC 0163](../design/rfcs/0163-relaxed-loads-see-no-later-write.md). What
a claim to memory says of threads and owners (`corp.send`, `types.owner`) is from [RFC
0193](../design/rfcs/0193-what-a-claim-says-of-its-types.md). Only a part is implemented yet. They use closures that list their permissions ([chapter
133](133-proposed-closure-needs.md)), lifetimes made by `using` ([chapter
145](145-proposed-block-lifetimes.md)) and the permission `Suspend` of [chapter
150](150-proposed-waiting-and-fibers.md). The table at the end names the rules that change.

## What a borrow promises

r[types.borrow.still]
While a place is held with `&`, no thread changes a byte or a logical part of the value in it,
except for the bytes of a cell (`cell.primitive`), which are used only with a right to it
(`cell.right`). No other type is an exception, and no declaration makes one. Anything else that
changes while it is shared lies behind a pointer in the shared value, which itself stays the same. So `Atomic<T>`, `Mutex<T>` and
`Arc<T>` are handles: each is a pointer with a right to use what it leads to, and a copy of its
bytes would be the same handle.

## Steps of several threads

r[mach.thread]
A program runs on one or more threads that share the memory of chapter 82. Each operation there is
a step of one thread. Its accesses are *plain*. An *atomic* step (`mach.atomic`) is indivisible.
Which value an access reads, and which accesses *happen before* which, is what C++20 says of a
program with the same accesses, where a plain access is a non-atomic one. Beyond C++20, no step sees
a write that comes later: the order that has each access before those it happens before, and each
write before the steps that read from it, has no cycle, whatever orders the steps name. Starting a
thread happens before its first step, and its last step happens before the return of its join.

r[mach.race]
Two accesses *conflict* when they are of different threads, reach a common byte, at least one of
them writes, and they are not two atomic accesses of the same bytes. The birth and the retire of a
block count as plain writes of all its bytes. An execution faults when two conflicting accesses
happen and neither happens before the other. This adds to the faults of `mach.model`, so a checked
program never has a race, provided the contracts of its trusted declarations are true.

r[corp.apart]
A Corp says which accesses each stake allows: `allows(x, l, a)` holds when the stake `x` allows
the access `a`, a plain read, a plain write or an atomic step, at the location `l`. An access
through a claim needs this at each byte it reaches, besides `reads`, `writes` or `stores`
(`corp.trait`). Those speak only of the books, and a write of the value that is already there
leaves the books as they are. An implementation proves that a stake allows accesses only in blocks
of its own Corp that are born and not retired, and that the stake which a birth gives, and which a
retire takes back, allows a plain write of every byte of the block. It also states the type
`Corp::Reach`, which every claim to memory of the Corp has as a part:

- With `Reach = ()` it proves that two stakes which the books accept together, with some rest,
  never allow two conflicting accesses. Its claims may then move to
  another thread, as far as `corp.send` allows.
- With `Reach = OneThread` (`types.class.send`) it proves nothing about threads. Its claims lack
  `Send`, so all that come from one birth stay with code that runs one step after another, on one
  thread or in fibers that move together. `Rc<T>`, `LocalMutex<T>` and `ThreadLocal<T>` are made
  this way.

r[mach.atomic]
`foundation::atomic` declares one trusted function for each atomic step: `load`, `store`, `swap`,
`compare_exchange`, `fetch_add`, `fetch_sub`, `fetch_and`, `fetch_or`, `fetch_xor`, `fetch_min`
and `fetch_max` at a location, and `fence`. A step is on an integer, a `bool` or a `Ptr<T>`, and
exists for a type only on a target that has such a step for its size. Naming one that the target
lacks is an error at the call. `fetch_add` and `fetch_sub` wrap.

Each takes its order as an argument of a type that has no bytes. `Relaxed`, `Acquire`, `Release`,
`AcqRel` and `SeqCst` are the orders of C++20. The traits `LoadOrder`, `StoreOrder` and
`StepOrder` say which a function takes, so `load(Release)` is an error in the types of the call.
`compare_exchange` takes a second one, a `LoadOrder`, for the case that the place holds another
value than the expected one, where it only loads. `SeqCst` is an order like the others, and no
operation has a default.

r[mach.atomic.step]
A Corp says what may lie with a value at a location that atomic steps use: `brings(l, v, d)` holds
when the stake `d` may lie with the value `v` at `l`. Every atomic write leaves such a stake
there, its *deposit*, which no thread has until a step takes it. The books say nothing of the
value at such a location, because a thread learns it only by a step of its own.

Where a deposit at `l` owns something (`corp.owns`), an implementation proves that whenever it lies
there, another stake in the books owns `l`, and that no deposit anywhere owns `l`. So nobody can give up the last right to a
place in the same step that leaves something of value there.

An atomic step at `l` uses a claim to a stake `x` that allows it. The claim is given to the step,
or only lent to it with `&`. The caller proves what follows for every value `v` of the location's
type and every deposit `d` with `brings(l, v, d)` that *fits* `x`. It may assume nothing else of
the value there, and nothing of the value at another such location. `d` is the deposit of the
write whose value the step sees.

- For a step that writes, `d` fits when the books accept it together with `x`, with some rest.
- For a step that only loads, such as a `compare_exchange` that fails, `d` fits when its *copyable
  part* and `x` are accepted that way. This is the part of `d` that is equal to itself joined with
  itself. The step may see an older write than the last one, whose deposit has been taken since,
  or a value that has come back to a place that held it before. What was copyable in the books
  stays valid beside them, since every exchange keeps them for every rest. Of the other parts of
  `d` nothing like that is known.

What follows is made of these exchanges:

- Before the step, an exchange that the Corp allows (`corp.trait`) makes of `x` a part that is
  *kept* and a part that is *sent*. Of a claim that is only lent, all is kept.
- A step that reads and writes in one, and writes `w`, makes of `d` and what is sent a part that
  is *taken* and a new deposit `d2` with `brings(l, w, d2)`, again by such an exchange.
- A `store` of `w` makes its deposit of what is sent alone and takes nothing. Nobody can take `d`
  any more, so the caller proves that `d` owns nothing. In the books `d` stays valid beside all
  other stakes, as something that nobody has.
- A step that only loads sends nothing and leaves `d` as it is. What it takes is a copy of the
  copyable part of `d`.
- The caller then has a claim to what is kept, joined with what is taken. If its claim was only
  lent, it gets a new one, to what is taken.

What the threads pass on this way needs an order:

- If something is sent, the step is a release: `Release`, `AcqRel` or `SeqCst`, or a weaker one
  after a `fence` with one of these orders by the same thread, which had what it sends at the
  fence and has not used it since.
- If something is taken, the step is an acquire: `Acquire`, `AcqRel` or `SeqCst`, or a weaker one,
  where what is taken can be used, in a step or in a proof, only after a `fence` with one of these
  orders by the same thread.
- A part of what is taken needs no order if the same part could be taken whatever lay there. That is
  so when, for each value `v` and each deposit `d` with `brings(l, v, d)` that the books
  accept together with what is kept and what is sent, the Corp allows an exchange of these three for what is kept,
  that part, and a deposit that may lie at `l`. A Corp says at which locations a `store` may be
  used, and at such a location the deposit has to be `d` itself. So `Arc::clone`, which is lent one
  owner's claim and makes another one, is `Relaxed`.
- What goes from `d` straight to `d2` needs no order.

A thread whose stake allows a plain write of `l` may use `l` with plain accesses. It takes and
leaves the deposit as a step that reads and writes in one does, and needs no order for it, since
every other thread has given up its right to `l` before.

`SeqCst` gives a proof what `AcqRel` gives. A protocol that rests on one order of the steps at
several locations, such as a lock of two flags where each thread sets one and then reads the
other, has no proof by this rule, and its step is `trusted`.

A step for which this does not hold with the order it names has no proof, so a protocol with too
weak an order is refused where it is written, and its users see nothing of it.

r[mach.atomic.size]
Two atomic accesses that overlap, are not of the same bytes, and of which one writes, conflict. A
location may be used with plain accesses at one time and atomic ones at another: `corp.apart` asks
only that no two claims allow both at once.

## What may go to another thread

r[types.class.send]
`Send` is the class of types whose values and loans may be used on every thread. A type has it
unless it *reaches* `std::marker::OneThread`, a type of std that has no bytes. A type reaches

- the type of each of its parts, which is a field, a payload, a component or an element, and what
  that reaches;
- for a closure, the type of each value that it captures, also by borrow;
- `T`, for `Ptr<T>`, and each type argument of a permission that is no claim to memory;
- for a claim to memory, its Corp's `Reach` (`corp.apart`), the types that its state names
  (`types.owner`), and `OneThread` where `corp.send` does not vouch for it. The claims to memory are
  `Holding` and `Claim` (`corp.claim`) and `Taken`, what an atomic step took (`mach.atomic.step`).

So `Box<T, A>`, `Vec<T, A>` and `Ref<k, T>` lack `Send` where `T` does. `Snap<T>` and `ModelOf<T>`
reach nothing. The compiler works this out for each instantiation, and no declaration states it.

A type parameter, an associated type, the `Self` of a trait and a hidden type of a trait value
have `Send` unless they are marked `?Send`, as in `T: ?Send`. Only a marked one can stand for a
type without `Send`, and a marked one counts as such a type. Beside the mark, a bound or a
supertrait whose own `Self` is not marked is an error. A parameter of a closure type takes any
closure and counts as lacking `Send`. What a closure is lent when it is called
(`fn.closure.needs`) is not a part of it.

std marks every type parameter, associated type and `Self`, except those of values that go to
another thread or that several may reach: a job and its result (`thread.start`), what an `Arc`, a
`Mutex`, a `Once`, a `Lazy`, an `Atomic`, a channel or a static holds, and what is given to a pool
of fibers.

In std these have a `OneThread`: `Current<t>`, `Locked<A>` (`std.lock.order`), `LocalCell<t, T>`
(`static.thread`), `ScopedThread<k, R>` (`thread.scoped`), `Rc<T>`, and what chapters 150 and 151
list. There is no second class for what may be shared. What may be sent may be shared, since
nothing changes behind `&` (`types.borrow.still`) and what does change behind a handle has a Corp
that says who may do what (`corp.apart`).

## Starting and joining

r[corp.send]
A claim to memory names what it leads to only in a logical argument, so its Corp has to vouch for
it. There are two ways, both traits of `foundation::corp`.

- `SendOnly` is for memory that several threads use. An implementation proves that every value in a
  memory that the books accept has a type with `Send`. That vouches for every claim to the Corp.
- `Exact` is for a Corp whose claims tell only of what they own (`corp.owns`). An implementation
  proves that a claim keeps to that:
  - where a stake does not own a value, the books accept it as well, with some rest, in the same
    memory without that value;
  - if they accept `x` with a rest and `y` with the same rest, in the same memory, then `y` owns no
    value there that `x` doesn't;
  - where a stake owns a location, every memory that the books accept with it, whatever the rest, has
    the same record there, or none in all of them;
  - no deposit owns anything (`mach.atomic.step`).

  That vouches for a `Claim` whose state says what it owns, by `Over` (`types.owner`). It then has
  `Send` if each of the types in `Of` does. It does not vouch for a `Holding` or a `Taken`.

`foundation` declares the trusted statement `sends(r)`, that the value of the record `r` may be used
on every thread. It holds of the record of a value whose type has `Send`, and of the record of a
place for atomic steps, which hold a number or a pointer. There is no other way to show it, and
nothing follows from it. `Counted`, the memory behind `Arc`, is `SendOnly`, and the Heap is `Exact`.

r[thread.start]
`std::thread::spawn(job)` starts a thread that runs `job` and gives `Ok` of a `Thread<R>`, where
`R` is the job's result. It needs `&Spawn`. If the system cannot start one, it gives `Err(job)`,
and nothing the job holds is lost.

```proverb
fn count(doc: Doc) -> Thread<usize> needs(&Spawn, heap: &mut Heap, &Abort) {
    let own = heap.duplicate();
    spawn([doc, own] || index(&doc) # (&own)).or_abort()
}
```

A job is a value whose type has `Send` and is `Closed`, as its result's type is, and implements

```proverb
trait Job {
    type Output: ?Discard;
    fn run<t: ThreadId>(self) -> Output needs(&Current<t>, &mut Suspend);
}
```

which a closure without parameters does. By the rules for closures, its body has the two
permissions of `run`, with or without an entry for them (`fn.closure.needs.method`), and an entry
for another one is an error, since `run` takes none (`fn.closure.needs.type`). So a job owns every
other permission that it uses, as it owns its other captures, and a thread can do no more than the
function that started it could. `Closed` refuses a job that names a lifetime. Otherwise a handle
of a lent thread could leave its block inside one. Code that is given a job back runs it as
`job.run<t>()`, with a `Current<t>` and a `Suspend` of its own.

r[fn.closure.generics]
A closure may name the generic parameters of the method that it implements, in angle brackets
between its captures and its parameters: `[n]<t> |x| ..`. The list of captures is then always
written, as `[]` where there are none, because an expression that begins with `<` is a qualified
path. Where a list, such names and a complete list of parameters follow each other at the start of
an expression, they are read as a closure, before any reading as an array and comparisons
(`syntax.closure.direct`). There are as many names as the method has parameters, in the same
order, and each has the kind and the bounds that the method states. A bound may be written too,
and is then the method's. The body may use the names, and so may the types of the closure's
parameters and the entries of its `needs`. Where no bound says which trait the closure implements,
such names are an error, as they are in a closure type.

```proverb
fn draw<t: ThreadId>(n: u32) needs(&Current<t>) { .. }

spawn([n]<t> || draw<t>(n))          // the `t` of the new thread
```

Each call of the closure says anew what they stand for. They are no part of the closure's type, so
what is lent for a call alone, as in `[ten]<k> |x: Ref<k, u32>| x.get() < ten`, does not keep the
closure in any block.

r[thread.current]
`std::thread::Current<t>` is the right to do what has to be done on thread `t`, a logical value of
the type `std::thread::ThreadId`. Of two values of that type nothing is known, not even whether
they are equal. `Current<t>` is a sealed `Phantom` permission, `Fungible`, and not `Copy`,
`Discard` or `Send`.

Each thread has one, for a `t` that no other thread has while the program runs. It comes to exist
in no other way than these, and is only ever lent, with `&`: a thread lends its own to its job
(`thread.start`), and `main`, a test entry and a defined `extern fn` may have a logical parameter
`t: ThreadId` and the entry `&Current<t>`. `t` is then the thread that runs the call. A parameter,
a result or an entry that has a `Current` by value or with `&mut` is an error, in a trusted
declaration too. Where `t` occurs only in such an entry, a call writes it
(`fn.contract.determined`).

r[thread.join]
A `Thread<R>` is linear. `join(self) -> R needs(&mut Suspend)` waits until the thread has ended
and gives its result, and any thread may call it. There is no `detach`. `abort` on any thread ends
the process (`ops.abort`), with no destructor run on any thread, so `join` has no error to report,
and a lock is never found held by a thread that is gone.

So whoever has a handle cannot forget it, which is not to say that each thread is joined in the
end. A handle may be with a thread that never ends. Two threads may have been sent each other's
and wait in the two `join`s, and one may have its own. Its result cannot hold a handle to itself
(`types.owner.circle`), so none of these ends.

When `main` returns, the process ends, whatever still runs. Nothing that the other threads hold is
dropped or freed before that.

r[thread.scoped]
`spawn_scoped<k>(job)` starts a thread whose job may use what is lent for a lifetime `k`: the
`run` of a `ScopedJob<k>` also has `&Alive<k>`. The types of the job and of its result may mention
`k`, and no other open name (`gen.any.closed`), so not the key of another block either, which
might end before the thread does. It needs `&Alive<k>` itself and gives a `ScopedThread<k, R>`,
which is linear, names `k` and lacks `Send`. So only code that runs on the starting thread can
join it, never the new thread itself. The block that made `k` cannot end while such a value
exists, since every use of it, `join` included, needs `&Alive<k>`, and a value whose type names
`k` cannot leave the block.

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

## Permissions of a program

r[perm.root.spawn]
`Spawn` is a root permission (`perm.root`). Holding it authorizes starting threads. It replaces
the name `Threads` that RFC 0019 reserves.

r[perm.root.deadlock]
`Deadlock` is a root permission. Holding it authorizes waiting for something that may in turn wait
for the holder: taking a lock while another is held in an order that is not proved
(`std.lock.order`), and the wait below all others (`suspend.primitive`, chapter 150).

r[perm.root.duplicate]
Every root permission has the trusted method `duplicate(&mut self) -> Self`, which gives a second
one. No root is `Copy`. `Current<t>`, `Suspend` and `Schedule` belong to one thread or fiber. They
are no roots, and have no `duplicate`. A contract cannot rely on there being only one: the memory
rights that a root helps to obtain are separate values, and none of them can be duplicated.

## Values that several threads reach

r[static.shared]
A static that is not `static mut` may have a type that holds a cell (`cell.bytes`), such as an
`Atomic` or a `Mutex`. It is then a *shared static*. `std::marker::Global` says what is written for a
value that no constant expression can make:

```proverb
trait Global {
    type Start: ?Discard;
    fn start(s: Self::Start) -> Self;       // the value that `s` stands for
}

static NEXT: Atomic<u64> = 0;
static LOG: Mutex<Log> = Log { lines: 0 };
static CONFIG: Once<Config> = Unset;
static STATS: Stats = Stats { hits: 0, misses: 0 };     // each field is an `Atomic<u64>`
static SLOTS: [Mutex<Log>; 2] = [Log { lines: 0 }, Log { lines: 0 }];
```

In the initializer of a static, where a value of a type `T` that implements `Global` is expected,
there is written a constant expression of the type `T::Start`, for which this rule holds again. An
expression that has the type `T` already, such as a struct literal of a `T` whose fields are visible,
is that value instead. `T` is known before the expression is looked at, as in `types.static.form`, and
is no type parameter. `[e; N]` makes `N` values from `e`. A starting value forms a `T` nowhere else.
A `ThreadLocal<T>` is no shared static (`static.thread`), but what is written for it may hold starting
values too.

The static is that value. It lies in writable memory for the whole run, at one address, aligned as
its type, and nothing is allocated. Each machine of a simulation has its own (`sim.world`). Each cell
in a static, in an element of an array and in the copy of a machine or a thread is a new cell in the sense of
`cell.id`. No code runs before `main` or at exit.

`NAME` is a place, and so are its parts. It can only be lent with `&`, and any number of threads may
use it at once. So `LOG.lock()` works any number of times, and `LOG.into_inner()` and `LOG.get_mut()`
are errors. The logic knows of its snapshot only the type.
Nothing follows about two uses of the name. A proof that needs one value lends it once, as with
`let log = &LOG;`.

r[static.shared.start]
The body of `start` is a constant expression in which the parameter may also stand, and in which a
starting value may be written as in the initializer of a static. It is checked where it is written,
with the visibility and the proofs of any other function there. It doesn't run: a static's data is this
expression with the written value in place of the parameter. `Start` is another type than the
implementing one. The parameter stands exactly once in the body, and not in the element of a
`[e; N]`, unless its type is `Copy`. Nothing else uses `start`, and a call of
it is an error. A starting value of a type `T` needs the `start` of `T`, at its type arguments, and no
`start` may need itself, be it through others.

In an implementation that is `trusted`, two more things may be written in the body: the content of a
`PrimitiveCell` in place of the cell, and `..` at the end of a struct literal in place of fields that
are visible there and have no bytes at any type arguments, such as ids, permissions and proofs. An implementation is `trusted` only if it does one
of the two. It claims that for every `s` a function that takes `s` alone, needs no permission and makes
new cells could return this value.

r[static.shared.globals]
Code that names a shared static needs `&Globals`, as `acquire` of a `static mut` does. A function
that is given the value by `&`, as with `add_line(&LOG)`, needs no root for that.

r[static.shared.class]
What a shared static or a `static mut` holds has a type with `Send` that may be dropped with no
permission or with those of an allocator, as a `Vec` may once a `drop` can need one (RFC 0049). It
is never dropped at exit. Any other type that is not `Discard`, such as a `Thread<R>` or a guard,
is refused: nobody would be there to end it. It reaches no root permission (`types.class.send`),
not even by a `Weak`, so a function that lists only `&Globals` finds no `Abort` in a static. What
a hidden type reaches does not count here, where no method of its bounds gives or lends something
that reaches a root: a stored closure may own an `Abort`, which whoever stored it gave away, and
nobody gets it out. The type of a plain static has `Send` too.

r[static.mut.shared]
`static mut NAME: T = e;` is the static of RFC 0128, whose name stands for a `StaticMut<T>`.
`acquire` is one atomic step, an acquire, that gives the right to the storage to one caller at a
time, on whatever thread, and `None` to the others. `release` is a release and gives it back.

r[static.lazy]
`Lazy<T>` starts as a function `fn() -> T` that has no `needs`, and holds its result. `get` runs
the function at the first use and gives the value as a place. Other threads that use it meanwhile
wait, so `get` needs `&mut Suspend`. The function has no `Globals` and no `Suspend`. So it reaches
no other static that is still being made, this one included, and waits for nobody, and no two
threads can wait for each other's.

`Once<T>` is for a value whose making needs more. It starts as `Unset`. `set(v) -> Result<(), T>`
sets it at most once, does not wait, and gives `v` back if it is or is being set. `get()` is a
scope that gives an `Option<Ref<k, T>>`.

r[static.thread]
`ThreadLocal<T>` is a static with one value for each thread. A thread's value starts as written,
at the thread's first use of it, also on a thread that C started. `acquire<t>()` needs `&Globals`
and `&Current<t>`. It gives a `LocalCell<t, T>` and the fact that its location is the one of this
static on thread `t`, `NAME.loc<t>()`, or `None` if this thread has it out already. A `LocalCell`
is linear, lacks `Send`, and gives the value with `get` and `get_mut`. `release<t>(cell)` needs
`&Current<t>` and that fact, so no other static's cell fits, and gives it back. No step of either
is atomic. When the thread ends, its value is dropped, with no permission, so a `T` whose `drop`
needs one is refused, one of an allocator included.

## What shared values may hold

r[types.owner]
A type *leads to* the type of each of its parts, which is a field, a payload, a component or an
element. A claim to memory leads to what it owns: a `Claim` (`corp.claim`) to the types that its
state names by `foundation::corp::Over`, and to every type if its state does not implement that
trait. A `Holding` and a `Taken` have no state and lead to every type.

`Over` has an associated type `Of`, which is a tuple of types and no other type, and one proof: in
every memory that the books accept with the state's stake, each value to which the stake *has a way*
is of one of the types in `Of`. A stake has a way to a value that it owns (`corp.owns`), and to one
that is owned by a deposit which lies at a location that the stake owns (`mach.atomic.step`). A
deposit `d` lies there if some `brings(l, v, d)` holds and `d` is a part of the other stakes that
the books count beside this one. One that could lie there, but doesn't in this memory, gives no way.
The proof leaves out places for atomic steps, whose number or pointer leads to nothing.

A claim that leads to some type is taken to be

- *shared*, so that several may own one value, unless its state implements `foundation::corp::Sole`.
  Its proof is about every memory that the books accept with this stake, a stake `y` of other claims
  and the rest, which holds the deposits. No value has a way from both. If this stake has a way to
  a value, nobody gets at the value with `y`: it allows no access to the value's first byte
  (`corp.apart`), or the books accept another memory with `y` that doesn't have the value there. And if this stake owns a
  location where a deposit that owns something may lie, `y` allows no access to that location,
  whether a deposit lies there or not;
- *open*, so that the value may change while it is lent with `&`, unless its Corp is `Exact`
  (`corp.send`) or its state implements `foundation::corp::Still`. The proof of that one is that if
  the stake has a way to a value in one memory that the books accept with it, every memory that they
  accept with it has the same value there.

A permission that has a claim to memory as a part is no more than its parts here. Any other
permission leads to each of its type arguments, neither shared nor open, since only trusted code
makes one.

`Box<T, A>` and `Vec<T, A>` are neither shared nor open. `Arc<T>` and `Rc<T>` are shared.
`Mutex<T>`, `LocalMutex<T>`, `Once<T>` and an arena that is filled through `&` are open.
`Receiver<T>` and the handles `Thread<R>`, `ScopedThread<k, R>`, `Fiber<R>` and `ScopedFiber<k,
R>` are both, over what they give. `Weak<T>` and `Sender<T>` own no `T` and don't lead to it.

r[types.owner.circle]
A struct, an enum or a union is an error if a way leads from its declaration back to it that
passes a claim which is shared and one which is open, the same one or two. The way may pass a
declaration more than once.

The check runs once over the declarations, as that of `types.decl.finite` does. A generic type
holds its arguments as its declaration holds its parameters, and a parameter itself leads to
nothing. An associated type leads to what the implementation for its type defines. One of a type
parameter, such as `S::Link`, is looked up where a declaration fills `S` in. The associated type
of a hidden type, and one whose look-up leads to itself with arguments that grow, leads to every
type that an implementation of its trait defines for it. An implementation is a declaration too,
and is an error if the type that it defines closes the way. So a type is refused if it could own
itself, and there is nothing left to check in the code that uses it.

```proverb
struct Node { next: Option<Arc<Mutex<Node>>> }                   // error: a node could own itself
struct Tree { up: Option<Arc<Tree>>, slot: Option<Mutex<Tree>> } // error: by both fields, one after the other
struct List { next: Option<Arc<List>> }                          // nothing in it can change
struct Chain { next: Option<Mutex<Chain>> }                      // each link has one owner
enum Msg { Subscribe(Sender<Msg>) }                              // a sender owns no queue
struct Child { parent: Weak<Mutex<Parent>> }                     // nor does a `Weak` own a parent
```

So a value that must not be lost is never lost in a circle. A store into a place that others own
needs no proof of it if no way at all leads from the stored type back to itself, not even one that
this rule accepts (`corp.owns`).

r[types.owner.hidden]
A hidden type of a trait value may lead to no shared or open claim, unless its bounds include
`Keeps<S>`. Then it may lead to those that lead to a type that `S` lists, one type or a tuple of
them, and to what these types lead to. The trait value counts as leading to each type in `S` by a
claim that is shared and open. This is checked where a value is made into a trait value. In code that is
generic in a type `X`, `X: Keeps<S>` holds only if a bound says so.

## Locks

r[std.lock.block]
`m.lock()` is a scope for a `using` block, a `During` with the key `Lifetime` (chapter 145).
Entering it takes the lock, waiting if it has to, and gives a `RefMut<k, T>` to the value. Every
exit from the block releases the lock, after `k` has ended. The scope holds the `&mut Suspend`
that it needs until the block ends (`ops.using.needs`, chapter 150), so no call in the block can
wait or take another lock, except as `std.lock.order` says.

```proverb
fn push(queue: &Mutex<Vec<Task, Malloc>>, task: Task, limit: usize) -> bool
    needs(&mut Suspend, &Heap, &Abort)
{
    using queue.lock() as mut q {
        if q.len() >= limit { return false; }
        q.push(task).or_abort();
        true
    }
}
```

`m.try_lock()` does not wait and gives an `Option<RefMut<k, T>>`. It holds `&mut Suspend` too: a
holder that could wait may be waited for.

r[std.lock.when]
`m.lock_when(c)`, for an `m: Ref<o, Mutex<T>>`, is a scope like that of `m.lock()`, entered when the lock
is free and the condition `c` holds of the value. It is a value that holds `m` and `c`, so it needs
`&Alive<o>`. The wait may be cancelled, so the block gets a `Result<RefMut<k, T>, Cancelled>`, and holds no
lock where that is an `Err`.

```proverb
fn next<o: Lifetime>(queue: Ref<o, Mutex<Queue>>) -> Result<Task, Cancelled>
    needs(&Alive<o>, &mut Suspend)
{
    let w = queue.lock_when(|q| !q.is_empty());
    using w as q {
        let mut q = q?;
        Ok(q.take_first())
    }
}
```

`c` is a `Condition<T>`, for which a closure may be written (`fn.closure.function`):

```proverb
pub trait Condition<T: ?Discard> {
    open logic fn answer(c: ModelOf<Self>, v: ModelOf<T>) -> Prop;

    fn holds(&self, v: &T) -> (r: bool)
        gives(@(r === true <==> Self::answer(self, v)));
}
```

In the block it is known that `C::answer(c, v)` held of the value `v` at its entry.

`c` has `Send`, and is owned by the scope, so a closure given here lists only what it can own, as `limit` in
`[limit] |q| q.len < limit`. It runs with the lock held, on the thread that waits or on another one that frees the lock. How often it runs
and on which thread is not promised. Its method lists no permission, so it can't wait by `Suspend`. Its answer
changes only when the value does, since a model shows no content of a cell (`cell.id`).

Those that wait are in the order in which they came, and stay in it until they enter the block or are
cancelled. Whoever may have changed the value asks their conditions in this order before it frees the lock,
in whatever way it was taken, and passes over those that are chosen already. The first one whose condition
holds is chosen, and is woken after the lock is free. It takes the lock as anyone does, so others may come
before it. If its condition doesn't hold any more, it waits again, and is not chosen any more. One that is
cancelled after it was chosen asks the others too.

So nobody stays asleep in a `lock_when` while the lock is free and their condition holds, unless another
one has been chosen that has not had the lock since. A fiber that is chosen and cannot run, because nobody
runs its `Runtime` (`rt.start`, chapter 151), stays chosen: here, unlike in a `lock`, it keeps the others
asleep until it runs.

r[std.lock.guard]
`m.acquire()` gives a `Guard<k, T>` for a lock that is lent for `k`. It is linear, leads to the
value (`Deref` and `DerefMut`), and is ended by `release(self)`. `try_acquire` gives an `Option`
and does not wait. A guard may be kept while its holder waits, so both need `&Deadlock`, and
`acquire` needs `&mut Suspend`.

r[std.lock.order]
Inside a block of `lock`, `lock_when`, `try_lock` or `lock_in` on a `Mutex<A>` the permission
`Locked<A>` stands in for the `Suspend` that the block holds. It is a sealed `Phantom` permission,
`Fungible`, without `Send`, and is lent to the block with `&mut`. With it `n.lock_in<A>()` takes
the lock of a `Mutex<B>`, if `A` *comes before* `B`. That is worked out from *links* between
types. There is one from `X` to `Y` if

- `X` leads to `Y` (`types.owner`), by a way with an open permission on it, or
- the declaration of `X` itself has a field `MayLock<Y>`.

`A` comes before `B` if links lead from `A` to `B`, one or several after each other, and none lead
from `B` to `A`. So two types are never each before the other, and what comes before a type comes
before all that follow it.

A field `MayLock<B>` has no bytes. It owns nothing, so `types.owner` and `types.owner.circle`
leave it out. It states an order where neither type owns the other, and for the type that has it
alone, not for one that contains that type. It is an error if links lead from `B` back to the type
that has it, so of two types that state opposite orders the second one declared is refused. A `B`
may have a plain field of the type `A` that says `MayLock<B>`: no link leads from `B` to `A` then,
and the lock of a `Mutex<B>` may be taken inside that of a `Mutex<A>`.

What a type owns shows in the order, also what its private fields own. So a change there may take
an order away that others use, and then their `lock_in` is an error, never a deadlock. A type that
wants others to rely on an order says `MayLock<B>` even where it owns a `B`.

A wait for such a lock stops the thread, in a fiber too, which is then not set aside
(`suspend.where`, chapter 150). So whoever holds a lock by a block is always what runs on its
thread, and never waits for a turn. The inner block holds `Locked<A>` and has a `Locked<B>`.

This is worked out for types with their arguments filled in. Types that differ only in logical
arguments count as one. A declaration that leads to itself with arguments that grow counts as
leading to every type. A type that mentions a type parameter or an associated type comes before
another, or after it, only where a bound `A: Above<B>` says so, which is checked where the
parameter is filled in. A function that takes a lock inside the block of another function's lock
lists `&mut Locked<A>`, or `&mut Locked<O>` with `O: Above<B>`.

`using (&a, &b).lock() as (mut x, mut y)` takes two to eight locks in one step, given a proof that
no two of them are the same, as `a.same(&b)` gives when it is false. While it waits for one of
them it holds none: if one is taken, it gives back those that it has, waits for that one and tries
again. If all are locks of one type `A`, the block has a `Locked<A>`, and otherwise none.

So a thread that holds locks of std by such blocks waits only for a lock whose type comes after
those of all that it holds, and no type comes after itself. A program in which no `Deadlock`
exists therefore has no circle of threads that wait for each other's `Mutex`es. No thread stays
asleep in a `lock` or a `lock_in` for a lock that is free, and no fiber does that its scheduler
could run: a fiber that is woken and cannot run, because nobody runs its `Runtime` (`rt.start`,
chapter 151), passes the wake on. Nothing is said of threads that wait for messages or for a
thread to end, or that run until an atomic changes.

r[std.sync.own]
`Arc::new(v)`, `Mutex::new(v)`, `Atomic::new(v)` and `channel(n)` take memory from `Malloc`, whose
blocks any thread may free, so none of these types names an allocator. They need `&Heap`, and give
the value back in an `Err` when there is no memory.

- `Arc<T>` leads to its value (`Deref`). `clone` gives one more handle, and `downgrade` a
  `Weak<T>`, whose `upgrade` gives an `Option<Arc<T>>`, `None` once the last owner is gone. A
  `Weak` has no right to the value, so `upgrade` takes one and is an acquire, unlike `clone`
  (`mach.atomic.step`). `Arc::into_inner(self) -> Option<T>` ends a handle and gives the value to
  the one that is last.
- `Mutex<T>` and `Atomic<T>` have `into_inner(self) -> T` and `get_mut(&mut self)`. Whoever has
  the handle by `&mut` is the only one who can reach the value, so neither waits.
- Each of these handles implements `Drop` where `T: Drop<Gives = ()>` holds, as a container does
  (`mem.containers.drop`), and its `drop` borrows what that of a `T` borrows. The `drop` of the
  last `Arc` drops the value. Where `T` is linear, or its `drop` gives something, the handle is
  linear. No signature could say otherwise what a `drop` gives of which only the last one of
  several drops a value. Then each owner calls `into_inner`, and one of them gets the value. A
  `Weak<T>` and a `Sender<T>` may always be dropped.
- Whatever makes one more of these handles tests what its own atomic step left in the count, not
  what it reads there later. If that is half of what the count can hold, or more, the process
  ends, as when a thread has used up its stack, and no signature says so. In its thread nothing
  comes between the step and the test, no wait, no other step up and nothing of the program's. So
  each thread has at most one step up that is not tested yet, and there are fewer threads than the
  other half, since each has a stack. That is std's one trusted claim here. So no count ever
  wraps, wherever the handles are kept and whatever a backend leaves out.
- A `Receiver<T>` drops the messages that nobody took, however many there are, so the same holds
  of it. `close(self, f)` calls `f` with each of them instead, which is the way for every other
  `T`.

## Atomic instructions in asm

r[asm.instr.atomic]
An instruction that reads or writes memory atomically has the contract of one function of
`foundation::atomic`, its order included, and takes the same claim. Where an instruction set makes
one ordering stronger than its name says, the contract does not. Where a CPU may do a later store
before an atomic read that is no acquire, the instruction is declared together with a branch on the
value read that keeps the CPU from that (`mach.thread`). The two are one instruction in `asm.instr`
and `asm.exact`, and the declaration names the flags that they change. `pause`-like hints have no
contract. Pairs such as `ldxr` and `stxr`, stores that bypass the cache, and atomic accesses to
parts of a location have no declaration, so asm code cannot use them.

## Existing rules this chapter would revise

| Rule | Revision |
|---|---|
| `mach.model` | "Memory is sequential: one thread, no atomics" goes; `mach.thread` and `mach.race` say what holds instead |
| `corp.trait` | an implementation also proves `corp.apart`, and for the locations that atomic steps use states `brings` and proves what `mach.atomic.step` asks of its books |
| `corp.owns` | a store into a place that others own is allowed where the stored type does not lead back (`types.owner.circle`) |
| `corp.claim` | a Holding and a Claim have the Corp's `Reach` as a part |
| `perm.root`, `trust.import.roots.give` | the table gains `Spawn` and `Deadlock`; `duplicate` returns a root that it was not given |
| `const.expr`, `static.item`, `core.syntax.decls` | the initializer of a static, and the body of a `start`, may hold starting values (`static.shared`), and the body its parameter |
| `const.eval.order` | a starting value needs the body of its type's `start` |
| `syntax.body-to-come` | `..` may end a struct literal in a `trusted` `start` (`static.shared.start`) |
| `static.read` | a shared static is named with `&Globals`, and what lies in its cells changes |
| `core.check.static`, `core.dyn.static` | naming a shared static is a call of a trusted accessor without a body that needs `&Globals`, so its content is an unknown value of its type and not the term of its initializer; its block holds what the starting values stand for, and the permissions that a `trusted` `start` leaves out |
| `types.class.literal` | the type of a shared static need not be `Literal`, as that of a `static mut` |
| `static.class` | "holds no permission" becomes "holds no root permission"; `static.shared.class` says what else changes |
| `static.mut.handle`, `static.mut.init` (RFC 0128) | "The program is sequential" goes, and `static.mut.shared` says why `acquire` is one step; the class is that of `static.shared.class` |
| `fn.entry.roots`, `test.permissions` | an entry may have a logical parameter `t: ThreadId` and list `&Current<t>` and `&mut Suspend` |
| `trust.abi.definition` | a defined `extern fn` may have such a parameter and these entries, and may take a root by value, a new one at each call |
| `syntax.closure.direct`, `fn.closure.needs.about` (chapters 91 and 133) | names in angle brackets may stand between the captures and the parameters, and an entry may mention them (`fn.closure.generics`) |
| `asm.instr` (chapter 121) | "orders memory between threads" does not hold of the instructions of `asm.instr.atomic`, and one of those may be an atomic instruction and a branch to its end |
| `gen.any.class` | a hidden type has `Send` unless its bound includes `?Send` |
| `gen.any.construct` | the witness of a hidden type also satisfies `types.owner.hidden` |
| the grammar of bounds (chapter 30) | `?Send` is written where `?Discard` is |
| chapter 12 | threads, `Mutex`, atomics and reference counting leave the list of what is deferred |
