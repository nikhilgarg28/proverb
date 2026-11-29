# Async as a library

A study of whether concurrent I/O in the style of `async` can be a library
in Proverb, with a small extension to the language, in the way first-class
references are. Nothing here is in the specification, and nothing has been
built or measured.

## Findings

1. **Yes, with one language feature and four trusted primitives.** The
   feature is a closure that owns its captures. The primitives create a
   task with its own stack, resume it, suspend it, and take its result.
   Everything else is library code: interfaces for I/O, scheduling, timers,
   stacks, channels.
2. **These are green threads.** A task has its own stack and yields to a
   scheduler only inside an I/O call. There are no `async` and `await`
   keywords. A function that may wait takes an `io` argument, as a function
   that may allocate takes an allocator.
3. **Second-class references make it checkable.** State shared between
   tasks is lent to whichever task is running and is reached through an
   accessor, so the ordinary exclusivity rule stops a task from holding it
   across a suspension. No lifetimes are involved.
4. **A buffer on the task's stack may be borrowed across a wait.** The
   stack does not move, so nothing like `Pin` is needed.
5. **A task cannot be dropped half-run.** `Fiber` is `!Discard`, and
   cancellation is an error returned from the task's next wait. This
   follows from having no unwinding.
6. **No runtime can be hidden.** There is no ambient state, so a library
   cannot depend on a runtime without saying so in its signatures. With
   the I/O interfaces in the standard library, a library written against
   them runs on any runtime.
7. **Three limits come from features the language does not have yet.**
   Tasks run on one OS thread until threads exist. State shared between
   tasks lives in one place, the runtime's world, until invariants exist.
   A task's result needs a small trusted device because there are no
   interface values.
8. **The cost is a stack per task.** With virtual memory reserved and
   committed on first touch, an idle task costs about one page.

## Layers

| Layer | Supplied by | Contents |
|---|---|---|
| Language | Proverb | `move` closures that own their captures |
| Trusted | Low-level standard library | `Fiber::new`, `resume`, `suspend`, `finish`; one context switch per architecture; `mmap`, `mprotect`, `munmap` |
| Interfaces | Standard library | `Net`, `Fs`, `Sleep`, `Spawn`, `Park`, `Shared`; `Io` for all of them |
| Runtimes | Standard library and others | Implementations of the interfaces |
| Libraries | Anyone | Code generic over the interfaces it uses |
| Program | The user | Creates a runtime and passes `io` down |

## The language feature: closures that own their captures

A runtime keeps a task's entry closure after `spawn` returns, which a
Proverb closure may not do today.

A closure literal written `move |params| body` captures by value only.
Where a type parameter bounded by an interface with exactly one method is
expected, it becomes an anonymous struct whose fields are its captures and
which implements that interface. It is an ordinary value: it may be stored,
moved and returned. It is `!Discard` if it captured anything linear.

```
io.spawn(move |io| { let _ = handle(io, conn); })
// an anonymous struct { conn: Conn } implementing Entry<I>, with run(self, io) as the body
```

The language learns no interface by name. This is the feature the
specification lists as "escaping closures", needed also for callbacks
stored in data structures.

## The trusted primitives

```
interface Entry<W> {                               // what a fiber runs
    type Out;
    fn run(self, y: &mut Yielder<W>) -> Out;
}

struct Fiber<W, R>: !Discard { .. }                // a computation on its own stack

impl<W, R> Fiber<W, R> {
    fn new<F: Entry<W, Out = R>>(stack: Stack, f: F) -> Fiber<W, R>

    // Run until the fiber suspends or finishes. The world is lent for exactly this call.
    fn resume(&mut self, world: &mut W) -> (s: Step)
        needs(@(!self.finished()))
        gives(@(s === Finished <==> final(self).finished()))

    fn finish(self) -> (R, Stack)
        needs(@(self.finished()))
}

struct Yielder<W> { .. }                           // a fiber's handle on whoever is running it

impl<W> Yielder<W> {
    fn world(&mut self) -> &mut W                  // the world lent by the current resume
    fn suspend(&mut self)                          // back to the resumer; returns at the next resume
}
```

Behind `resume` and `suspend` is one context switch, written in assembly or
with the C library's context functions. That switch is the only new
machine-level code.

## Why this is sound

**A fiber's own data is untouched while it is suspended.** Its locals are on
its own stack, which nothing else has a permission for. To the checker,
`y.suspend()` is an ordinary call, and every fact about the fiber's own
data survives it for the ordinary reason: nobody else could have written
that data.

**The world cannot be held across a suspension.** `y.world()` is an
accessor: it yields a place rooted in `y`, and `y` stays borrowed while
that place is in use, whether for one statement or for the block of an
alias ([values.alias](../spec/03-values-and-places.md)). `y.suspend()`
needs `&mut y`. So a use of the world and a suspension cannot overlap.

```
y.world().ready.push(id);       // the borrow of y ends with this statement
y.suspend();                    // accepted

let w = &mut y.world();
y.suspend();                    // rejected: y overlaps the alias w
```

On the other side, the scheduler's `&mut world` is held by the `resume`
call for exactly as long as the fiber runs. At every moment the world has
one user.

**Facts about the world do not survive a suspension.** `suspend` takes
`&mut y`, so after it the checker knows nothing about what `y.world()`
holds except what the world's type guarantees. An invariant on the world is
a proof field of it, re-established by whoever changes it.

**A fiber cannot be dropped half-run.** Its stack may hold values that need
dropping, linear values, and open places, and there is no unwinding to deal
with them. So `Fiber` is `!Discard` and the only way to end one is
`finish`, which needs it to have run to completion.

## The I/O interfaces

The standard library defines what a runtime offers as several small
interfaces. A function names the ones it uses.

```
interface Sleep {
    fn now(&mut self) -> Instant;
    fn sleep(&mut self, d: Duration) -> Result<(), Cancelled>;
}

interface Net {
    fn listen(&mut self, port: u16) -> Result<Listener, IoError>;
    fn accept(&mut self, l: &Listener) -> Result<Conn, IoError>;
    fn read(&mut self, c: &Conn, buf: &mut [u8]) -> (r: Result<usize, IoError>)
        gives(@(match r { Ok(n) => n <= buf.len(), Err(_) => true }));
    fn write(&mut self, c: &Conn, buf: &[u8]) -> Result<usize, IoError>;
    fn close(&mut self, c: Conn);
}

interface Fs { .. }                                // open, read_at, write_at, close

interface Spawn {
    fn spawn<F: Entry<Self, Out = ()>>(&mut self, f: F) -> Result<(), F>;
}

fn fetch<I: Net + Sleep>(io: &mut I, addr: Addr) -> Result<Page, IoError> { .. }
```

`Io` stands for all of them together. `Listener`, `Conn` and `File` are
plain handles defined by the standard library, not by a runtime; every
operation on them goes through `io`.

Contracts belong to the interfaces, so a proof about a library holds on
every runtime that implements them.

Dispatch is static. A release build specializes a library to the runtime
the program uses; there is no table of function pointers on the I/O path.

### Park and wake

Queues, channels and task-level locks need to suspend the current task
until another task says to continue. If each runtime had its own way, those
structures would be written once per runtime. So the primitive is standard.

```
interface Park {
    fn me(&mut self) -> TaskId;
    fn park(&mut self) -> Result<(), Cancelled>;   // suspend until woken
    fn wake(&mut self, t: TaskId);                 // a wake that arrives first is remembered
}
```

### State shared between tasks

Two tasks cannot both hold a queue: there are no shared references and no
interior mutability. What they can share is one place lent to whichever of
them is running. A runtime carries a user-chosen state alongside its own.

```
interface Shared {
    type S;
    fn shared(&mut self) -> &mut Self::S;          // lent until the next wait, by the exclusivity rule
}
```

A channel is then a plain queue and a list of waiting tasks, kept in `S`:

```
struct Chan<T> { items: Deque<T>, waiting: Vec<TaskId> }

fn recv<I: Park + Shared<S = App>>(io: &mut I) -> Result<Job, Cancelled> {
    loop {
        match io.shared().jobs.items.pop_front() {
            Some(j) => return Ok(j),
            None => {
                let me = io.me();
                io.shared().jobs.waiting.push(me);
                io.park()?;
            }
        }
    }
}
```

This is sound on one thread with no new rule. It is less convenient than
channel endpoints passed around as values, which need the invariant rule.

### Task results

A scheduler's queue holds tasks with different result types, and Proverb
has no interface values. `Spawn` above therefore takes tasks that return
nothing, and a task delivers its result by writing to the shared state.

A typed `Task<R>` that is joined for its result needs the trusted layer to
hide the result type inside the fiber and hand back a linear token that
remembers it:

```
perm ResultOf<R>(t: TaskId)                        // linear: this task will yield an R

fn finish<R>(f: AnyFiber<W>) -> (R, Stack)
    needs(ResultOf<R>(f.id), @(f.finished()))
```

This is sketched, not designed.

## Stacks

A stack is a library value passed to `Fiber::new`, so the policy belongs
to the runtime or its user.

```
impl Stack {
    // Reserve `size` bytes of address space with a guard page below.
    fn reserve(size: usize) -> Option<Stack>
    // Give committed pages back to the system, keeping the reservation.
    fn trim(&mut self)
    fn release(self)
}
```

`reserve` is `mmap` and `mprotect`. The kernel commits a page when it is
first written, so the library does nothing to grow a stack. Overrunning the
reservation touches the guard page and the process aborts.

- **The C compiler must probe large frames**, or a frame larger than a page
  can step over the guard.
- **Committed pages stay committed** until `trim`, which a pool calls when
  a stack is returned to it.
- **Reservations should be small and adjacent.** A separate large region
  per task costs a page of page tables per task; stacks of 64 KiB laid side
  by side share one such page among 32.
- **The kernel limits mappings per process**, about 65,000 by default on
  Linux. A stack with a guard is two. A runtime reserves stacks in slabs or
  documents the setting.

Stacks do not grow by being copied. That needs a check in every function's
prologue and a precise map of every pointer into the stack, and Proverb
emits C, which provides neither. Addresses are already abstract in the
logic, so the obstacle is the backend and not the proofs.

A bound on a task's stack use is sometimes provable, since recursion
carries a decreasing measure. Sizing stacks from such a bound is not
designed.

## Runtimes in the standard library

The interfaces need implementations beside them, or libraries are written
against whichever runtime becomes popular and the interfaces are bypassed.

| Runtime | What it does | Purpose |
|---|---|---|
| `Blocking` | Every operation is a blocking system call. No fibers; `spawn` runs the task to completion at once | Command-line programs use the same libraries with no scheduler |
| `Local` | Fibers on one OS thread, over epoll or kqueue | The default for servers until threads exist; the reference for the interfaces |
| `Sim` | Fibers on one thread with a virtual clock and an in-memory network, driven by a seed | Deterministic tests of whole systems under injected faults |

`Sim` follows from the design at no extra cost: every effect a library has
goes through `io`, so a simulated world is one more implementation.

Faster or more specialized runtimes (io_uring, one per core) are separate
libraries implementing the same interfaces.

## A server

```
fn serve<I: Io>(io: &mut I, port: u16) -> Result<(), IoError> {
    let listener = io.listen(port)?;
    loop {
        let conn = io.accept(&listener)?;                  // waits; other tasks run
        let _ = io.spawn(move |io| { let _ = handle(io, conn); });
    }
}

fn handle<I: Net>(io: &mut I, conn: Conn) -> Result<(), IoError> {
    let mut buf = [0u8; 4096];                             // on this task's stack
    loop {
        let n = io.read(&conn, &mut buf)?;                 // borrowed across the wait
        if n == 0 { return Ok(()); }
        io.write_all(&conn, &buf[..n])?;
    }
}

fn main() {
    let mut rt = Local::new(());
    rt.run(move |io| { let _ = serve(io, 8080); });
}
```

## Threads

| Arrangement | Needs |
|---|---|
| Tasks on one thread | What is described here |
| One runtime per core, sharing nothing | OS threads, and a marker for data that may move to another thread |
| A thread per task, or a pool | The marker, and mutexes and condition variables |
| Tasks scheduled across threads | The marker, and shared queues |

Mutexes and shared queues need the invariant rule. Lending the world to the
running task does not extend across threads.

## Compared with other languages

| | Go | Rust | Zig (`std.Io`) | Proverb |
|---|---|---|---|---|
| Task | Own stack, grown by copying | Compiled state machine | Chosen by the `Io` implementation: OS threads or fibers | Own stack, fixed reservation |
| Runtime | In the language | Library | Library, passed as a value | Library, passed as a value |
| Marking a function | None | `async`, `.await` | An `io` parameter | An `io` parameter |
| Dispatch on I/O | Direct | Static | Through a table of pointers | Static |
| Preemption | Yes | No | No | No |
| Parallelism | Built in | With `Send` bounds | By implementation | One thread for now |
| Cancellation | Cooperative | Drop the future | Cooperative | Cooperative; a task cannot be dropped |
| Borrow across a wait | Not applicable | Needs `Pin` | Unchecked | Checked, no extra rule |
| Shared state | Unchecked | Checked by types | Unchecked | Checked on one thread by exclusivity |
| Hidden dependence on a runtime | Not applicable | Common, through thread-local state | Not possible | Not possible |
| Idle task | About 2 KB | Often under 1 KB | A reservation of tens of MiB; about 8 KB resident, half of it page tables | About one page with packed reservations |

The design is closest to Zig's. It differs in static dispatch, in checking
shared state and task completion, and in not offering compiled state
machines as an implementation.

What users of Zig's design have reported bears on this one:

- An `io` parameter on every function in a chain is argued to be function
  colouring by another name. The same is true here. The claim to make is
  "an argument, not a keyword", not "no colouring".
- The table of pointers is reported as measurable overhead. Static dispatch
  avoids it.
- Offering compiled state machines under the same interface is the part of
  Zig's design that is not finished. This design does not promise it.
- One large interface is awkward for programs that want part of it. Hence
  several small ones.

## What it does not give

- **Small tasks.** A stack costs a page or more; a compiled state machine
  can be tens of bytes.
- **Deep recursion in a task** beyond its reservation. It aborts.
- **Cancel by dropping.**
- **A blocking C call that does not block the scheduler.**
- **WebAssembly**, and any target without a context switch.
- **Channels as values**, until invariants exist.

## The stackless alternative

Rust's form, where a function that can wait is compiled into a state
machine, would need six changes:

1. **A coroutine transform in the compiler.** Each waiting function becomes
   an enum with one variant per wait, holding the locals live there, and a
   resume function.
2. **Syntax bound to an interface**, `async` and `await` or a `yield`. This
   is function colouring by keyword.
3. **A way to name the state type.** Each such function has its own
   anonymous type, so callers need opaque result types, and recursion needs
   boxing.
4. **Interface values.** A scheduler's queue holds tasks of different
   types. The fiber design avoids this because `Fiber::new` hides the entry
   closure's type on the stack.
5. **A rule for borrows held across a wait.** A task that waits while
   holding `&mut x` from its caller is a value that contains a borrow.
   Either such a task is awaited where it is created and never stored, or
   `&mut` across a wait is defined as moving the value in and back. Aliases
   into the task's own state need the state not to move once started.
6. **Proof state at each wait.** The facts and permissions held at a wait
   become logical fields of that variant, and the core calculus needs a
   semantics for resumable frames.

The first and last are large. The three between them each reopen something
the language has kept out. Two things would be simpler than in Rust: `&mut`
already means "goes in and comes back", and a task holding a linear value
across a wait would itself be linear, so cancel-safety would be a property
of types.

## Decisions needed

| # | Decision | Recommendation |
|---|---|---|
| C1 | `move` closures that own their captures and implement a one-method interface | Yes. Needed here and for stored callbacks |
| C2 | Fibers: `Fiber`, `Yielder`, and their four trusted operations | Yes |
| C3 | Functions that wait take an `io` argument; there is no `async` keyword | Yes |
| C4 | A task is `!Discard`; cancellation is an error from the next wait | Yes |
| C5 | Several small I/O interfaces in the standard library, with park and wake among them | Yes |
| C6 | State shared between tasks is one user-chosen value lent by the runtime | Yes, until invariants exist |
| C7 | Stacks are library values: reserved virtual memory with a guard page | Yes |
| C8 | The standard library ships `Blocking`, `Local` and `Sim` | Yes |
| C9 | One OS thread at first | Yes, until threads are designed |
| C10 | Compiled state machines | Not now |

## Not done

- The contracts of the four primitives are sketched. `finished()` and the
  relation between a fiber's `resume` and its `Yielder` are informal.
- Fibers are not in the core calculus. The run-time semantics needs more
  than one stack and a step for the switch.
- Typed task results (`ResultOf`) are sketched.
- Combined bounds such as `I: Net + Sleep` and an interface that stands for
  several others are used here and not yet in the generics chapter.
- `select`, timeouts, and waiting on several tasks are not written.
- How `Blocking` treats `park` with nothing to wake it is not decided.
- Nothing is measured. The figures for other languages are from the
  sources below.

## Sources

- Zig's `Io` interface and its implementations:
  [Zig's new plan for asynchronous programs](https://lwn.net/Articles/1046084/),
  [Zig's New Async I/O](https://kristoff.it/blog/zig-new-async-io/).
- Memory of one million parked fibers in Zig and Go:
  [Ziggit](https://ziggit.dev/t/memory-of-1m-parked-io-evented-fibers-vs-go-goroutines/17739).
- Stacks that start small and grow their reservation:
  [Zio](https://ziggit.dev/t/zio-async-i-o-framework/12213?page=3).
- Reception:
  [Async, stacks and colors revisited](https://ziggit.dev/t/async-stacks-and-colors-revisited/17259),
  [Discussion about Io and Zig](https://ziggit.dev/t/discussion-about-io-and-zig/14033).
