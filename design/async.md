# Async as a library

- **Status:** proposed

A study of whether concurrent I/O in the style of `async` can be a library
in Proverb, with a small extension to the language, in the way first-class
references are. Nothing here is in the specification, and nothing has been
built or measured.

## Findings

1. **Yes, with one language feature and four trusted primitives.** The
   feature is a closure that owns its captures. The primitives create a
   task with its own stack, resume it, suspend it, and take its result.
   Everything else is library code: traits for I/O, scheduling, timers,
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
   the I/O traits in the standard library, a library written against
   them runs on any runtime.
7. **Three limits come from features the language does not have yet.**
   Tasks run on one OS thread until threads exist. State shared between
   tasks lives in one place, the runtime's world, until invariants exist.
   A task's result needs a small trusted device because there are no
   trait values.
8. **The cost is a stack per task**, or about what a compiled state
   machine holds with [split stacks](#dense-tasks-split-stacks). With
   virtual memory reserved and committed on first touch, an idle task with
   its own stack costs about one page. With split stacks, a frame's data
   live across a wait sits in a record that never moves, the native stack
   is shared by every task on a thread, and a parked task keeps only its
   records and a few bytes of links per frame.

## Layers

| Layer | Supplied by | Contents |
|---|---|---|
| Language | Proverb | `move` closures that own their captures |
| Trusted | Low-level standard library | `Fiber::new`, `resume`, `suspend`, `finish`; one context switch per architecture; `mmap`, `mprotect`, `munmap` |
| Traits | Standard library | `Net`, `Fs`, `Sleep`, `Spawn`, `Park`, `Shared`; `Io` for all of them |
| Runtimes | Standard library and others | Implementations of the traits |
| Libraries | Anyone | Code generic over the traits it uses |
| Program | The user | Creates a runtime and passes `io` down |

## The language feature: closures that own their captures

A runtime keeps a task's entry closure after `spawn` returns, which a
Proverb closure may not do today.

A closure literal written `move |params| body` captures by value only.
Where a type parameter bounded by a trait with exactly one method is
expected, it becomes an anonymous struct whose fields are its captures and
which implements that trait. It is an ordinary value: it may be stored,
moved and returned. It is `!Discard` if it captured anything linear.

```
io.spawn(move |io| { let _ = handle(io, conn); })
// an anonymous struct { conn: Conn } implementing Entry<I>, with run(self, io) as the body
```

The language learns no trait by name. The feature is set out in full
in [owning closures](owning-closures.md).

## The trusted primitives

```
trait Entry<W> {                               // what a fiber runs
    type Out;
    fn run(self, y: &mut Yielder<W>) -> Out;
}

#[derive(!Discard)]
struct Fiber<W, R> { .. }                // a computation on its own stack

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

## The I/O traits

The standard library defines what a runtime offers as several small
traits. A function names the ones it uses.

```
trait Sleep {
    fn now(&mut self) -> Instant;
    fn sleep(&mut self, d: Duration) -> Result<(), Cancelled>;
}

trait Net {
    fn listen(&mut self, port: u16) -> Result<Listener, IoError>;
    fn accept(&mut self, l: &Listener) -> Result<Conn, IoError>;
    fn read(&mut self, c: &Conn, buf: &mut [u8]) -> (r: Result<usize, IoError>)
        gives(@(match r { Ok(n) => n <= buf.len(), Err(_) => true }));
    fn write(&mut self, c: &Conn, buf: &[u8]) -> Result<usize, IoError>;
    fn close(&mut self, c: Conn);
}

trait Fs { .. }                                // open, read_at, write_at, close

trait Spawn {
    fn spawn<F: Entry<Self, Out = ()>>(&mut self, f: F) -> Result<(), F>;
}

fn fetch<I: Net + Sleep>(io: &mut I, addr: Addr) -> Result<Page, IoError> { .. }
```

`Io` stands for all of them together. `Listener`, `Conn` and `File` are
plain handles defined by the standard library, not by a runtime; every
operation on them goes through `io`.

Contracts belong to the traits, so a proof about a library holds on
every runtime that implements them.

Dispatch is static. A release build specializes a library to the runtime
the program uses; there is no table of function pointers on the I/O path.

### Park and wake

Queues, channels and task-level locks need to suspend the current task
until another task says to continue. If each runtime had its own way, those
structures would be written once per runtime. So the primitive is standard.

```
trait Park {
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
trait Shared {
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
has no trait values. `Spawn` above therefore takes tasks that return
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

## Dense tasks: split stacks

A stack per task costs a page or more. Split stacks bring a parked task down
to about what a compiled state machine holds without moving any live
byte, so a buffer borrowed across a wait (finding 4) still needs no `Pin`.
They change how the compiler lays out frames and what a park saves. They
change nothing in the source language, the primitives or the traits above.

The figures below are from the fiber-compaction spike: hand-written
Cranelift code standing for compiled Proverb, a runtime in Rust, and Rust
`async`, monoio and Tokio for comparison, on a 2-vCPU VM. Nothing here has
been built in Proverb's compiler.

### Records

The compiler classifies every slot of a frame. A slot live across some call
that may suspend belongs to the frame's **record**. Every other slot,
including spills and saved registers, stays on the native stack as scratch.

- **Records are pushed on the task's own record stack**, which lives in the
  task's allocation and never moves. `rec_sp` is its top; it grows down.
- **The native stack is shared** by every task on a thread. When a task
  parks, every byte on it is dead except the **links**: each frame's saved
  frame pointer and return address, and the entry's few words.
- **A park saves only the links**, about 16 bytes per frame, by walking the
  frame-pointer chain. They go into the free part of the task's own record
  stack below `rec_sp`, so a parked task is one allocation. A resume
  writes them back. Records are never copied, so a borrow of a parent's
  buffer stays valid while the task is parked.

Within a record:

- **Slots never live across the same call share bytes.** This is
  register colouring applied to memory. With two buffers, each live at a
  different wait, sharing cut one record from 1,832 to 1,064 bytes, and
  made parks 14% faster.
- **One extent per call.** The record is ordered so that slots dying
  early sit nearest the callee. At each call, `rec_sp` sits just above the
  slots live across that call, so the callee's record reuses the bytes of
  slots dead there. A task then needs the largest extent plus callees
  along its deepest chain: the layout a Rust `enum` gives its largest
  variant, decided by liveness rather than by scope. In the spike's case (a
  2 KB buffer dead before a call whose callee needs 1.5 KB) the pair needs
  2,088 bytes, against 3,632 with one extent per function. Rust's future
  for the same code is 2,128 bytes with the buffer in its own block and
  3,680 without.
- **Recursion.** The record stack holds the deepest chain when a bound is
  declared. Otherwise it grows in chunks that are kept once allocated. Records
  never move between chunks. The check costs about 1.5 ns per call, and a
  chunk boundary crossed on every request about 21 ns.

### The contract between lowering, backend and runtime

**What a park may destroy.** A park may overwrite:

- every register;
- every native-stack byte except the links;
- every record-stack byte below the parked task's `rec_sp`.

It changes nothing else.

**Layout rules.** These are checked per function:

- **L1.** The slots live across a call are those read after it before being
  written, together with every slot whose address has been taken and which
  is still in scope after it.
- **L2.** Two slots live across a common call get disjoint bytes.
- **L3.** At each call that may push onto the record stack, `rec_sp` is
  the record's base plus that call's extent, and every slot live across the
  call lies at or above it. Between calls `rec_sp` may hold anything.

**Backend rule.** This is what the backend must guarantee:

- **B1.** No value is held in a register or a native spill slot across a
  call that may suspend. After the call, every value comes from the
  record, from the call's results, or from a constant recomputed after the
  call.
- **B2.** After such a call, the record's address is recomputed from the
  running task's `rec_sp`.
- **B3.** Native-stack slots are scratch between calls.

The spike enforces B1 on Cranelift in two ways:

- the lowering carries no value across such a call;
- a new block starts right after the call, so that Cranelift recomputes
  constants there.

Without the second, Cranelift kept a shared constant in a callee-saved
register across a suspension, and the result after the resume was wrong.
The spike's tests fill the callee-saved registers and the native stack
with garbage at every resume, so a violation fails every time.

The block split depends on how Cranelift happens to place constants, not
on anything it guarantees. A guarantee needs either:

- a calling convention under which such calls clobber every register,
  plus a check after register allocation that no spill slot is live
  across them; or
- a backend of Proverb's own.

Either way, B1 at the backend is an assumption, and it needs an entry in
[the trust model](TRUST.md) before split stacks are accepted.

**Proof.** A Lean model will prove the layout checker sound, not the
layout algorithm:

- **Model.** A small IR has slots, loads, stores, taking an address, and
  calls flagged as may-suspend. In its reference semantics every
  activation owns its slots. In its layout semantics every call may destroy
  what a park may destroy.
- **Claim.** A function whose layout passes the checker (L1 to L3, with B1
  and B2 as well-formedness of the IR) gives the same results as in the
  reference semantics, whatever a park writes.
- **Consequence.** The ordering heuristic can change freely, since it
  affects size and never safety. The compiler runs the same checker, with
  the model as its reference.

**Backends.** A C compiler gives no control over B1, so the C backend keeps
a native stack per task, as in [Stacks](#stacks). Split stacks need the
Cranelift or LLVM backend with the convention above.

### What was measured

| | Split stacks | Rust `async`, minimal executor | monoio | Tokio |
|---|---|---|---|---|
| Server, 16,000 connections: user CPU per request | 0.78 µs | 0.56 µs | 0.90 µs | 1.83 µs |
| Server: total CPU per request | 5.95 µs | 5.96 µs | 6.11 µs | 6.2 µs |
| Server: memory per connection | 4,356 B | 3,745 B | 4,277 B | 4,399 B |
| Parked task, chain 4 deep: memory | 1,842 B | 1,820 B | | |
| Park and resume, 100,000 tasks, chain 4 deep | 206 ns | 432 ns | | |

- **The rows come from different runs.**
  - The Tokio column of the server rows is from an earlier run, in which
    split stacks used 1.38 µs of user CPU.
  - The two server memory figures for Rust `async` and split stacks are
    each the median of their own run.
- **The server's handler code matters.** Its buffer loops were unrolled and
  vectorized by hand, which is what an optimizing backend would emit. With
  scalar loops, split stacks used 1.16 µs of user CPU.
- **A call that may suspend costs about 0.5 ns per frame**, for storing
  the live values in the record before the call and reloading them after.
- **Not explained: cold caches.** With 16,000 tasks in memory, an
  in-process benchmark of the same handler shows split stacks at about
  twice Rust `async`'s time per request. The best guess is one dependent
  cache miss per frame as the chain unwinds after a resume. Testing it needs
  hardware performance counters.

### Compaction in place

Split stacks replaced an earlier design that kept the native stack per
task and compacted it at a park:

- **Masks.** The compiler computes, for every call site, a mask of the
  frame's live bytes.
- **Eviction.** When another task needs the stack, the parked task's live
  bytes go to the heap.
- **Restore.** On resume, frames come back lazily, one per return, to
  their exact old addresses through a return barrier.

It is sound, and it suits a task that parks deep in a long-lived chain.
But a request server is its worst case. Each request builds new frames, so
every park copies the whole chain out and every unwind copies it back. On
the same server it used 2.67 µs of user CPU per request, against 1.38 µs
for split stacks with the same handler code.

### Ideas recorded, not decided

- Compile the same source to fibers in development builds, for faster
  compilation and readable stack traces, and to compiled state machines in
  release builds.

## Runtimes in the standard library

The traits need implementations beside them, or libraries are written
against whichever runtime becomes popular and the traits are bypassed.

| Runtime | What it does | Purpose |
|---|---|---|
| `Blocking` | Every operation is a blocking system call. No fibers; `spawn` runs the task to completion at once | Command-line programs use the same libraries with no scheduler |
| `Local` | Fibers on one OS thread, over epoll or kqueue | The default for servers until threads exist; the reference for the traits |
| `Sim` | Fibers on one thread with a virtual clock and an in-memory network, driven by a seed | Deterministic tests of whole systems under injected faults |

`Sim` follows from the design at no extra cost: every effect a library has
goes through `io`, so a simulated world is one more implementation.

Faster or more specialized runtimes (io_uring, one per core) are separate
libraries implementing the same traits.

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
| Idle task | About 2 KB | Often under 1 KB | A reservation of tens of MiB; about 8 KB resident, half of it page tables | About one page with packed reservations; with split stacks, close to Rust's |

The design is closest to Zig's. It differs in static dispatch, in checking
shared state and task completion, and in not offering compiled state
machines as an implementation.

What users of Zig's design have reported bears on this one:

- An `io` parameter on every function in a chain is argued to be function
  colouring by another name. The same is true here. The claim to make is
  "an argument, not a keyword", not "no colouring".
- The table of pointers is reported as measurable overhead. Static dispatch
  avoids it.
- Offering compiled state machines under the same trait is the part of
  Zig's design that is not finished. This design does not promise it.
- One large trait is awkward for programs that want part of it. Hence
  several small ones.

## What it does not give

- **Small tasks**, with a stack per task. A stack costs a page or more; a
  compiled state machine can be tens of bytes. Split stacks close most of
  the gap on the backends that support them.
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
2. **Syntax bound to a trait**, `async` and `await` or a `yield`. This
   is function colouring by keyword.
3. **A way to name the state type.** Each such function has its own
   anonymous type, so callers need opaque result types, and recursion needs
   boxing.
4. **Trait values.** A scheduler's queue holds tasks of different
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
| C1 | `move` closures that own their captures and implement a one-method trait | Yes. Needed here and for stored callbacks |
| C2 | Fibers: `Fiber`, `Yielder`, and their four trusted operations | Yes |
| C3 | Functions that wait take an `io` argument; there is no `async` keyword | Yes |
| C4 | A task is `!Discard`; cancellation is an error from the next wait | Yes |
| C5 | Several small I/O traits in the standard library, with park and wake among them | Yes |
| C6 | State shared between tasks is one user-chosen value lent by the runtime | Yes, until invariants exist |
| C7 | Stacks are library values: reserved virtual memory with a guard page | Yes |
| C8 | The standard library ships `Blocking`, `Local` and `Sim` | Yes |
| C9 | One OS thread at first | Yes, until threads are designed |
| C10 | Compiled state machines | Not now |
| C11 | Split stacks: records on a task's own record stack, one native stack per thread | Decided 2026-12-08: yes, as the fiber design for now, on backends that honour B1 |
| C12 | One record extent per call | Decided 2026-12-07: yes |
| C13 | The backend rule B1 to B3 as the starting contract | Decided 2026-12-07: yes |
| C14 | The Lean model proves the layout checker, not the layout algorithm | Decided 2026-12-07: yes |
| C15 | A slot whose address is taken is live at every later call in its scope; tightened only when that costs real bytes | Decided 2026-12-07: yes |
| C16 | The C backend keeps a native stack per task | Yes |

## Not done

- The contracts of the four primitives are sketched. `finished()` and the
  relation between a fiber's `resume` and its `Yielder` are informal.
- Fibers are not in the core calculus. The run-time semantics needs more
  than one stack and a step for the switch.
- Typed task results (`ResultOf`) are sketched.
- Combined bounds such as `I: Net + Sleep` and a trait that stands for
  several others are used here and not yet in the generics chapter.
- `select`, timeouts, and waiting on several tasks are not written.
- How `Blocking` treats `park` with nothing to wake it is not decided.
- The design with a stack per task is not measured. Split stacks and
  compaction in place were measured in the spike, not in Proverb's
  compiler. The other figures for other languages are from the sources
  below.
- The Lean model of the layout checker is not written.
- The calling convention that guarantees B1 is not chosen.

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
