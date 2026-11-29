# Async as a library

A study of whether concurrent I/O in the style of `async` can be a library
in Proverb, with a small extension to the language, in the way first-class
references are. Everything here is on paper.

## Findings

1. **Yes, with one language feature and four trusted primitives.** The
   feature is a closure that owns its captures. The primitives create a
   task with its own stack, resume it, suspend it, and take its result.
   Scheduling, I/O, timers, channels, `join` and `select` are library code.
2. **There are no `async` and `await` keywords and no coloured functions.**
   A function that may wait takes an `io` argument, as a function that may
   allocate takes an allocator. It is written as ordinary blocking code.
   Zig's current design makes the same choice.
3. **Second-class references are what make it checkable.** The shared
   scheduler state is lent to a task for exactly one run and is reached
   through an accessor, so the ordinary exclusivity rule stops a task from
   holding on to it across a suspension. No lifetimes are involved.
4. **A buffer on the task's stack may be borrowed across a wait.** This is
   the case that forces `Pin` in Rust. Here the stack does not move.
5. **Cancellation is cooperative.** A task is linear and must run to its
   end. Cancelling it makes its next wait return an error. This follows
   from having no unwinding.
6. **The cost is a stack per task.** That is more memory per task than
   Rust's compiled state machines. The stackless alternative is sketched at
   the end; it needs a much larger language feature.

## What has to be provided

| Need | Rust | Here |
|---|---|---|
| Pause a computation and resume it later | The compiler turns an `async fn` into a state machine | A task runs on its own stack and switches away |
| Wait for I/O without blocking the thread | `Future::poll` and a waker | A method on `io` that registers interest and suspends |
| Run many tasks | An executor | A scheduler, in the library |
| Share state between tasks | `Send`/`Sync`, `Arc`, `Mutex` | One world, lent to whichever task is running |
| Stop a task | Drop its future at an `.await` | Ask it; its next wait returns `Err(Cancelled)` |

## The trusted primitives

```
struct Stack { .. }                                // a region of memory with a guard page
impl Stack {
    fn new<a: AllocId, A: Allocator<a>>(alloc: &mut A, size: usize) -> Option<Stack>
}

interface Entry<W> {                               // what a task runs
    type Out;
    fn run(self, y: &mut Yielder<W>) -> Out;
}

struct Fiber<W, R>: !Discard { .. }                  // a computation on its own stack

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
accessor: it yields a place rooted in `y`, and the borrow of `y` lasts as
long as that place is in use. `y.suspend()` needs `&mut y`. So a use of the
world and a suspension cannot overlap, by the exclusivity rule alone.

```
let w = y.world();              // rejected anyway: a borrow is not a value
y.world().ready.push(id);       // the borrow of y ends with this statement
y.suspend();                    // accepted: y is free again
```

Meanwhile, on the other side, the scheduler's `&mut world` is held by the
`resume` call for exactly as long as the fiber runs. So at every moment the
world has one user.

**Facts about the world do not survive a suspension.** `suspend` takes
`&mut y`, so after it the checker knows nothing about what `y.world()`
holds except what the world's type guarantees. An invariant on the world is
a proof field of it, re-established by whoever changes it. That is the
whole treatment of shared state; no new logical machinery is needed.

**A fiber cannot be dropped half-run.** Its stack may hold values that need
dropping, linear values, and open places. There is no unwinding to deal
with them. So `Fiber` is linear and the only way to end one is `finish`,
which needs it to have run to completion.

## The library

`Io` is the world plus the yielder, and what tasks are written against.

```
struct Runtime { ready: Vec<Fiber<World, ()>>, world: World }

struct World {
    reactor: Reactor,              // epoll, kqueue or io_uring, through trusted C imports
    timers: TimerHeap,
    spawned: Vec<Fiber<World, ()>>,
    wake: Vec<TaskId>,
}

impl Runtime {
    fn run<F: Entry<World>>(&mut self, main: F) -> F::Out {
        // resume ready fibers in turn; when none is ready, block in the reactor;
        // move newly spawned fibers into the ready list; finish the finished ones
        ..
    }
}

struct Io { y: Yielder<World>, id: TaskId, cancelled: bool }

impl Io {
    fn read(&mut self, c: &Conn, buf: &mut [u8]) -> Result<usize, IoError> {
        loop {
            match try_read(c, buf) {                           // non-blocking read
                Ready(n) => return Ok(n),
                WouldBlock => {
                    self.y.world().reactor.want_read(c, self.id);
                    self.y.suspend();
                    if self.cancelled { return Err(Cancelled); }
                }
            }
        }
    }

    fn spawn<F: Entry<World>>(&mut self, f: F) -> Result<(), F> { .. }   // pushes a new fiber onto world.spawned
    fn sleep(&mut self, d: Duration) -> Result<(), IoError> { .. }
}
```

A server reads as blocking code:

```
fn serve(io: &mut Io, port: u16) -> Result<(), IoError> {
    let listener = io.listen(port)?;
    loop {
        let conn = io.accept(&listener)?;                  // waits; other tasks run
        let _ = io.spawn(move |io| { let _ = handle(io, conn); });
    }
}

fn handle(io: &mut Io, conn: Conn) -> Result<(), IoError> {
    let mut buf = [0u8; 4096];                             // on this task's stack
    loop {
        let n = io.read(&conn, &mut buf)?;                 // borrowed across the wait
        if n == 0 { return Ok(()); }
        io.write_all(&conn, &buf[..n])?;
    }
}

fn main() {
    let mut rt = Runtime::new();
    rt.run(move |io| { let _ = serve(io, 8080); });
}
```

Compared with the same program in Rust: no `async`, no `.await`, no `Pin`,
no `Send` bound on the task, and the read buffer is an ordinary local.

## The language feature: closures that own their captures

`io.spawn` keeps its closure after the call returns, which a Proverb
closure may not do today. A closure that captured a borrow could not be
kept, but one that captured only values is just a struct with a method.

**Proposal.** A closure literal written `move |params| body` captures by
value only. Where a type parameter bounded by an interface with exactly one
method is expected, it becomes an anonymous struct whose fields are its
captures and which implements that interface. It is an ordinary value: it
may be stored, moved, and returned. It is linear if it captured anything
linear.

```
io.spawn(move |io| { let _ = handle(io, conn); })
// an anonymous struct { conn: Conn } implementing Entry<World>, with run(self, io) as the body
```

The language learns no interface by name. This is also the feature the
specification lists as "escaping closures", needed for callbacks stored in
data structures.

## What it does not give

| | Rust `async` | Tasks with stacks |
|---|---|---|
| Memory per task | The size of its state, often under a kilobyte | A stack: kilobytes at least, fixed when the task is created |
| Deep recursion in a task | Limited by the heap | Limited by the stack size chosen; overrun hits the guard page and aborts |
| Cancel by dropping | Yes, at any `.await` | No; cancellation is an error returned from the next wait |
| Borrow across a wait | Needs `Pin` | Works |
| A blocking C call inside a task | Blocks the executor thread | The same |
| Function colouring | `async` on every function in the chain | An `io` argument on every function in the chain |
| Targets | Any | Needs a context switch for each architecture; not WebAssembly |

Tasks run on one OS thread. Moving a task between threads needs the
thread-bound marker that threads in general are waiting for.

## The stackless alternative

Rust's form, where a function that can wait is compiled into a state
machine, would need the compiler to do that transformation. That is a
generator feature in the language, with the `await` syntax bound to an
interface; only the executor would be library code.

Two things about Proverb would make it simpler than in Rust, and are worth
recording even though this note does not propose it:

- **No pinning.** A `&mut x` passed to a function that waits could be
  defined as moving `x` into the callee's state and moving it back when the
  callee finishes. That is already what `&mut` means
  (`values.modes.meaning`). No state would point into itself, so a
  suspended computation would be an ordinary movable value.
- **Cancel-safety would be a type property.** A suspended computation that
  holds a linear value across a wait is itself linear, so it could not be
  dropped. Rust documents this property by convention.

It is a larger feature than everything else in this note together, and the
programs it enables are the same ones. It could be added later for programs
that need millions of tasks.

## Decisions needed

| # | Decision | Recommendation |
|---|---|---|
| C1 | `move` closures that own their captures and implement a one-method interface | Yes. Needed here and for stored callbacks |
| C2 | Tasks with their own stacks: `Stack`, `Fiber`, `Yielder`, and their four trusted operations | Yes |
| C3 | Functions that wait take an `io` argument; there is no `async` keyword | Yes |
| C4 | A task is linear; cancellation is an error from the next wait | Yes |
| C5 | One OS thread at first | Yes, until threads are designed |
| C6 | Compiled state machines | Not now |

## Not done

- The contracts of the four primitives are sketched, not complete. In
  particular `finished()` and the relation between a fiber's `resume` and
  its `Yielder` are informal.
- Fibers are not in the core calculus. The run-time semantics needs more
  than one stack and a step for the switch.
- `select`, `join`, channels and timers are named, not written.
- No measurement of anything.
