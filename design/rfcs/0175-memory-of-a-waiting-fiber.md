# RFC 0175: The memory of a waiting fiber

- **Status:** accepted
- **Issue:** issues/memory-of-a-waiting-fiber.md
- **Supersedes:** none

## Summary

This RFC says how a function that may wait is compiled, so that a waiting fiber keeps only what it still needs. Such a function
is cut in pieces, one after each call that may wait. What has to outlive the call lies in the fiber's own block of memory, together with the
address of the piece that goes on afterwards. So when a fiber waits, nothing of it is on the thread's stack and nothing has to be copied.

Nothing changes in the source language. Accepting this authorizes chapter 175 and the build of milestone 3 of
[RFC 0150](0150-waiting-and-fibers.md), and lets `std::fiber` exist on every target.

It takes the place of an older draft, RFC 0021 "Split-stack task records" (PR 124, never accepted), which kept ordinary calls and copied the
return addresses of every frame at a wait. The rules on which values may share memory began as that draft's. Their proof in Lean (PR 111) is extended
in a PR of its own, `lean/Proverb/FiberFrame.lean`, to the frames of cut functions.

What has run: a trial of this and of the alternatives, written by hand in LLVM's, Cranelift's and C's terms, and the Lean proof. Nothing is in the compiler.

## Motivation

```proverb-loose
fn serve(conn: &mut Conn, count: u32) -> Result<u32, IoError> needs(&mut Suspend) {
    let mut request = [0u8; 2048];
    conn.read(&mut request)?;        // may wait
    let size = parse(&request);
    let mut reply = [0u8; 1024];
    fill(&mut reply, size);
    conn.write(&reply)?;             // may wait
    Ok(count + 1)
}
```

A server has one such fiber for each connection, and most of them wait. With a stack for each, every one keeps at least a page of 4 KB. Here a fiber
needs `count`, `conn`, and either `request` or `reply`. Those two can use the same bytes.

They can, although both are lent, because a loan that is made for one call ends when the call returns. `request` is needed for the last time by `parse`,
and `reply` is first written after it.

`parse` and `fill` can't wait, so they are compiled as always and use the thread's stack.

## Design

### Cutting

`serve` becomes three pieces. In terms of C, with `f` the start of its frame in the fiber's block:

```c
piece serve(f, conn, count)   { f->conn = conn; f->count = count; g = after(f); g->next = serve_2; jump read(g, conn, f->buf); }
piece serve_2(f, result)      { ...parse, fill...                               g->next = serve_3; jump write(g, f->conn, f->buf); }
piece serve_3(f, result)      { ...                                              jump f->next(caller's frame, count + 1); }
```

A call is a jump to the callee, after the address of the next piece is written to memory. A return is a jump to that address. A wait stores one
address, the one to go on at, and jumps to the scheduler. Waking up jumps to it.

A function is cut if it can be set aside, which its type says: the type of a parameter, or of an entry of its `needs`, reaches `Suspend`. "Reaches" is the relation that decides `Send` (`types.class.send`), so it
goes through fields, a closure's captures and what a `Box` holds. A function that takes only `&mut Locked<A>` isn't cut, since a wait under a lock stops the thread in any case (`suspend.where`). A
function pointer has the same information in its type. All other functions are compiled as they are now. A thread and a fiber run the same code. There is no second version for threads.

**Generic functions.** `fn twice<F: FnMut()>(f: &mut F)` may wait for some closures and not for others. A release build makes one version for each `F` anyway. A development build compiles
the body once for all `F` and passes it a table of `F`'s functions. With this RFC there are up to two such bodies:

- One for type arguments that don't reach `Suspend`. This is today's.
- One for all others, made only if a caller needs it. In it every abstract type that may stand for one that reaches `Suspend` is treated as if it did, and its functions are called as waiting ones. Those
  that don't wait get a small adapter in the table.

So it doesn't matter how many type parameters there are or which of them wait, and a program without waits compiles nothing twice. Only type parameters with `?Send`, closures and associated types can reach a `Suspend`,
since it isn't `Send` itself.

**Trait values.** An `Any` whose bound says `?Send` hides whether its type reaches `Suspend`. Code that opens one treats it as in the second body. A method with type parameters of its own has two entries in every
table, one for each body.

**A function that isn't cut but calls one that is**, for example with an `Any` of its own making, runs the small loop that C uses (below). No `Suspend` can be in reach there, so nothing below that loop waits.

### On each backend

- **LLVM:** a tail call (`musttail`). It asks that both functions have the same list of parameters, so all pieces have one: the frame's address, the end of the block, and a fixed number of words. Those that a
  piece doesn't use are left undefined and cost no instruction. The convention is `preserve_none`, which puts them in registers and saves none, on x86-64 and aarch64, and `tailcc` where LLVM lacks
  that. A target without tail calls uses the loop described for C.
- **Cranelift:** `return_call_indirect` with its `tail` convention.
- **C:** a compiler that has `musttail` uses it. For any other, a piece returns the next one to a loop. This is plain C and works on every target,
  at twice the price of a call.

No assembly is needed and no stack is ever switched.

An optimizer may keep the address of the current thread's data over a call. A fiber of a pool may wake on another thread, so a piece always asks for it anew and it is never stored in a frame.

### Memory

A frame is on the fiber's block from its call to its return, and never moves. That is what lets `&mut request` be lent across a wait. An argument or a result that is too large for registers
(more than four words, RFC 0129) is passed by its address and lies in the caller's frame, below the callee's.

The first block has a fixed small size. Nothing more is taken before it is needed:

1. A function tests at its entry whether its frame fits, together with the first word of a callee's frame, so that writing the next piece's address needs no test.
2. If not, it takes a further block. Its return then goes through a piece that hands the block back.
3. The fiber keeps that empty block, and the next call that doesn't fit takes it. It keeps one at most. If the next frame needs a larger one, the kept one is freed.
4. If the fiber waits while a block is kept, the block is freed. So a waiting fiber holds only the blocks that have frames in them.

Without step 3, a loop whose calls cross the end of a block would take and free one each time. Go left its segmented stacks for that reason.

A plain thread has a block of its own and follows the same steps, but keeps its empty block when it waits. There the lowest wait stops the thread instead of jumping to a scheduler.

The test may be left out only for a function that calls through no pointer and in no circle, where the compiler has added up the largest frames below it and the caller has tested for the sum. For callers that haven't,
such as those through a pointer or a table, the function has a second entry that tests.

Two variables may share bytes if they are never needed at once. A mistake here would quietly corrupt a value, so the compiler doesn't trust its own layout. Each one is
checked by a small checker, whose rules are proved in Lean to be enough (`sound` in `lean/Proverb/FiberFrame.lean`). A rule that only looks at calls would be
wrong:

```text
store a        call        load a
store b        load a      call        load b
```

No call has both `a` and `b` alive across it, and yet `store b` would destroy `a` if they shared bytes. So the checker looks at each write too.

It also looks at calls that can't wait, for what they may write through a reference:

```text
load key       store tag       wipe(&mut key)       wait       load tag
```

`key` isn't read after `tag` is written, and still `tag` can't have its bytes. Two variables that are lent to the same call can't share bytes either, even if nobody reads them afterwards: in `let _ = transform(big)` the function would write its
result over its argument while it still reads it. And the address of the caller's next piece is a variable that every return reads.

### C in between

C's frames can't be left. So where C calls a Proverb function that may wait, an ordinary entry around it runs a loop until the function has returned, and the thread waits meanwhile, as RFC 0150 says. The entry
puts the function's first frame in a block that is empty: the one that the thread has kept, or a new one, which it then keeps. So the entry needn't know how far a block
below C's frames is in use, and works on a thread that C made.

A call from Proverb to a function of C, also through a pointer to one, is always an ordinary call. If the imported function lists `&mut Suspend`, the piece calls std's code for helper threads (`suspend.foreign`), and that waits as
any other function does.

### What a debugger sees

The thread's stack shows only the piece that runs now. The callers are in the fiber's block. The compiler writes a table that gives, for each piece, its function, its line and where its caller's
frame starts. An abort uses it to print the callers. For `gdb` and `lldb` there will be a script that reads it. This
table is the price of the design that a user can notice.

## Measurements

One program by hand in each design: a loop goes through four calls and then waits. x86-64, one thread
of a 4-core virtual machine.

| 100,000 fibers | wait and wake | memory of each, with bookkeeping | the four calls if nothing waits |
|---|---|---|---|
| **cut, LLVM** | 12.5 ns | 246 B | 9.1 ns |
| cut, Cranelift | 13.6 ns | 246 B | 9.9 ns |
| cut, plain C with a loop | 17.6 ns | 246 B | 19.3 ns |
| ordinary calls, return addresses copied (RFC 0021's draft) | 25.7 ns | 290 B | 12.8 ns |
| a stack for each fiber | 58 ns | 4,143 B | 6.5 ns |
| Rust `async`, boxed | 17.2 ns | 272 B | 8.3 ns |
| Go | 512 ns | 2,755 B | not comparable |

- The times of the first five rows were taken with frames that had some unused bytes, more of them with copied addresses. The memory was counted again without them. The LLVM versions of the first and fourth row were also timed
  again, at 11 and 22 ns. For Cranelift and C the memory is that of the same frames, not measured again.
- The trial's pieces had lists of parameters that fit each call. That one list for all makes no extra instruction was seen in the code for x86-64 and aarch64, not timed.
- A block that is too small, so that another is fetched and given back in each round, adds 7 ns. The kept block, which avoids this, was not part of the trial.
- A CPU predicts returns with a small stack of its own, which these jumps don't use. It matters only for functions that may wait and are called from many places in no
  regular order: one called from 64 places at random took 22 ns in place of 15.
- A program that starts no fiber pays too: 9.1 ns in place of 6.5 for these four calls, and 19.3 in plain C with a loop. Only functions that may wait pay it.
- Not measured: ARM (the code was read, not run), several threads, real I/O.

## Rules

| Rule | Examples |
|---|---|
| `fiber.memory` | `litmus-packages/fibers/deep-calls-that-wait.accept.json` |
| `fiber.cut` | `litmus-packages/fibers/value-kept-across-a-wait.accept.json` |
| `fiber.cut.which` | `litmus-packages/fibers/wait-behind-a-function-pointer.accept.json`, `litmus-packages/fibers/generic-that-waits-for-one-type.accept.json`, `litmus-packages/fibers/two-closures-of-which-one-waits.accept.json`, `litmus-packages/fibers/closure-that-waits-behind-a-trait-value.accept.json` |
| `fiber.cut.entry` | `litmus-packages/fibers/exported-function-that-waits.accept.json`, `litmus-packages/fibers/hidden-type-that-does-not-wait.accept.json` |
| `fiber.frame` | `litmus-packages/fibers/value-kept-across-a-wait.accept.json`, `litmus-packages/fibers/large-argument-and-result.accept.json` |
| `fiber.frame.grow` | `litmus-packages/fibers/wait-in-a-recursion.accept.json`, `litmus-packages/fibers/loop-of-deep-calls.accept.json` |
| `fiber.frame.write` | `litmus-packages/fibers/two-values-across-two-waits.accept.json` |
| `fiber.frame.lent` | `litmus-packages/fibers/value-kept-across-a-wait.accept.json`, `litmus-packages/fibers/wipe-after-the-last-read.accept.json` |
| `fiber.frame.check` | `litmus-packages/fibers/two-values-across-two-waits.accept.json` |
| `fiber.trace` | `litmus-packages/fibers/abort-below-a-wait.accept.json` |

`fiber.memory` is a rule of chapter 150. What changes is that a fiber may keep a block it is done with until its next wait. The others are new.

Of the text of RFC 0150, which stays as it was accepted, this RFC replaces:

- "gives it back when they return" (Memory): the last block may be kept until the next wait.
- "A target without a switch has no `std::fiber` until it gets one, and naming it there is an error" (build step 3): there is no switch, and every target has `std::fiber`.
- "A program that starts no fiber pays one check of a thread's own pointer at each wait" (Interactions): it also pays for the calls, as measured above.

None has a refused example. The rules are about the code that the compiler makes, and refuse a layout, never a program. Refused layouts are in
the tests of the Lean model.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None in the source. A function's type decides how it is called, as its `&mut Suspend` is already part of it |
| Contracts, logic and proofs | None |
| Ownership and permissions | The checker relies on the existing rule that a reference doesn't outlive what it refers to |
| Erasure and runtime behavior | Whether a function may wait is read before permissions are erased. Functions that may wait are inlined by our own pass, before they are cut |
| Generics | `gen.compile` and `elab.dictionary` stay as they are worded. A shared body may exist in more than one version, as above |
| Modules, compilation and caching | Cutting and checking go one function at a time |
| C interoperability | An exported function that may wait gets an ordinary C entry around it |
| Diagnostics | A layout that fails its check is a defect of the compiler and is reported as one |
| Trust model and Lean model | Below |

The older draft had to trust that a backend keeps nothing in a register or on the stack across a call. That falls away, since a piece is a
function of its own and gets nothing but its arguments.

`design/TRUST.md` changes in the row `trusted.fibers`. "The switch between fibers" becomes "the cutting of functions that may wait, the jump into and out of a waiting fiber", and the claim gets: the pieces do what the checked function says; caller and callee agree on whether a function is cut; a callee and
the piece that gives a block back hand on the address of the caller's frame; and nothing writes in a frame but what the rules allow. A violation would show in runs on every
backend against the interpreter, with garbage written at each wait to all bytes that the rules call free.

The Lean model (`FiberFrame.lean`) has one function, before it is cut. A call that may wait destroys every register and every byte that the rules leave to the callee. One that can't wait destroys
what is lent. `sound` says that a function whose frame passes the check does nothing that it couldn't do with separate memory for each variable. A call is one step there. That variables lent to the same call are apart from each other and from
the callee's frame, while the callee runs, is stated beside it (`lent_apart`, `lent_below`). Not in the model: taking and freeing blocks, and the choice of which functions are cut.

## Alternatives

- **Ordinary calls, and copying each frame's return address at a wait.** Twice the time per wait. It relies on conventions in which a callee saves no register and on a check after register
  allocation, and C can't do it at all.
- **A stack for each fiber.** The fastest calls and no work in the compiler. It keeps a page for each fiber, and needs assembly for every target.
- **A state machine for each function, as Rust's `async` makes.** It is close in speed and size. Rust puts a callee's state inside its caller's, so its size must be known: recursion
  needs a box, and a lent variable needs `Pin`.
- **Two versions of each function, one for threads.** Plain threads would have ordinary returns, at the price of compiling twice.

## Prior art

- Compilers for Scheme and ML cut functions in this way, as "continuation-passing style". Chicken Scheme and Standard ML of New Jersey do so for all functions.
- Swift's `async` functions are cut at each wait by LLVM's "async" lowering of coroutines, and keep their frames in memory that belongs to the task. This is the closest
  relative.
- GHC compiles Haskell in this way too: a thread's stack is a chain of blocks on the heap, and its LLVM code is split at each point a call returns to.
- Go has a stack for each goroutine and copies it to a larger one when it is full, which moves variables. Lent variables in Proverb must not move. Before that, Go
  had stacks of several segments, and gave them up because of loops at the end of a segment.
- Checking a compiler's result in place of proving the compiler is known as translation validation, and CompCert does it for register allocation.

## Unresolved questions

None that blocks the build. The owner chose cutting over copying and full stacks on 2026-12-27 (`issues/memory-of-a-waiting-fiber.md`).

The size of the first block isn't fixed here. It will be set by measurements on real programs.

**Build.**

1. The checker in Rust, compared with the Lean one on random functions and layouts.
2. Cutting, on Cranelift and C first, then on LLVM.
3. Blocks that grow, and the table of callers.
4. Tests on each backend: a run with garbage in all free memory at each wait, a `ThreadLocal` and a C function that depends on its thread right before and after a wait, and 100,000 waiting
   fibers that take no more memory than as many goroutines.
