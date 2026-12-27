# RFC 0175: The memory of a waiting fiber

- **Status:** draft
- **Issue:** issues/memory-of-a-waiting-fiber.md
- **Supersedes:** none

## Summary

This RFC says how a function that may wait is compiled, so that a waiting fiber keeps only what it still needs. Such a function
is cut in pieces, one after each call that may wait. What has to outlive the call lies in the fiber's own block of memory, together with the
address of the piece that goes on afterwards. So when a fiber waits, nothing of it is on the thread's stack and nothing has to be copied.

Nothing changes in the source language. Accepting this authorizes chapter 175 and the build of milestone 3 of
[RFC 0150](0150-waiting-and-fibers.md), and lets `std::fiber` exist on every target.

It takes the place of an older draft, RFC 0021 "Split-stack task records" (PR 124, never accepted), which kept ordinary calls and copied the
return addresses of every frame at a wait. The rules on which values may share memory are that draft's, and so is their proof in Lean (PR 111).

What has run: a trial of this and of the alternatives, written by hand in LLVM's, Cranelift's and C's terms. Nothing is in the compiler.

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

A function is cut if it can wait, which its type says: it takes `&mut Suspend`, or `&mut Locked<A>`, or something that holds one. This goes by the function after
its type parameters are filled in. A call through a pointer or a trait value has the same information in the pointer's type, so the caller always knows which kind of
call it makes. All other functions, and all calls to them, are compiled as they are now.

There is one version of each function. A plain thread has a block of its own, on which its waiting functions keep their frames, and there the
lowest wait stops the thread instead of jumping to a scheduler.

### On each backend

- **LLVM:** a tail call (`musttail`) with the convention `preserve_none`, which puts arguments in registers and saves none.
- **Cranelift:** `return_call_indirect` with its `tail` convention.
- **C:** a compiler that has `musttail` uses it. For any other, a piece returns the next one to a loop. This is plain C and works on every target,
  at twice the price of a call.

No assembly is needed and no stack is ever switched. So RFC 0150's note that a target without a switch has no `std::fiber` falls away.

### Memory

A frame is on the fiber's block from its call to its return, and never moves. That is what lets `&mut request` be lent across a wait. The first block has a fixed
small size. A function whose frame doesn't fit gets a further block at its call, and its return goes through a piece that gives the block back.
The compiler leaves the test out where it knows that the block is big enough.

A loop whose calls cross the end of a block would take and give back a block each time. Go left its segmented stacks for that
reason. So a fiber that runs keeps the last block it is done with, and the next call that needs one takes it. At a wait, a
block that is kept in this way and not used is given back, so a waiting fiber holds only what its frames need.

Two variables may share bytes if they are never needed at once. A mistake here would quietly corrupt a value, so the compiler doesn't trust its own layout. Each one is
checked by a small checker, whose rules are proved in Lean to be enough (`sound` in the model of PR 111). A rule that only looks at calls would be
wrong:

```text
store a        call        load a
store b        load a      call        load b
```

No call has both `a` and `b` alive across it, and yet `store b` would destroy `a` if they shared bytes. So the checker looks at each write too.

### C in between

If C calls a Proverb function that may wait, C's frames are on the thread's stack and can't be left. There the entry runs a loop of its own until the function
has returned, and the thread waits meanwhile, as RFC 0150 says.

### What a debugger sees

The thread's stack shows only the piece that runs now. The callers are in the fiber's block. The compiler writes a table that gives, for each piece, its function, its line and where its caller's
frame starts. An abort uses it to print the callers. For `gdb` and `lldb` there will be a script that reads it. This
table is the price of the design that a user can notice.

## Measurements

One program by hand in each design: a loop goes through four calls and then waits. x86-64, one thread
of a 4-core virtual machine.

| 100,000 fibers | wait and wake | memory of each | the four calls if nothing waits |
|---|---|---|---|
| **cut, LLVM** | 12.5 ns | 246 B | 9.1 ns |
| cut, Cranelift | 13.6 ns | 246 B | 9.9 ns |
| cut, plain C with a loop | 17.6 ns | 246 B | 19.3 ns |
| ordinary calls, return addresses copied (RFC 0021's draft) | 25.7 ns | 290 B | 12.8 ns |
| a stack for each fiber | 58 ns | 4,143 B | 6.5 ns |
| Rust `async`, boxed | 17.2 ns | 272 B | 8.3 ns |
| Go | 512 ns | 2,755 B | not comparable |

- A block that is too small, so that another is fetched and given back in each round, adds 7 ns. The kept block, which avoids this, was not part of the trial.
- A CPU predicts returns with a small stack of its own, which these jumps don't use. It matters only for functions that may wait and are called from many places in no
  regular order: one called from 64 places at random took 22 ns in place of 15.
- Not measured: ARM (the code was read, not run), several threads, real I/O.

## Rules

| Rule | Examples |
|---|---|
| `fiber.memory` | `litmus-packages/fibers/deep-calls-that-wait.accept.json` |
| `fiber.cut` | `litmus-packages/fibers/value-kept-across-a-wait.accept.json` |
| `fiber.cut.which` | `litmus-packages/fibers/wait-behind-a-function-pointer.accept.json` |
| `fiber.frame` | `litmus-packages/fibers/value-kept-across-a-wait.accept.json` |
| `fiber.frame.grow` | `litmus-packages/fibers/wait-in-a-recursion.accept.json` |
| `fiber.frame.write` | `litmus-packages/fibers/two-values-across-two-waits.accept.json` |
| `fiber.frame.lent` | `litmus-packages/fibers/value-kept-across-a-wait.accept.json` |
| `fiber.frame.check` | `litmus-packages/fibers/two-values-across-two-waits.accept.json` |
| `fiber.trace` | `litmus-packages/fibers/wait-in-a-recursion.accept.json` |

`fiber.memory` is a rule of chapter 150. What changes is that a fiber may keep a block it is done with until its next wait. The others are new.

None has a refused example. The rules are about the code that the compiler makes, and refuse a layout, never a program. Refused layouts are in
the tests of the Lean model.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None in the source. A function's type decides how it is called, as its `&mut Suspend` is already part of it |
| Contracts, logic and proofs | None |
| Ownership and permissions | The checker relies on the existing rule that a reference doesn't outlive what it refers to |
| Erasure and runtime behavior | Whether a function may wait is read before permissions are erased. Functions that may wait are inlined by our own pass, before they are cut |
| Modules, compilation and caching | Cutting and checking go one function at a time |
| C interoperability | An exported function that may wait gets an ordinary C entry around it |
| Diagnostics | A layout that fails its check is a defect of the compiler and is reported as one |
| Trust model and Lean model | The two entries below. The model of PR 111 stays as it is, but for what it says it assumes |

The older draft had to trust that a backend keeps nothing in a register or on the stack across a call. That falls away, since a piece is a
function of its own and gets nothing but its arguments. What stays trusted:

| ID | Assumption | What would detect a violation |
|---|---|---|
| `assumed.cut` | The pieces do what the checked function says, with its variables' scopes and loans as the source has them | Runs on every backend against the interpreter |
| `assumed.fiber-block` | The runtime writes to a fiber's block only what the rules allow | Tests that fill all free parts of a block with garbage at each wait |

## Alternatives

- **Ordinary calls, and copying each frame's return address at a wait.** Twice the time per wait. It relies on conventions in which a callee saves no register and on a check after register
  allocation, and C can't do it at all.
- **A stack for each fiber.** The fastest calls and no work in the compiler. It keeps a page for each fiber, and needs assembly for every target.
- **A state machine for each function, as Rust's `async` makes.** It is close in speed and size. Rust puts a callee's state inside its caller's, so its size must be known: recursion
  needs a box, and a lent variable needs `Pin`.
- **Two versions of each function, one for threads.** Plain threads would have ordinary returns, at the price of compiling twice.

## Prior art

- Compilers for Scheme and ML cut functions in this way, as "continuation-passing style". Chicken Scheme and Standard ML of New Jersey do so for all functions.
- LLVM's coroutines have a "returned continuation" form for Swift, whose `async` functions are cut at each wait and keep their frames in a block that belongs to the task. This is the closest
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
