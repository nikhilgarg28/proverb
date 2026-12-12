# RFC 0021: Split-stack task records

- **Status:** draft
- **Issue:** issues/split-stack-fibers.md
- **Supersedes:** none

## Summary

Fix how a function is compiled when tasks use split stacks: which values
go into a record on the task's own stack, what a suspension may destroy,
and the conditions a layout must pass. The compiler checks every layout
with a checker whose soundness is proved in Lean, so the layout algorithm
is not trusted. Three assumptions about the backend and the runtime enter
the trust model.

Accepting this RFC authorizes the rules of
[chapter 25](../../spec/25-task-records.md), the trust entries below, and
the build of the checker. It does not accept fibers themselves, which
remain proposed in [async](../async.md) (C1 to C10), and it does not
decide C16. It records the owner's decisions C11 to C15 and the four
decisions of `issues/split-stack-layout-checker.md`.

What has been run: the fiber-compaction spike, outside Proverb's compiler,
and the Lean model `lean/Proverb/SplitStack.lean` in pull request 111,
whose theorem `sound` is proved. No rule here is implemented in the
compiler.

## Motivation

A task with a native stack of its own costs a page or more while parked. A
request server holds one parked task per connection, so the stack decides
its memory. [Dense tasks](../async.md#dense-tasks-split-stacks) measured
the alternative: 4,356 bytes per connection against 3,745 for Rust
`async` on the same server, with no value moving, so a buffer borrowed
across a wait needs no `Pin`.

The saving comes from two slots sharing bytes when they are never needed
at once, and from a callee reusing the bytes of slots dead at its call. A
wrong layout then silently corrupts a value across a suspension. In this
function, `request` is dead after the first wait and `reply` is written
only after it, so they may share bytes; `count` is needed throughout and
may share with neither:

```proverb
fn serve(io: &Io, count: u32) -> u32 {
    let mut request = [0u8; 2048];
    io.read(&mut request);        // may suspend
    let size = parse(&request);
    let mut reply = [0u8; 1024];
    fill(&mut reply, size);
    io.write(&reply);             // may suspend
    count + 1
}
```

## Design

**Records.** Each slot live across a call goes into the function's record
on the task's record stack. Records never move (`task.record.fixed`). The
native stack is shared by every task of a thread, and a park saves only
each frame's saved frame pointer and return address.

**What a call may destroy** is `task.park.writes`: every register, the
native stack other than those links, the record at or past the call's
extent, and slots lent by the caller.

**The checker is a translation validator.** The compiler computes a
layout and a certificate of liveness however it likes. The checker tests
local conditions at each instruction and computes no fixed point
(`task.check`). A wrong certificate is rejected by `task.cert.flow`,
`task.cert.whole` and `task.cert.entry`, so the analysis that produced it
is not trusted.

**Overlap is forbidden at a write, not only at a call.**
`task.layout.store` covers a store by the function, and
`task.layout.lent` a write by a callee through a lent address. A rule
about calls alone is unsound. Two slots can each be live across one call,
neither across both, and both be live between the calls:

```text
store s0        call        load s0
store s1        load s0     call        load s1
```

No call has both live across it, yet `store s1` on shared bytes destroys
`s0` before its last load.

**Extents.** `task.layout.extent` lets a callee's record start where the
slots live across the call end, so it reuses the bytes of slots dead
there.

**Loans.** A lent slot counts as live at every later call until a scope
instruction ends its scope (`task.scope`). This is the conservative rule
of C15. It costs bytes only when a slot is lent early and another slot
could otherwise have shared with it afterwards.

**Calls.** `task.call.registers` makes every call a point where nothing
survives outside the record. The lowering carries no value across a call,
the calling convention makes the callee preserve nothing, and a check
after register allocation finds no spill slot live across the call.
`task.call.record` says how the record is found again.

**The proof.** The model gives one function two semantics. In the
reference, every slot has storage of its own and a call changes only lent
slots. In the layout semantics, slots share a record and every call
destroys what `task.park.writes` allows. `sound` proves that a function
passing the checker has no layout trace that is not a reference trace:
the same calls, arguments, lent contents, results and return value. Every
call is treated as able to suspend, so recursion and a growable record
stack need no separate argument.

## Rules

| Rule | Examples |
|---|---|
| `task.record.fixed` | `litmus/task-records/lent-buffer.accept.prvb` |
| `task.park.writes` | `litmus/task-records/lent-buffer.accept.prvb` |
| `task.cert.flow` | `litmus/task-records/between.accept.prvb` |
| `task.cert.whole` | `litmus/task-records/lent-buffer.accept.prvb` |
| `task.cert.entry` | `litmus/task-records/between.accept.prvb` |
| `task.scope` | `litmus/task-records/lent-buffer.accept.prvb` |
| `task.layout.store` | `litmus/task-records/between.accept.prvb` |
| `task.layout.lent` | `litmus/task-records/lent-buffer.accept.prvb` |
| `task.layout.extent` | `litmus/task-records/between.accept.prvb` |
| `task.call.registers` | `litmus/task-records/between.accept.prvb` |
| `task.call.record` | `litmus/task-records/between.accept.prvb` |
| `task.check` | `litmus/task-records/between.accept.prvb` |

**Why no rule has a rejected example.** These rules accept or reject a
layout of lowered code, never a source program, so no source program can
be rejected by one. Each litmus example is a program whose `run` result is
wrong under a layout that breaks the rules it cites, and right under any
layout that passes. The line between accepted and rejected layouts is
drawn in the model's tests, `lean/SplitStackTests.lean` in pull request
111: `twoWaits`, `unread`, `between`, `noEnd` and `acrossCall`, each with
variants rejected by one condition. `task.cert.whole` has no rejected
variant of its own there yet; the build adds one.

`task.record.fixed`, `task.park.writes`, `task.call.record` and the
machine-code half of `task.call.registers` are assumptions about the
backend and the runtime. Nothing in the model tests them. The spike's
tests do, by writing garbage to every register and the native stack at
each resume.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None |
| Contracts, logic and proofs | None |
| Ownership and permissions | `task.scope` relies on the existing rule that a reference does not outlive what it refers to. The build names the core rule that lowering depends on |
| Erasure and runtime behavior | A new lowering for functions that may suspend, a record stack per task, and a calling convention for calls that may suspend |
| Modules, compilation and caching | The layout and its check are per function. Whether a callee may suspend is part of what a caller's compilation depends on |
| C interoperability | A C compiler gives no control over `task.call.registers`. See C16 |
| Diagnostics | A checker failure is a compiler defect and says so. No user-facing error is added |
| Trust model and Lean model | Three entries, below. The model is `lean/Proverb/SplitStack.lean` |

**Trust entries added on acceptance.**

| ID | Assumption | What would detect a violation |
|---|---|---|
| `assumed.task-call` | The backend emits code that holds nothing in a machine register or native-stack slot across a call that may suspend, and finds its record from the task's record stack pointer afterwards (`task.call.registers`, `task.call.record`) | The check after register allocation; garbage written to every register and the native stack at each resume in tests |
| `assumed.task-park` | The runtime's park and resume write only what `task.park.writes` allows, and records do not move (`task.record.fixed`) | The same tests; review of the runtime, which is small |
| `assumed.task-lowering` | Lowering marks a slot's scope and its loans as the source program's borrows require, and the checked code is what the backend receives | Differential runs against the interpreter |

## Alternatives

- **A native stack per task.** Simple, and the rest of
  [async](../async.md) assumes it. It costs a page or more per parked
  task.
- **Compaction in place.** Keep the native stack and copy live bytes out at
  a park. Sound, but a request server is its worst case: 2.67 µs of user
  CPU per request against 1.38 µs for split stacks on the same handler.
- **Compiled state machines.** The densest layout, but it colours
  functions and moves values, so a borrow across a wait needs pinning
  (C10: not now).
- **Prove the layout algorithm.** Every change to the ordering heuristic
  would need a new proof. Checking its output costs one pass per function.
- **Compute liveness in the checker.** The analysis would then be inside
  the proof or inside the trusted base.
- **Precise loans from the borrow checker's facts.** Fewer bytes in some
  functions, and a larger interface between the core checker and
  lowering. Deferred until C15 is seen to cost real bytes.

## Prior art

- Rust lays out a future as an `enum` over suspension points, sharing
  bytes between variants; the layout is computed in the compiler and is
  not independently checked.
- Go and gccgo used segmented and then copying stacks; Go's copying
  moves frames, which Proverb's borrowed addresses do not allow.
- Translation validation of a compiler pass, in place of proving the
  pass, follows Pnueli, Siegel and Singerman, and CompCert's validated
  register allocation.

## Unresolved questions

- **C16: the C backend.** `issues/split-stack-fibers.md`. Recommended: it
  keeps a native stack per task. It blocks fibers on the C backend only.
- **Which conventions.** LLVM's `preserve_none` and Cranelift's `tail`
  convention are the candidates for a callee that preserves no register.
  Neither has been tried here. If a backend offers none, it does not get
  split stacks.
- **Fibers themselves.** C1 to C10 of [async](../async.md) are not
  decided, and this RFC is of no use without them.
- **The cold-cache cost** recorded in async is not explained.

**Sequence.** The Lean model (pull request 111), then the checker in
Rust with the model's checker as its reference on generated functions,
then lowering and one backend. Each stage's tests weaken a condition and
see a case fail. Acceptance criteria: the Rust checker agrees with the
model on every generated function, and a run with garbage written at
every resume passes on each backend that offers split stacks.
