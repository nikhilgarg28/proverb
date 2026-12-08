# Split stacks for fibers

- **Kind:** decision
- **Status:** open
- **Blocks:** fibers on the C backend (C16)

## Question

Should fibers use split stacks (decided: yes), and does the C backend keep
a native stack per task? See
[design/async.md, Dense tasks](../design/async.md#dense-tasks-split-stacks).

**C11.** Split stacks. A frame's slots live across a call that may suspend
go into a record on the task's own record stack, which never moves. The
native stack is shared by every task on a thread, and a park saves only the
links. The other option is a native stack per task, as in the rest of the
record.

- **Recommendation:** split stacks, on backends that honour the backend
  rule B1.
- **Why:** memory per task close to Rust `async`, and the record's
  addresses never change.
- **Cost:**
  - a layout pass and its checker in the compiler;
  - a backend convention for calls that may suspend;
  - a trusted assumption, B1, that must enter
    [the trust model](../design/TRUST.md).

**C16.** The C backend keeps a native stack per task. A C compiler may hold
any value in a callee-saved register or a spill slot across a call, which
breaks B1.

- **Recommendation:** yes.
- **The other option:** no fibers on the C backend.

## Log

### 2026-12-07, split stacks

Recorded from the fiber-compaction spike. The owner decided the layout
details, C12 to C15. These two stay open.

### 2026-12-08, C11 decided

The owner adopted split stacks (C11) as the fiber design for now. The Lean
model of the record layout checker goes first, with its assumptions about
the calling convention stated in it; a numbered RFC for split stacks
follows once the model is proved. C16 stays open.

### 2026-12-08, RFC 0021

[RFC 0021](../design/rfcs/0021-split-stack-task-records.md) states split
stacks as rules, with the owner's decisions C11 to C15 and the four of the
layout checker. It is a draft. The owner decides whether to accept it once
it is reviewed and proposed. C16 stays open here.
