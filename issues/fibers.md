# Fibers: tasks, suspension and runtimes

- **Kind:** design
- **Status:** open
- **Blocks:** any RFC for tasks, suspension, cancellation or the I/O traits

## Scope

[design/fibers.md](../design/fibers.md) studies concurrency without `async`: a function that may suspend needs a pinned token in its contract, tasks live only in scopes, cancellation arrives through `Result`, the right to reach the kernel is a root permission, every thread runs one scheduler loop over a pluggable driver, and a task's state lives in split-stack records. It lists sixteen proposed decisions, F1 to F16, twelve open problems, P1 to P12, where a sketch does not check against the rules as they stand, and its open questions. No decision is taken, and no rule is proposed yet.

## Questions it must answer

- Which of F1 to F16 the owner takes. Each one taken becomes an RFC with rules and examples.
- Whether the study survives an independent adversarial review: of its claims about Proverb's own rules, of its comparison with Rust async, and of its account of io_uring and epoll.
- How open problems P1 to P12 are settled. P1 (a job that borrows from its parent), P2 (inferring the task index) and P3 (one token for two parts of an adapter) come first, because every example depends on them.
- How fast re-entry is on Cranelift. F1 waits on that measurement.

Three subjects are set aside by the owner and are not answered here: the design of `Here(t)`, lock levels for deadlock freedom, and the rule that confines a token to its task or thread.

## Where

[design/fibers.md](../design/fibers.md). It builds on [design/async.md](../design/async.md) and on [concurrent-io](concurrent-io.md).

## Log

### 2026-12-10, fiber study

Raised with the study. Decisions F1 to F16 are proposals. The study has not had a fresh review.

### 2026-12-11, two reviews answered

Two independent reviews on pull request 177 raised 31 inline findings, and none was disputed. The protocol faults are fixed in the study: a wake lost while a task leaves its stack, a channel that woke one receiver twice, a check before a register across threads, one cancel flag per task, io_uring slots reused before every completion had arrived, and a zero-copy send that waited for a completion that may never come. The findings about the language are places where a sketch does not check against the rules as they stand. The study lists them as open problems P1 to P12, each with a candidate fix, and none is decided. Against Rust async the count went from 14 problems gone to 12, three of them conditional on an open problem, and the costs went from eight to sixteen. One earlier question is answered: state shared by a thread's tasks cannot be reached by a checked accessor, so the accessor is trusted (P9).

### 2026-12-11, follow-up review

The second reviewer checked the answers and found two of them incomplete, and both findings hold. The receive and `select` sketches did not follow the rule the text states, that a woken task which leaves without taking passes the wake on. A wait now takes before it leaves: after a wake it tries to take, cancelled or not, and reports a cancellation only when nothing was there, and a source's `unregister` wakes its next waiter when a wake had picked the leaving one and a value is still ready. The condition stated for the trusted accessor in P9 was not enough, because one task can open the same shared cell twice and hold two mutable views with no suspension. P9 now says that an exclusivity guarantee is missing and lists three candidates, and the same-task case joins the litmus cases that are missing. Four other points sharpen open problems without settling them. P2 gains a third candidate, which keeps the index and writes it at each call under the rule as it stands. P3's candidate is no longer a merging of tuple entries: the adapter holds one requirement, and each call borrows its part from it in turn. P5 is two questions, how a driver gets authority to reach the kernel and what a call does to its thread, and the first does not answer the second. P7's candidate lets a deadline reach a joined child and does not bound the wait. The study now says that no candidate is ready to be taken until it has signatures, a case that must check and a case that must not.

### 2026-12-11, candidates in code

On the second reviewer's advice the study gains a section, "Candidates in code", with signatures, a case that must check and a case that must not for P1, P3, P4, P5 and P9. They are written in the one spelling that checks under the contract rules as they stand, with the task index written at each call, which is P2's second candidate used as a working spelling and not a choice. Writing them showed one more gap in that spelling: a `move` closure's body has no name for its own task's index. None of the cases is a litmus file, because the compiler does not build the proposed chapters they rest on. No decision is taken.

### 2026-12-11, the reviewer's overall judgment

The second reviewer gave an overall judgment: the design is worth a prototype, and nothing yet shows it to be better than Rust async or than the closest designs in other languages. The study now says so in its summary. It ranks the open problems by weight: P1 and P9 are about safety, P3 decides whether generic code is written once, P4 and P5 are integration, and P2 is mostly ergonomics. A new section, "Beside other systems", sets the design beside Eio, Trio, Swift and Kotlin, Go and Java, Koka and Effekt, Concurrent ML, OTP, Pony and Haskell, with each row checked against the page it links, and says what is established and what is not. Six directions from the review are listed after the open questions as "Directions not yet in the design": one permission for each fact, operations started and finished in two steps, a table of what cancellation means for each operation, a budget and limits for fairness, selection by offer, and a small executable core. None is designed and none is a decision.
