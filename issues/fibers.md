# Fibers: tasks, suspension and runtimes

- **Kind:** design
- **Status:** open
- **Blocks:** any RFC for tasks, suspension, cancellation or the I/O traits

## Scope

[design/fibers.md](../design/fibers.md) studies concurrency without `async`: a function that may suspend needs a pinned token in its contract, tasks live only in scopes, cancellation arrives through `Result`, the right to reach the kernel is a root permission, every thread runs one scheduler loop over a pluggable driver, and a task's state lives in split-stack records. It lists sixteen proposed decisions, F1 to F16, and its open questions. None is taken, and no rule is proposed yet.

## Questions it must answer

- Which of F1 to F16 the owner takes. Each one taken becomes an RFC with rules and examples.
- Whether the study survives an independent adversarial review: of its claims about Proverb's own rules, of its comparison with Rust async, and of its account of io_uring and epoll.
- Whether state shared by one thread's tasks can be reached by an accessor rooted in a token, under `core.check.accessor` as it stands.
- How fast re-entry is on Cranelift. F1 waits on that measurement.

Three subjects are set aside by the owner and are not answered here: the design of `Here(t)`, lock levels for deadlock freedom, and the rule that confines a token to its task or thread.

## Where

[design/fibers.md](../design/fibers.md). It builds on [design/async.md](../design/async.md) and on [concurrent-io](concurrent-io.md).

## Log

### 2026-12-10, fiber study

Raised with the study. Decisions F1 to F16 are proposals. The study has not had a fresh review.
