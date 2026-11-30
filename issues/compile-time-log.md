# A running log of compile times

- **Kind:** task
- **Status:** closed
- **Closed by:** the pull request that added `cargo xtask bench`, `cargo xtask bench-gate` and `perf/log.jsonl`

## Goal

`cargo xtask bench` compiles a fixed set of programs and appends a line to a committed log, as [the compile-time record](../design/performance.md) describes, so that compile time can be read over the history of the repository.

## Required behavior

- Per program and stage: wall time, items and statements per second, peak memory, speed-up from one thread to all.
- Generated programs of several sizes, to show growth.
- An instruction-count comparison in continuous integration that fails on a regression past a threshold.

## Out of scope

Stages that do not exist yet. The log starts with the core checker.

## Log

### 2026-11-30, conversation with the owner

Raised by the owner.

### 2026-11-30, the compile-time record accepted

The owner accepted decisions T1 to T5 of [design/performance.md](../design/performance.md). This task is to be done before milestone M1.

### 2026-11-30, the bench and the gate

`cargo xtask bench` generates five programs, measures each checker on each in a process of its own, and with `--record` adds a line to `perf/log.jsonl`: time to read the program, time to check it, statements a second, peak memory, on one thread and on all, and for the compiler's checker the instructions executed. `perf/README.md` describes the fields.

`cargo xtask bench-gate` builds the base beside the working tree and compares instruction counts on the same machine. Continuous integration runs it on every pull request with a limit of 5%; the label `compile-time-change` skips it.

Not done: per-stage figures, since there is one stage; and budgets, which the record says are set once there is a first measurement. The first measurement is now in the log.
