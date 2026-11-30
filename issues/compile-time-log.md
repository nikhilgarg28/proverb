# A running log of compile times

- **Kind:** task
- **Status:** open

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
