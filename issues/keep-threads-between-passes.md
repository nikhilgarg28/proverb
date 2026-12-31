# Two ways to make an edit faster that were put aside

- **Kind:** task
- **Status:** later

## Goal

Win back about a millisecond of each edit that goes to starting threads
and to loading the compiler. Both changes below were built, tested and
measured, and then left out: Nikhil prefers safer ways for now.

## Keep the helper threads between passes

An edit goes through many short passes. Each starts threads of its own with
`std::thread::scope`, which was 17% of the time of the daemon's main thread
on an edit. A pool keeps the threads waiting for the next pass instead.

- **Why it was put aside:** it needs `unsafe`. The threads outlive a pass, so
  they only take work that borrows nothing, and the pool lends them a closure
  that borrows by extending its lifetime. This is sound only because the pool
  returns, or unwinds, after every running call has ended.
- **Without `unsafe`:** everything that a pass lends to its threads would have
  to be in an `Arc`, a large change to most passes.
- **Where it is:** commit `6f6df84af6` of PR #1034,
  `compiler/crates/work/src/pool.rs`, with four tests that also pass under
  Miri.

## Link the compiler at a fixed address

On Linux `proverb` is a position-independent program, so each command first
applies its 32,000 relocations. Linked with `-no-pie` it has none.

- **What it saves:** about 0.4 ms of each command.
- **Why it was put aside:** the operating system would no longer place the
  compiler's own code at a random address.
- **Where it is:** commit `7da6e6bfd9` of PR #1034,
  `compiler/crates/driver/build.rs`, one line.

## What they saved together

Measured on 4 cores at about 10,000 functions, 60 single edits of each
compiler in turn. The second column also has the list of extern types, which
was kept.

| | Without | With |
|---|---|---|
| A number changed inside a function | 15.2 ms | 14.1 ms |
| Nothing changed | 8.6 ms | 7.9 ms |

## Out of scope

Programs that Proverb compiles. Neither change is about them.

## Verification

The tests of `proverb-work` under Miri for the pool, and single edits of two
compilers in turn for what either saves.

## Log

### 2026-12-30, PR #1034

Built in PR #1034. Nikhil chose to skip both, "at least for now", and to keep
them as an issue to come back to some day.
