# Sort slices as fast as Rust does

- **Kind:** task
- **Status:** later
- **Blocks:** nothing
- **Labels:** std, perf, proofs

## Goal

`sort_unstable` is a heapsort. `sort` moves one element at a time and takes
quadratic time, because it uses no extra memory ([slice.md](../spec/slice.md)).
Both should come close to Rust's.

## Required behavior

- `sort_unstable` sorts by partition, with sorting of short runs, and falls back to
  the heapsort so that it stays O(n log n). Its contract stays as it is.
- `sort` takes O(n log n). It needs either memory from an allocator, which changes
  its signature, or a stable merge in place, which is slower. The owner chooses
  before it is built.
- The proof that an ordering is lawful, which the contract has, replaces the
  defences that Rust's sort needs against an ordering that is not.

## How it is verified

The existing contracts and tests, without a new trusted declaration. Times
against Rust on random, sorted, reversed and repeated input from 16 to a million
elements. The cost of checking `std` before and after.

## Log

### 2026-12-30, comparison with Rust 1.101

100 sorts of 65,536 random `u32` with `sort_unstable` took 177 ms, and 57 ms in
Rust. One `sort` of 16,000 took about 120 ms, and 0.12 ms in Rust. The owner chose
to do this later.
