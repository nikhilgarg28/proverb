# Grow a Vec in place, and ask for zeroed memory

- **Kind:** task
- **Status:** later
- **Blocks:** nothing
- **Labels:** std, alloc, perf

## Goal

A `Vec` that is full allocates a new block, copies its elements and frees the
old block. `Allocator` has only `alloc` and `free`, so a block cannot grow where
it lies, and memory that the system has already zeroed cannot be asked for.

## Required behavior

- `Allocator` gets a way to grow a block and one to allocate zeroed bytes. Each has a
  default in terms of `alloc` and `free`, so existing allocators stay valid. The
  owner approves the signatures before they are built.
- The contract of growing says what happens to the old block, its receipt and its
  bytes, both when the block moved and when there was no room.
- `Vec` uses the first where it helps, and gets a constructor for `n` zeroed
  elements that uses the second.
- `Malloc`, `Mimalloc` and `Jemalloc` use their own functions. An arena can grow its last
  block.

Turning a `Vec<T>` into a `Vec<U>` in the same memory while its elements are mapped
builds on this and is a later step. `retype_empty` is its start.

## How it is verified

The contracts, without a trusted declaration beyond the bindings of the C functions.
Times on Linux and on macOS, small and large, since the best choice differs.

## Log

### 2026-12-30, comparison with Rust 1.101

In a C test that doubles a block up to 50 million numbers, `realloc` took 15.2 ms and
copying 27.5 ms on Linux in a virtual machine. On macOS it took 25.0 ms against
17.4 ms, and at 100,000 numbers it was faster on both. 64 MB of untouched zeroed memory
took 0.003 ms from `calloc` and 0.72 ms by hand on Linux, with no difference on macOS. The
owner chose to do this later.
