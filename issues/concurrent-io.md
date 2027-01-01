# Concurrent I/O as a library

- **Kind:** design
- **Status:** later

## Question

Concurrent I/O as a library: fibers, an `io` argument, small I/O interfaces with park and wake, library stacks, three standard runtimes (decisions C2 to C10; C1 is adopted as `fn.closure.move`)

## Where

[design/async.md](../design/async.md)

## Log

### 2026-11-30, restructure

Moved here from the list of open questions.

### 2026-12-07, split stacks

The fiber-compaction spike measured two ways to make tasks dense:
compaction in place, then split stacks. Split stacks were recorded in
[design/async.md](../design/async.md) as decisions C11 to C16. The owner
decided C12 to C15. C11 and C16 are open in
[split-stack-fibers](split-stack-fibers.md).
