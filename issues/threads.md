# Native threads

- **Kind:** design
- **Status:** closed
- **Closed by:** the owner's acceptance of RFC 0134, 2026-12-26

## Question

Native threads. Needs a way for a type to say it must stay on its thread; shared state between
threads needs invariants (locks, atomics); `acquire` of a `static mut` needs an atomic flag

## Where

`spec/12-deferred.md`

## Log

### 2026-11-30, restructure

Moved here from the list of open questions.

### 2026-12-24, atomics

The asm RFC (0121) leaves atomic instructions to the RFC for threads. The owner agreed. That RFC has
to settle:

- a memory model with several threads. Proposed: the orderings of C++, any data race an error, and
  only the strongest ordering at first;
- a type for a place that several threads write through `&`, such as `Atomic<u64>`. What a load
  gives is what was read, and not what the place holds afterwards;
- how a program states what the shared value means, and how one atomic step proves that it keeps
  this true (the spikes of PR 260 have locks, reference counts and a lock-free stack);
- accesses of different sizes to one address. Proposed: none at first;
- for asm code, the ordering in the contract of each instruction. On x86-64 a plain load has acquire
  ordering, on aarch64 `ldar` has. Asm code and the backend must use one mapping from orderings to
  instructions, since [mixing two correct
  ones](https://www.cl.cam.ac.uk/~pes20/cpp/cpp0xmappings.html) can be wrong;
- on aarch64, pairs such as `ldxr` and `stxr`. What the CPU watches between them can be an implied
  register, as the flags are. Little may stand between the two;
- that no proof says a lock is ever obtained.

### 2026-12-26, proposed

[RFC 0134](../design/rfcs/0134-threads-and-shared-memory.md) proposes threads, atomics, locks and shared
statics, and answers each point above. Its choices are in
[threads-and-shared-memory.md](threads-and-shared-memory.md). This issue closes when it is accepted.

### 2026-12-26, closed

The owner accepted RFC 0134 (08:30 UTC, [decision](../design/decisions/rfc-0134-accepted.md)). The build is followed in
[threads-and-shared-memory.md](threads-and-shared-memory.md).
