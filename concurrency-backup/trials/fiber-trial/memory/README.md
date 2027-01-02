# What a fiber's memory costs: the trial of milestone M8

One small program, written by hand in each design: a loop calls `f1`, which
calls `f2`, which calls `f3`, which waits. `f1` keeps a 64-byte buffer
across its call. Every version gives the same sum, so they do the same work.
x86-64, 4-core VM, 2026-12-27. Times vary by about 5% between runs.

| | wait + wake, 1,000 fibers | wait + wake, 100,000 | bytes a waiting fiber | the 4 calls when nothing waits |
|---|---|---|---|---|
| cut functions, LLVM | 9.8 ns | 12.5 ns | 261 | 9.1 ns |
| cut functions, Cranelift | 10.3 ns | 13.6 ns | same block | 9.9 ns |
| cut functions, plain C without tail calls (gcc) | 16.2 ns | 17.6 ns | 261 | 19.3 ns |
| ordinary calls, each frame's links copied (RFC 0021's draft) | 23.6 ns | 25.7 ns | 340 | 12.8 ns |
| a stack for each fiber (8 KB reserved, one page used) | 20.4 ns | 58 ns | 4,143 | 6.5 ns |
| Rust 1.x `async`, boxed futures | 13.6 ns | 17.2 ns | 272 and the allocator's share | 8.3 ns |
| Go goroutines, `Gosched`, one thread | 203 ns | 512 ns | 2,755 | not comparable |

*Cut functions*: a function that may wait is cut after each call that may
wait. The address of the next piece and what the piece needs lie in the
fiber's block, and calls and returns are jumps, so nothing is left on the
thread's stack when the fiber waits.

- **Bytes, corrected.** `fib.c` wasted 8 bytes in each frame of the copied
  version and gave both versions blocks larger than needed. `fair.c`
  (`EXTRA=-DBL=232 bash b.sh fair`) has neither: about 246 bytes a waiting
  fiber for cut functions, 290 for copied links. Each keeps 136 bytes of
  values; the links are 6 x 16 bytes, the addresses of pieces 5 x 8. Times
  in that run: 11 ns against 22.
- A first block that is too small, so that it grows and shrinks once a round
  (`malloc` and `free`): 7 ns a time.
- Returns are indirect jumps, which the CPU doesn't predict with its return
  stack (`ret.c`). Recursion over random trees: 1.2 against 1.6 ns a call for
  100 nodes, 4.4 against 3.9 for a million. One function called from 64
  places in random order: 22 against 15 ns, one more misprediction a call.
- ARM: LLVM's and Cranelift's code was read, not run. Each has the same
  shape as on x86-64, a load and a `br`.

Files: `fib.c` (cut, links, stack; `b.sh` compiles it, with a clang that has
`preserve_none`), `loop.c` (plain C), `ret.c` (returns), `cranelift/`,
`rust/`, `go/`.

Not measured: several threads, blocks of many sizes, real I/O, and the ARM
code on an ARM CPU.
