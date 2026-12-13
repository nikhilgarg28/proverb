# Runtime experiments on the Chapter 13 stack

## Checklist

- [x] Add sieve, matrix multiplication, dot product, quicksort, lower-bound search and FNV-1a in all three languages.
- [x] Verify edge cases and timed checksums against independent Python answers.
- [x] Compare GCC, Clang, Rust with overflow checks off and on, Cranelift and LLVM.
- [x] Lower simple wrapping operations directly in Cranelift and measure compilation separately.
- [x] Inspect generated loops, SIMD instructions and recursive code size.
- [x] Test zero-filled arrays, recursion depth and constant-argument specialization.
- [x] Screen multiple input sizes, ownership, generics, iterators, index guards and arithmetic.
- [x] Keep raw samples and separate experiments from the benchmark scores.

## How to repeat

The measurements use the PR #209–221 stack with the public extern fix.
The baseline driver is from `34195773`. The measured changes are in
`e991fc1c` and `7e461698`. Both drivers were built with Cargo release
settings. Use the same checked sysroot and choose an allowed CPU. Run
these commands serially from the repository root with unique output paths.

```sh
p=compiler/target/release/proverb
python3 perf/runtime/compare_backends.py /path/to/baseline "$p" --cpu 2 --output paired.json
python3 perf/runtime/screen.py --proverb "$p" --cpu 2 --output screen.json
python3 perf/runtime/run.py --proverb "$p" --clang clang-19 --cpu 2 --seconds .05 \
  --rounds 9 --compiler-revision "$(git rev-parse HEAD)" --output expanded.json
objdump -dr perf/runtime/build/matmul-optimized-proverb-release.o
objdump -dr perf/runtime/build/paired/cranelift-collatz-idiomatic-after.o
```

All timings below are medians on logical CPU 2 of one shared Linux
AMD EPYC 9V74 guest. Nine shuffled rounds target at least 50 ms per
sample. The C harness cycles four inputs, validates answers and checks
the timed sum. Setup inside the kernel is timed. Release targets
baseline x86-64. Dev uses the host ISA. The machine and toolchain details
are in the [full run](records/expanded-221.json). Small differences on
this host need confirmation on dedicated hardware.

## Expanded comparison

All 109 configurations passed 1,287 input checks and the timed checksums.
The table shows nanoseconds per call. Lower is faster. The harness floor
was 1.65 ns and is included in each time. Interpret tiny kernels accordingly.

| Workload | Variant | GCC | Clang | Rust | Rust checked | Dev | Release |
|---|---|---:|---:|---:|---:|---:|---:|
| fibonacci | idiomatic | 7,583,492 | 15,332,971 | 16,220,351 | 28,362,174 | 57,472,246 | 13,407,990 |
| fibonacci | optimized | 7.65 | 14.9 | 4.89 | 9.76 | 62.8 | 5.51 |
| ackermann | idiomatic | 1,582,834 | 3,045,670 | 3,060,674 | 3,811,395 | 20,299,918 | 3,338,579 |
| ackermann | optimized | 1.70 | 1.70 | 1.79 | 1.81 | 5.16 | 1.67 |
| collatz | idiomatic | 14,201,842 | 13,148,964 | 14,142,994 | 17,621,156 | 48,467,974 | 13,219,746 |
| collatz | optimized | 658,747 | 543,260 | 528,346 | 699,952 | 3,124,159 | 563,270 |
| sieve | idiomatic | 56,283 | 71,717 | 75,699 | 81,798 | 314,213 | 67,150 |
| sieve | optimized | 27,042 | 26,244 | 26,519 | 28,196 | 124,005 | 26,687 |
| matmul | idiomatic | 10,390 | 8,786 | 8,838 | 8,507 | 229,507 | 9,524 |
| matmul | optimized | 10,292 | 7,523 | 7,746 | 7,583 | 221,429 | 8,132 |
| dot | idiomatic | 3,209 | 1,443 | 1,441 | 1,452 | 15,895 | 1,564 |
| dot | optimized | 2,990 | 1,563 | 1,631 | 1,515 | 15,380 | 1,484 |
| quicksort | idiomatic | 7,106 | 6,794 | 7,320 | 6,910 | 28,207 | 8,381 |
| quicksort | optimized | 10,631 | 5,163 | 5,122 | 5,459 | 29,114 | 5,640 |
| binarysearch | idiomatic | 5,436 | 5,700 | 5,813 | 6,149 | 31,412 | 5,561 |
| binarysearch | optimized | 2,872 | 3,303 | 3,035 | 2,829 | 38,866 | 3,030 |
| fnv1a | idiomatic | 83,018 | 83,726 | 87,703 | 94,386 | 232,689 | 80,217 |
| fnv1a | optimized | 83,203 | 87,505 | 82,316 | 82,566 | 220,066 | 84,822 |

Across the 18 workload/variant pairs Proverb release took at most 1.15×
the time of ordinary Rust. It took at most 1.10× Clang's time in 17
pairs and at most 1.10× GCC's in 14. These ratios of medians are descriptive.
They do not establish statistical equivalence. The raw run also records paired ratios
against GCC. The largest remaining gaps are as follows.

* Recursive Fibonacci and Ackermann take 1.77× and 2.11× GCC's time.
  GCC's local recursive bodies are 662 and 356 bytes versus 62 and 53
  for Proverb. The [inlining control](CHAPTER13.md)
  and source experiments below suggest how to spend code size selectively.
* Straightforward quicksort takes 1.23× Clang's time. Both partition
  loops retain a comparison of the slot with 512. Clang unrolls the input
  generator four ways versus two in Proverb. Measure sorting and input
  generation separately before attributing the gap to either. The
  insertion cutoff reduces Proverb's median from 8.38 to 5.64 µs.
* The full sieve takes 1.19× GCC’s time. The odd-only
  version brings all three release languages within a few percent on
  this run. Code placement matters here, as explored below.

The 32 × 32 i-k-j matrix loop contains 16 packed multiply instructions
and eight packed adds in Proverb, Clang and Rust. The single-accumulator
dot loop also vectorizes in all three. Proverb still calls memset twice
for the input buffers before filling them, as do Clang and Rust. A useful
next experiment is eliminating provably overwritten initialization while
preserving all observable reads and effects. The input generator and
checksum remain part of these scores. Separate large-buffer tests would
help distinguish memory traffic from arithmetic throughput.

## Compiler changes

[Paired samples](records/backend-pairs.json) use identical benchmark
sources. Each pair alternates compiler order. Excluding one warmup pair
per workload leaves six builds per compiler for dev and four for release.
The driver reports total compilation and backend stage times separately.

### Cranelift dev

| Workload | Before | After | Time saved |
|---|---:|---:|---:|
| Fibonacci, recursive | 86.80 ms | 64.48 ms | 26% |
| Ackermann, recursive | 26.37 ms | 20.47 ms | 22% |
| Collatz, direct | 70.74 ms | 47.68 ms | 33% |
| Collatz, memoized | 4.28 ms | 2.77 ms | 35% |
| Dot, single accumulator | 21.39 µs | 15.66 µs | 27% |
| FNV-1a, unrolled | 352.72 µs | 240.97 µs | 32% |

In the direct Collatz body, three static call sites became arithmetic
instructions. The backend recognizes a private two-argument function
whose entire body assigns one wrapping add, subtract, multiply or shift
to a local and returns it. It reuses ordinary primitive lowering. Extra
checks, different operand order, indirect calls and reference parameters
keep the call. There is no new optimizer pass or change to proof checking.

Across the 36 dev builds on each side, median Cranelift time moved from
5.886 to 5.911 ms. Median total compilation moved from 246 to 236 ms.
Individual workload medians varied in both directions. The small
`xtask bench --record --only small` runs in [the compile log](../log.jsonl)
both measured backend preparation at 0.16 ms single-threaded and 0.37 ms
with default parallelism. This latter check excludes native code generation.

### LLVM release

| Workload | Build before | Build after | Runtime before | Runtime after |
|---|---:|---:|---:|---:|
| Collatz, memoized | 11,972 ms | 373 ms | 532 µs | 512 µs |
| Sieve, odd only | 3,149 ms | 390 ms | 22.0 µs | 26.5 µs |
| Dot, single accumulator | 528 ms | 525 ms | 1.65 µs | 1.50 µs |

For literal integer zero repeats, LLVM now receives one memset instead of
a series of doubling memmoves. The Collatz backend alone dropped from
11,668 to 79 ms. Both objects call memset once and differ in instruction
scheduling near the call. Dot objects were byte-identical, which illustrates
the noise in small timing differences. Nonzero repeats still copy the
element representation. No array initialization is skipped.

The odd sieve slowdown at the default link address was repeatable.
A [layout control](records/sieve-layout.json) relinked each unchanged
object with 0 through 112 bytes of unused NOP padding in steps of 16
between the harness and kernel. For example, moving `bench` from 0x13b0
to 0x13c0 changed 21.6 vs 27.0 µs to 25.3 vs 23.3 µs. Across eight
addresses the median of the medians was 27.0 vs 25.9 µs. The hot loops
have similar instructions at different offsets. The data support layout
sensitivity, without identifying a specific microarchitectural cause.
A [repeat](records/sieve-layout-repeat.json) confirmed the reversal
at the first two addresses.
Keep the compile-time win and watch the default-layout result.

## Optimization experiments

The [screen](records/source-screen.json) uses the same harness and
checksum path. Sources live in [experiments](experiments/). They stay
outside the main scores because the recursion variants change the work
LLVM can eliminate. Text sizes below come from GNU `size` on the release
object, including local functions.

| Release source | Median | Text bytes |
|---|---:|---:|
| Recursive Fibonacci | 14.15 ms | 83 |
| Two alternating Fibonacci definitions | 0.820 ms | 131 |
| Recursive Ackermann | 3.39 ms | 90 |
| Two alternating Ackermann definitions | 4.23 ms | 173 |
| Ackermann specialized by first argument | 11.6 ns | 51 |

LLVM exposes the repeated Fibonacci subproblem and reuses its value.
The alternating form adds 48 bytes and gains about 17× in release. It
lost time in dev. Alternating Ackermann roughly doubled text size and
slowed release. Specializing the four possible first arguments of
Ackermann instead lets LLVM reduce the lower recurrences to an
`lea` computing twice the result plus three. This is evidence for
bounded specialization of known arguments. A general recursive
inlining pass would need a growth budget and a check for duplicated work.

The FNV-1a range iterator and hand-written loop took 293 vs 298 ns
at 256 bytes, 5.24 vs 5.29 µs at 4096 and 84.9 vs 83.1 µs at 65536
(the harness also exercises the previous three sizes in each row).
At the largest size the dev iterator took 1.20 ms vs 216 µs for the loop.
Dev generic identity took 707 µs vs 363 µs concrete. The release
objects for generic, concrete, plain loop and proved increment were
byte-identical. The proved and wrapping increment also matched in dev.

Passing dot inputs by value, passing by reference and adding an explicit
redundant index guard all produced identical release objects to the
original. This guard is a source-level control. Chapter 13 requires
a bounds proof even with the guard. It does not measure a separate
runtime-checked indexing mode.

### Search branches and sieve storage

In a [separate screen](records/search-sieve.json), rewriting the
lower-bound update as an if-expression left zero conditional moves
and took 2.66 µs vs 2.59 µs originally. Starting at step 512 and
handling the last key separately yielded one conditional move and
took 2.87 µs. Using byte flags for the sieve cut table space by 75%
but took 25.0 µs either way. A [repeat](records/search-sieve-repeat.json)
reversed the small difference between the if-expression and the
original search, with 2.69 vs 2.96 µs. Keep these as controls. Rerun with
`python3 perf/runtime/controls.py --proverb "$p" --cpu 2 --output controls.json`.
Add `--layout` with a new output path to repeat the layout control after
running `compare_backends.py`.

### Next compiler experiments

1. In dev, measure direct lowering for small, effect-free generic
   forwarders and range steps. Check the generated calls and stack
   loads as well as elapsed compilation time.
2. In release, test specialization when the call graph bounds the
   number of constant arguments. Track emitted text and reject
   transformations that grow recursive bodies without eliminating work.
3. Measure full-overwrite initialization removal and larger working
   sets with independently validated results. Keep initialization for
   any path that can observe an unwritten element.
