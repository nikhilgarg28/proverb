# Runtime on the 13-step review stack

Optimized Collatz went from **14.17 ms to 0.610 ms** per call in Proverb
release. The new kernel is in the same range as C and Rust. The largest
remaining release gaps are the two recursive programs. GCC runs those
about twice as fast as Proverb, while Rust is much closer.

## Full suite

Median time per call over nine shuffled rounds. The first numeric column
is the original Proverb release suite on the unmodified stack. All other
columns are from the new run. C, Rust, the harness and inputs are unchanged.

| Workload | Unit | Old Proverb | New Proverb | GCC O3 | Rust O3 | Rust checked | New Proverb dev |
|---|---|---:|---:|---:|---:|---:|---:|
| Fibonacci, recursive | ms | 28.147 | 15.380 | 8.510 | 15.679 | 28.274 | 85.132 |
| Ackermann, recursive | ms | 5.264 | 3.468 | 1.816 | 3.150 | 4.028 | 26.734 |
| Collatz, direct | ms | 23.490 | 13.540 | 15.417 | 13.054 | 19.742 | 80.304 |
| Fibonacci, optimized | ns | 10.54 | 5.40 | 8.26 | 4.84 | 11.05 | 143.89 |
| Ackermann, optimized | ns | 1.63 | 1.64 | 1.77 | 1.71 | 1.60 | 10.61 |
| Collatz, optimized | ms | 14.170 | 0.610 | 0.591 | 0.639 | 0.773 | 5.118 |

The identity call measured 1.84 ns in the new run. The shift-based
Ackermann results are indistinguishable at this scale. No overhead is
subtracted. Optimized Fibonacci uses paired additions in Proverb and Rust,
and fast doubling in C.

The shared host varied enough for the unchanged C Ackermann median to
move by 25% between runs. These ratios pair samples **within** each round
of the new run. A value below 1 means Proverb took less time. The brackets
give the middle 50% of round ratios, which can differ from dividing the
time medians above.

| Proverb release | Relative to C | Relative to Rust O3 |
|---|---:|---:|
| Fibonacci, recursive | 1.91 [1.65–2.11] | 0.85 [0.79–1.06] |
| Ackermann, recursive | 2.11 [1.86–2.14] | 1.13 [1.06–1.23] |
| Collatz, direct | 0.87 [0.82–0.92] | 1.04 [0.97–1.07] |
| Fibonacci, optimized | 0.66 [0.64–0.73] | 1.08 [1.04–1.20] |
| Ackermann, optimized | 0.98 [0.87–1.02] | 0.99 [0.97–1.06] |
| Collatz, optimized | 0.98 [0.91–1.07] | 1.04 [0.94–1.07] |

## Back-to-back check

To limit drift, I relinked the saved release objects with the same harness
and measured a second set of nine rounds. Each round shuffled the six
workloads and, within each workload, the original Proverb, rewritten
Proverb, C and Rust programs. The speedup column is the median of
old time divided by new time. The other columns are new Proverb time
divided by the reference time in the same round.

| Workload | Speedup | Relative to C | Relative to Rust O3 |
|---|---:|---:|---:|
| Fibonacci, recursive | 2.00× | 1.96 | 0.83 |
| Ackermann, recursive | 1.22× | 2.07 | 1.17 |
| Collatz, direct | 1.51× | 0.93 | 1.17 |
| Fibonacci, optimized | 2.08× | 0.57 | 1.02 |
| Ackermann, optimized | 1.00× | 1.01 | 0.95 |
| Collatz, optimized | 24.91× | 0.86 | 0.97 |

The two runs agree on the large differences. Small rankings change,
particularly for Collatz. Treat the optimized kernels as competitive
on this workload and host.

## What explains the results

**Collatz.** On a separate nine-round run with the same Chapter 13
arithmetic, the original fused walk took 12.947 ms and the memoized
version took 0.566 ms. The table accounts for most of the gain. Both
combine an odd step with the following division by two. The new loop stops
as soon as it reaches a smaller start. The exit fact and the helper's
upper bound prove the read is safe. The outer loop proves the write.
Removing that upper bound makes the compiler reject the read with P0312.

The [vector module](../../std/vec/vec.prvb) still has no working Vec.
Proverb initializes a 400,004-byte stack array per call. The optimized
object contains a memset, a branchless parity calculation and direct
indexed loads and stores with no bounds traps. C and Rust allocate on
the heap. This measures the bounded problem, including table setup.
The release build itself took 13.41 seconds, including 12.94 seconds in
LLVM optimization. Compilation is outside the timed region.

**Recursion.** The LLVM output has one recursive call in each loop.
GCC's `-fopt-info-inline-optimized` confirms it inlines each recursive
function into itself as well as into its caller. In a separate nine-round
control with identical inputs and harness, disabling GCC inlining more
than doubled both C times. This points to recursive inlining and the
optimizations it enables as the first place to investigate. Keeping frame
pointers alone had a smaller effect.

| C control, ms/call | O3 | O3 with `-fno-inline` | O3 with `-fno-omit-frame-pointer` |
|---|---:|---:|---:|
| Fibonacci | 7.23 | 16.70 | 7.74 |
| Ackermann | 1.63 | 3.77 | 1.88 |

Cachegrind counted 1.42 billion instructions for recursive Proverb
Fibonacci versus 1.03 billion for C. For Ackermann the counts were
326 million versus 173 million. These are whole processes with four
validation calls and four timed calls. Hardware counters were unavailable.

**Arithmetic.** Chapter 13 proves the guarded decrements, loop index
increments and array accesses. Other operations use explicit wrapping
methods for C-like unsigned arithmetic. The compiler has no proof that
all the sums fit. The independent Python walk checked all 100,000 starts.
The largest trajectory value was 1,570,824,736 and the total was
10,753,840. Paired Fibonacci reaches at most F(47) = 2,971,215,073.
Ackermann's largest shifted value is 32,768. All fit u32.

**Dev.** Five dev medians regressed. Cranelift without optimization
retains calls and stack traffic for wrapping methods. For example, the
direct Collatz loop calls the add helper on every step and two more
helpers on odd steps. LLVM inlines them in release. Lowering these
small integer methods directly in dev is worth testing.

## Revisions and checks

The base is main `4c7bf5e0` plus every head from #209 through #221,
verified as ancestors of `6d6be524`. The original suite uses that compiler's
default path. Its Chapter 13 path checked public extern definitions but
omitted their symbols, so the C harness could not link them. The driver
and typed frontend fix in `c614fa19` preserves the C calling convention
and publishes the names on library builds. The six release objects from
the normal driver matched byte for byte with those produced by the original
stack's compiler libraries when given the same export name after erasure.
No backend or optimization pass changed. The rewritten run used
benchmark sources at `305156c7`.

Both full runs passed 453 input checks across 31 configurations and
checked every timed checksum. The same shared AMD EPYC 9V74 guest ran all
measurements on logical CPU 2. The release targets were baseline x86-64
with GCC 14.2.0, rustc 1.100.1 and LLVM 19.1.7. Cranelift dev uses host
features, even though the original metadata has only one CPU label for
Proverb. The runner now records the dev setting separately.

See the [method and commands](README.md), [before](records/stack-221-before.json),
[after](records/stack-221-after.json), [back-to-back samples](records/stack-221-paired.json)
and [GCC and memoization controls](records/stack-221-controls.json).
The controls used the same harness and CPU with nine shuffled rounds each.
