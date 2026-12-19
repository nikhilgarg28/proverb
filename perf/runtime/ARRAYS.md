# Runtime measurements with fixed arrays and integer truncation

[Compiler on main](https://github.com/nikhilgarg28/proverb/commit/07edcf62b931b2b6f089df93bd522f57385de366)
· [Measured suite](https://github.com/nikhilgarg28/proverb/commit/0ad97302bf6928645c76cfeda4b35f09aec22070)
· [Round timings and interquartile ranges](records/arrays-07edcf62b.csv)
· [Workload definitions](README.md#matched-workloads)

Memoizing Collatz with the fixed arrays available on main reduced Proverb
release time from **15.28 ms to 0.680 ms** per call. That is a 22.5× speedup
using the two medians, or 22.3× using paired rounds. Dev improved 15.5×.
This measures the benefit of reusing work on the same compiler and host.
With the same table, C took 0.645 ms, Rust 0.596 ms and checked Rust 0.694 ms.

Across the 16 rows from sieve through histogram, Proverb release was within
10% of Rust on 13 and used less time than C on 11, by paired median.
The rows share code and inputs. Treat near ties cautiously. For example,
hybrid quicksort is nearly twice as fast as the same C variant, but GCC
does substantially better on plain quicksort. Choosing the fastest version
per language would narrow that gap. Unrolling FNV-1a or using two dot-product
accumulators also failed to improve Proverb's median here.

The [proved Fibonacci follow-up](#proved-arithmetic-in-the-paired-fibonacci-loop)
produced identical machine code to a wrapping arithmetic probe while
keeping the source-level overflow guarantee.

The largest remaining release gaps are in recursion and checked arithmetic.
For the three original idiomatic workloads, Proverb is closer to checked
Rust than to default Rust. The [experiments below](#where-to-invest-next)
separate the costs of overflow handling, CPU targeting and memory writes.

## How to read the table

Median **nanoseconds per call**, including setup inside each kernel. A ratio
of 0.80× means Proverb release took 20% less time. Ratios are medians of nine
round-by-round ratios, so they can differ slightly from dividing the displayed
medians. The identity control took 1.78 ns per call. No overhead was subtracted.
The optimized Ackermann shift is particularly close to this floor.

All three optimized Collatz kernels use the same fixed-size table and
stopping rule. The legacy row deliberately retains the original unequal
algorithms. The optimized Fibonacci row also differs across languages.
The other new rows match algorithms and include data generation, so a fast
producer or an expensive checksum can dominate the operation under study.
Four repeated neighboring inputs exercise hot caches and predictable data.
Results from these small kernels cannot establish a language-wide ranking.

| Workload | Variant | C | Rust | Rust checked | Proverb dev | Proverb release | vs C | vs Rust |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| fibonacci | idiomatic | 8,313,448 | 17,340,094 | 28,949,653 | 141,472,650 | 28,109,038 | 3.50× | 1.63× |
| fibonacci | optimized | 8.85 | 5.01 | 10.23 | 472.5 | 11.36 | 1.35× | 2.16× |
| ackermann | idiomatic | 1,913,614 | 3,357,590 | 4,164,861 | 43,924,647 | 4,047,051 | 2.21× | 1.19× |
| ackermann | optimized | 1.80 | 1.55 | 1.86 | 15.27 | 1.73 | 0.95× | 1.09× |
| collatz | idiomatic | 15,366,850 | 13,498,607 | 18,569,074 | 267,676,558 | 16,472,315 | 1.04× | 1.24× |
| collatz | optimized | 645,092 | 595,961 | 694,103 | 12,856,372 | 680,444 | 1.09× | 1.26× |
| collatz | legacy | 627,879 | 713,749 | 723,945 | 199,153,351 | 15,280,127 | 23.10× | 21.96× |
| sieve | idiomatic | 61,136 | 83,288 | 77,173 | 454,558 | 75,395 | 1.17× | 0.91× |
| sieve | optimized | 24,502 | 32,124 | 30,750 | 198,484 | 26,555 | 1.01× | 0.80× |
| sieve | odd | 9,968 | 10,615 | 9,511 | 207,257 | 11,420 | 1.17× | 1.08× |
| matmul | idiomatic | 10,966 | 9,935 | 9,504 | 576,364 | 9,096 | 0.87× | 0.93× |
| matmul | optimized | 10,777 | 8,482 | 8,429 | 520,168 | 9,378 | 0.90× | 1.02× |
| matmul | pairs | 9,981 | 8,659 | 8,645 | 372,443 | 9,505 | 0.90× | 1.07× |
| dot | idiomatic | 3,099 | 1,547 | 1,636 | 21,634 | 1,516 | 0.49× | 0.99× |
| dot | optimized | 3,277 | 1,575 | 1,706 | 22,880 | 1,697 | 0.50× | 1.08× |
| quicksort | idiomatic | 6,843 | 7,741 | 7,544 | 32,413 | 8,117 | 1.19× | 1.17× |
| quicksort | optimized | 11,724 | 5,613 | 5,251 | 33,171 | 6,050 | 0.52× | 1.08× |
| binarysearch | idiomatic | 6,702 | 6,292 | 6,109 | 50,875 | 5,891 | 0.97× | 0.95× |
| binarysearch | optimized | 2,899 | 3,178 | 3,167 | 50,154 | 2,876 | 1.00× | 0.97× |
| fnv1a | idiomatic | 88,054 | 84,829 | 78,053 | 407,326 | 85,201 | 0.99× | 0.99× |
| fnv1a | optimized | 85,348 | 86,564 | 91,329 | 438,562 | 93,473 | 1.11× | 1.12× |
| histogram | idiomatic | 8,711 | 8,123 | 8,145 | 157,811 | 8,529 | 1.00× | 1.05× |
| histogram | optimized | 8,362 | 8,100 | 8,212 | 199,059 | 7,700 | 0.99× | 0.97× |

## Reproducing this run

Use the [measured suite commit](https://github.com/nikhilgarg28/proverb/commit/0ad97302bf6928645c76cfeda4b35f09aec22070)
for the original 116 configurations. The later Fibonacci addition brings
the total to 121 including the identity control.

I built the release driver from the linked main revision, then ran the linked
suite with a clean tree on Linux x86-64, AMD EPYC 9V74, GCC 14.2.0, rustc
1.100.1 (LLVM 23.1.5) and Proverb LLVM 19.1.7. Release builds target baseline
x86-64. Cranelift dev uses the host. The shared VM exposed five CPUs and a
four-CPU quota. Timed processes ran singly on CPU 0. Some diagnostic
compilations ran on separate cores. The follow-up Fibonacci run
overlapped a validation build and a compiler rebuild. Small differences merit a repeat on
dedicated hardware.

```sh
(cd compiler && cargo build --release --locked -p proverb-driver)
python3 -m unittest discover -s perf/runtime -p 'test_*.py'
python3 perf/runtime/run.py --proverb compiler/target/release/proverb \
  --compiler-revision 07edcf62b931b2b6f089df93bd522f57385de366 \
  --cpu 0 --rounds 9 --seconds 0.15
```

The compiler sources are unchanged between these commits. Use an allowed
CPU on your machine. Each executable gets a warmup and calibration targeting
150 ms or longer. Each round uses a shuffled order. The harness validated
1,451 individual cases, the four timed inputs and all 1,044 sample checksums.
The CSV includes the call count, checksum and elapsed seconds per round,
source hashes, quartiles, and a single compile time per configuration.
Compilation uses fresh output files with warmed library and compiler caches.

### Cross-check against newer main commits

After [#320](https://github.com/nikhilgarg28/proverb/commit/91d77907502634cb3a6a1903f0c3ddf6bc608f4b),
all 116 initial configurations passed validation again. The 46 Proverb
objects were byte-identical. After [#325](https://github.com/nikhilgarg28/proverb/commit/bef754bfcbbd886c1d34bd955028cc89c641790e),
I rebuilt all 48 Proverb objects including both new Fibonacci builds,
checked 670 input cases and ran the four-input checksum for each. All
objects matched the corresponding measured binaries at the object-file
level. The timing and compiler-stage data above remain measurements on
07edcf62b. No compile-time equivalence is implied.

## Proved arithmetic in the paired Fibonacci loop

A [second suite commit](https://github.com/nikhilgarg28/proverb/commit/a9cb6598ab7bd22d392d97d2ab8e66c7c51b086a)
adds a matched `proved` row. I repeated the command above with
`--only fibonacci` and the same compiler binary for [nine more rounds](records/fibonacci-07edcf62b.csv).
All 16 configurations including identity passed 466 individual checks and
144 sample checksums. I also checked all 47 valid inputs against a Python
recurrence in each of the five new builds. The identity median was 2.06 ns.
Compare the two rows in this run. The shared host varied substantially,
especially during this follow-up.

| Workload | Variant | C | Rust | Rust checked | Proverb dev | Proverb release | vs C | vs Rust |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| fibonacci | optimized | 13.65 | 6.66 | 11.63 | 543.5 | 11.81 | 1.06× | 1.75× |
| fibonacci | proved | 15.00 | 6.84 | 7.20 | 91.29 | 8.70 | 0.59× | 1.00× |

The original optimized Proverb loop explicitly asks for the flag from
`overflowing_add` and returns an error on overflow. Removing that code and
writing `a + b` with only the entry guard failed with P0312. The checker
lacked a bound relating the accumulator values to the iteration count.

The [new loop](fibonacci/proved.prvb) guards both inputs by u32::MAX / 3.
Then a + b and a + 2b fit. With n ≤ 46, the largest pair entering an
iteration is F(44), F(45), below this bound. All three languages use
the same guards and return the same sentinel for invalid input. Increasing
both limits by one in a scratch copy caused P0312 on the second addition,
as expected. The local bounds would then permit a + 2b = 4,294,967,298.

[LLVM lowering](../../compiler/crates/backend_llvm/src/lower.rs#L446-L471)
already emits `add nuw` for a proved unsigned addition and `add nsw` for
a proved signed addition. The overflow flag requested by the old source
is a separate operation. The new pre-optimization IR has both `add nuw`
instructions. LLVM O3 also eliminated the two accumulator guards.
The 129 bytes of release .text matched the scratch wrapping loop
**byte for byte**, despite different wall times in separate runs.
The input-domain guard remains. The division between the checker proving
the additions and LLVM removing the source guards matters for dev builds,
other targets and less predictable loops.

## Where to invest next

The following are separate experiments on the optimized variants. Each used
the same CPU, harness, warmup, four input checks and timed checksums, then
15 randomized paired rounds. The [diagnostic samples](records/arrays-controls-07edcf62b.csv)
are in ns per call. Compare within an experiment. No compiler change or
relaxed arithmetic is included in the main results.

[Draft #226](https://github.com/nikhilgarg28/proverb/pull/226) already
contains implementations worth splitting out. Start with the zero-repeat
lowering, CPU selection and Cranelift arithmetic forwarders in independent
changes. Reuse its negative tests. Evaluate its complete-overwrite pass
separately. This suite adapts six of its workloads and runs without those
compiler changes. Reconcile the overlapping benchmark files before landing
work from both branches.

### 1. Give the optimizer the right CPU before running its passes

On this host, native targeting halved Proverb matrix multiplication time in
the experiment. It helped less on dot and quicksort and had no clear benefit
on binary search. The table shows medians in ns. The last column gives the
paired Proverb change with its interquartile range.

| Kernel | C baseline | C native | Rust baseline | Rust native | Proverb baseline | Proverb native | Proverb change |
|---|---:|---:|---:|---:|---:|---:|---:|
| matmul | 10,621 | 6,416 | 8,509 | 17,617 | 8,147 | 3,840 | −50% [−54%, −46%] |
| dot | 3,232 | 3,179 | 1,628 | 1,472 | 1,693 | 1,472 | −12% [−17%, −6%] |
| quicksort | 11,419 | 11,607 | 5,497 | 5,650 | 6,017 | 5,665 | −8% [−15%, −2%] |
| binarysearch | 2,999 | 2,756 | 2,961 | 2,925 | 3,060 | 3,095 | +1% [−8%, +13%] |

I used the existing baseline C and Rust builds, then changed only
`-march=native` or `-Ctarget-cpu=native` for the native builds.
For Proverb I emitted pre-optimization IR with `--backend llvm --profile dev
--emit llvm-ir` and used the LLVM 19 C API to run `default<O3>` and emit a
PIC object, at aggressive codegen optimization, using the same target
machine for both steps. The baseline used `x86-64` and empty features.
Its .text bytes matched the regular release objects for all four kernels.
The native run used LLVMGetHostCPUName and LLVMGetHostCPUFeatures. Calls
were calibrated for about 100 ms per sample.

All three native matrix kernels use AVX-512 integer multiplies. The Rust
`bench` symbol grew from 871 to 10,801 bytes, compared with 1,006 bytes for
native Proverb. Investigate unrolling and register pressure before assuming
wider vectors help. Retest multiple dimensions and CPUs, including one
without AVX-512. Add opt-in target CPU and feature selection to the driver,
include both in artifact cache keys and benchmark series, and preserve the
portable default. Track code size and compile time in the same runs.

### 2. Make proved arithmetic easier to express

I kept the input guards and replaced explicit overflowing additions and
their error propagation with wrapping additions in scratch Proverb sources.
These use a different arithmetic contract. They passed the manifest cases,
first invalid input, maximum u32 and timed checks. Fibonacci used eight
million calls per sample and Collatz used 128.

| Kernel | Checked | Wrapping probe | Paired change [Q1, Q3] | Faster rounds |
|---|---:|---:|---:|---:|
| Fibonacci | 10.14 ns | 4.87 ns | −51% [−53%, −50%] | 15/15 |
| Collatz | 659 µs | 578 µs | −14% [−18%, −8%] | 15/15 |

The [proved Fibonacci control](#proved-arithmetic-in-the-paired-fibonacci-loop)
above achieved the same release code while retaining ordinary arithmetic.
Teach the checker to carry simple range facts across loop iterations and
report which bound is missing when a proof fails. Exercise the case where
the bound is one step too weak and the overflow path is observable.

For Collatz, I confirmed that the checker accepts `(x >> 1) + 1` directly.
The outer addition of x, the step count and the accumulated total need
separate reasoning. The bound on an entire trajectory is much harder to
establish. Python enumeration is useful for the test oracle. It grants the compiler
no permission to discard an error path. Keep explicit checks wherever a
proof is missing.

### 3. Fix array construction and dev helper costs

The [Collatz compile-time experiment](#cost-of-initializing-the-collatz-table)
below points to a low-risk win at IR construction time. A different idea,
removing redundant zero fills after optimization, had little runtime
support. I re-emitted already optimized LLVM IR without running O3 again,
then compared it with copies omitting only the memset calls for input
arrays completely overwritten before use. The matrix accumulator stayed
zero-initialized. Paired changes were −6% for dot, 0% for matmul, +8% for
binary search and +16% for quicksort. Only quicksort's interquartile range
excluded zero, in the slower direction. The re-emitted baseline matched
the suite .text for dot and matmul. The other two differed, so these are
within-replay comparisons only. Samples targeted 50 ms. Defer a general
overwrite analysis until larger or memory-bound workloads show a benefit.

### 4. Measure the next bottlenecks on less predictable inputs

Add a second harness that prepares buffers outside the timed region, passes
lengths and slices to the kernel, and checks the full output afterward.
Keep the current end-to-end rows. Vary sizes across cache boundaries, include
tails around vector widths, use several random seeds and include sorted and
duplicate-heavy inputs for sorting. Compare safe Rust, checked Rust, GCC and
Clang using the same algorithms, and measure the best implementation per
language separately. Record cycles, instructions, branch misses and cache
misses where available. Include both cold builds and a one-function edit
followed by its tests. A fast dev backend pays off only if the combined
edit, compile and test time falls.

## Cost of initializing the Collatz table

The release driver spent **11.93 seconds of 12.24 seconds** in LLVM optimization for
a 400,004-byte zero-initialized array. In the earlier validation build it was
13.35 seconds of 13.75. The resulting code calls memset once before the
loop. This is a compile-time opportunity even when the runtime code looks good.

I isolated the effect by emitting LLVM IR from this exact benchmark with
`--backend llvm --profile dev --emit llvm-ir` and running LLVM 19’s
`default<O3>` with verification after each pass, x86-64, PIC and optimization
level 3. The unchanged replay produced the same machine-code text bytes as
the normal release build. The only edits were to the zero-array initialization
in a scratch copy of the IR. Each row shows two measurements of optimizer CPU
time in separate processes, with object emission outside the timer.

| Initial IR | First run | Second run |
|---|---:|---:|
| Store one zero, double with 17 memmoves, copy into place | 11,004 ms | 12,029 ms |
| Zero the temporary with one memset, retain the final copy | 66.9 ms | 67.4 ms |
| Zero the destination directly | 69.0 ms | 66.8 ms |

All six runs returned the expected four-call checksum of 43,014,435. Both changes
generated the same hot loop as the original. The increment of the loop bound
moved across the call to memset. A smaller experiment copying into an external
pointer missed this problem. Keep the actual stack temporary and use sites in
a regression test.

Start in [LLVM array repetition](../../compiler/crates/backend_llvm/src/lower.rs#L702-L729).
Use the existing zero-fill primitive on the temporary when the repeated
scalar is known to have an all-zero representation. Preserve evaluation of
the operand and every required effect. Check counts 1, 2, 1,024 and 100,001,
including a non-power of two. Keep a nonuniform byte pattern as a negative
control. Filling the destination directly needs stronger aliasing and lifetime
conditions. The temporary alone captured the measured benefit.

## What the code generator is doing

* On matrix multiplication the Proverb source now checks a small index helper
  with the postcondition `r < 1024`. This avoids repeating the same arithmetic
  proof at every subscript. In the paired variant my first direct-index probe
  exceeded 45 seconds. With the helper the release build during validation
  took 0.69 seconds. Release LLVM inlines the calls. The ordinary i-k-j loop
  contains packed integer multiplies and adds.
* Cranelift dev still calls the index helper three times per inner iteration
  of the i-k-j version, plus the multiply and add helpers. That is 163,840
  helper calls per matrix product before setup and checksum work. The index
  helper itself spills its operands and intermediates to the stack. Try a
  small, bounded inliner for pure scalar leaves and lower exact arithmetic
  wrappers directly. Preserve the result flag on overflowing operations.
  Measure first test latency and code size alongside execution time.
* The histogram uses a helper taking a mutable reference to one array of 256
  counters. LLVM lowers byte truncation and increment into the loop with no
  helper call. The four arrays still require initialization because bucket
  updates read the previous count. They are a negative control for any
  overwrite optimization.
