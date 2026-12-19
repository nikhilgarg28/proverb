# Release latency and a wider runtime suite

The compiler improvements here are concentrated in recursion and release
compilation. Compared with [e33b174ad](https://github.com/nikhilgarg28/proverb/commit/e33b174adb01b8733e095330738777d209041baf),
the **same source** sped up in five programs on both targets. All five
beat Rust and GCC on both targets. Two of those wins were on held-out
recurrences. Fibonacci was already ahead. None of the unrelated holdouts
had changed Proverb machine code.

| Target | Clear lead over both | Within 5% of both or faster | Holdouts clearly ahead | Holdouts within 5% or faster |
|---|---:|---:|---:|---:|
| Native | 6/22 | 13/22 | 2/5 | 4/5 |
| x86-64 | 8/22 | 14/22 | 4/5 | 5/5 |

The five improved programs are Ackermann, charges, paths, coupons and
layers. Native paired speedups against the previous compiler were
3.10×, 12.15×, about 47,000×, 14.97× and 16.60× respectively. Paths is a
small fixed-dimension recurrence where LLVM removed all recursive calls.
It is an outlier. A direct algorithm in any of the three languages would
make a better production implementation.

For each target, comparing linked disassemblies after removing the
temporary filename identifies changes **only** in those five programs.
The portable parser and grid leads reflect existing code. Timing changes
elsewhere, even the apparent 16% portable queue slowdown, occurred with
identical instructions. The results are measurements from one shared VM.
They cannot establish small differences reliably. Parts of the runtime
run overlapped with correctness tests on other CPUs. The two targets
share one microarchitecture.

[Runtime samples](records/broad23.csv) · [Edit samples](records/broad-edits.csv)
· [Pinned repeat](records/broad-pinned.csv) · [Object costs](records/broad-costs.csv)

## What changed in the compiler

* **Release builds.** After verification and ABI checks, lower only code
  reachable from the executable entry and named exports. The existing
  selection walk follows addresses and static tables as well as direct
  calls. Keep the original IDs. This avoids constructing LLVM IR for
  hundreds of unused standard library bodies in these small programs.
  Development builds retain the full module for inspection.
* **Recursive parameters.** A small private recurrence called with an
  integer literal from 1 to 3 can get a separate body for each level
  down to zero. One direct call must preserve that argument, and one
  or two must decrease it by a proved unit. Calls pass the actual
  arguments throughout. Dynamic callers and function addresses still
  reach the generic definition. Limit duplication to four families per
  module, seven extra bodies per family. LLVM decides whether the
  values really are constant. There are no extra assumptions.
* **Overlap with additional parameters.** In a block with two recursive
  calls, recognize different proved decrements of one argument while up
  to two other integers pass through, including evaluation temporaries.
  Expand one level. Reusing a common result still requires LLVM to prove
  that doing so preserves effects. The pass never constructs a cache or
  assumes purity. See [the policy](../../compiler/crates/backend_llvm/src/tuning.rs)
  and [call lowering](../../compiler/crates/backend_llvm/src/lower.rs).

### Why the extra expansion is conditional

GCC partially inlines Ackermann. Rust retains the recursive call.
The new Proverb object has three private levels. Level one consumes
two units per self call and checks for the overflow sentinel before
combining the results. This helps nested recurrences where a descending
call also changes the other argument.

With independent reductions the same expansion can obstruct LLVM.
In a pilot on [paths](broad/paths.prvb), expanding every level retained
recursive calls. Letting LLVM see the single-step reduction eliminated
them all. The final native function contains vector integer arithmetic
including 50 static vector multiplies. The C and Rust objects still
call their private helpers. Counting paths by a direct binomial formula
would be a different benchmark. This exceptional speedup takes more
code and constants, and should never be extrapolated to typical programs.

## How much generalizes

The ten original idiomatic sources stay unchanged. The new [matched
programs](broad/) use identical array sizes, recurrences, input streams
and result conventions within each triple. The independent Python
answers include a binomial coefficient, dynamic programming in place of
recursion, a decimal regular expression, a full cost matrix, set unions
and unbounded one-step Collatz trajectories.

* The development cases are order charges, lattice paths, a five-tap
  filter, Euclid's algorithm, periodic marking and two Collatz variants.
* The five holdouts were reserved before timing and first timed with
  the compiler policy fixed. **Coupons** changes both the offset and
  argument order. **Layers** changes the recursion and puts the constant
  second. **Decimal**, **queue** and **grid** exercise parsing, rate
  limiting and dynamic programming. These are now regression cases.
  Use fresh holdouts for future tuning.
* The previous Proverb binary exhausted the default 8 MiB stack at
  layers input 18. It returned 524287 with 32 MiB. All three sources
  therefore cap this test at 16. This is a benchmark bound. Deep
  recursion can still exhaust the stack.

## Reading the results

One shared AMD EPYC 9V74 host ran both targets. Rust 1.100.1 and Proverb
used LLVM 23.1.5. GCC was 14.2. Each build used its release settings,
O3 and the same target within a comparison. Rust overflow checks were
off. Proverb retained the existing sentinels. Every program runs through
the same [C harness](harness.c). Timings include input generation where
the source generates data, and exclude process startup and compilation.

The [runner](proofs/broad.py) pins measurements to CPU 0. After discarded
calibration and a warmup it shuffles the builds in each of eleven rounds.
A batch cycles through n, n−1, n−2 and n−3. Each binary gets its own
multiple of four calls targeting about 15 ms, since a single batch size
would undermeasure the fastest recurrence. The harness checks individual
answers and the timed checksum. The CSV records raw seconds, batch sizes
and each build's time relative to Proverb.

The first ten programs in each table are the original set. The final
five are holdouts. The tables use median nanoseconds per call and the
median of **paired Proverb time / peer time**. Smaller is better. Parentheses count faster
Proverb rounds. The [previous criteria](ASSEMBLY.md) require at least
5% less time and eight wins against each peer for a clear lead. Within
5% includes faster results. Count each program once, requiring all five
sizes of periods. The two extra Collatz variants count as separate
programs, so the 22 source triples represent fewer independent
algorithms. There is no composite speedup.

### Native

| Program | n | Proverb ns | Rust ns | C ns | P / Rust | P / C | P / previous |
|---|---:|---:|---:|---:|---:|---:|---:|
| ackermann | 9 | 1,960,587.8 | 4,209,741.2 | 2,739,585.8 | 0.458 (11) | 0.697 (10) | 0.322 (11) |
| binarysearch | 123456789 | 5,573.6 | 6,221.8 | 5,450.3 | 0.904 (10) | 1.039 (5) | 0.983 (7) |
| collatz | 100000 | 19,671,647.0 | 12,669,288.0 | 15,435,236.5 | 1.539 (0) | 1.226 (1) | 1.121 (3) |
| dot | 123456789 | 1,651.8 | 1,470.0 | 2,758.5 | 1.068 (4) | 0.529 (11) | 1.037 (4) |
| fibonacci | 35 | 1,080,804.2 | 24,146,249.8 | 12,583,057.5 | 0.051 (11) | 0.086 (11) | 0.938 (7) |
| fnv1a | 65536 | 90,679.5 | 87,350.6 | 90,601.8 | 1.065 (2) | 0.978 (6) | 1.058 (4) |
| histogram | 123456789 | 6,113.1 | 6,062.6 | 7,869.9 | 1.029 (3) | 0.755 (10) | 1.036 (3) |
| matmul | 123456789 | 3,345.5 | 3,385.3 | 7,870.0 | 0.993 (6) | 0.429 (11) | 0.966 (6) |
| quicksort | 123456789 | 8,143.8 | 7,692.1 | 7,259.3 | 1.040 (2) | 1.112 (1) | 0.960 (7) |
| sieve | 32768 | 50,618.0 | 103,412.1 | 56,861.7 | 0.489 (11) | 0.950 (6) | 0.977 (6) |
| blur | 87654321 | 7,327.8 | 6,414.7 | 11,686.0 | 1.154 (0) | 0.646 (11) | 0.997 (6) |
| charges | 39 | 190,513.7 | 2,036,631.9 | 1,274,792.4 | 0.094 (11) | 0.150 (11) | 0.082 (11) |
| gcd | 87654321 | 18,390.5 | 18,924.3 | 19,015.4 | 1.045 (5) | 0.957 (8) | 0.958 (7) |
| halves | 100000 | 14,768,058.0 | 14,417,866.2 | 13,927,268.8 | 1.020 (5) | 1.092 (2) | 1.079 (3) |
| paths | 185 | 47.8 | 1,916,577.5 | 843.2 | 2.5e-05 (11) | 0.057 (11) | 2.1e-05 (11) |
| periods | 3 | 40,566.5 | 45,401.9 | 37,893.3 | 0.885 (9) | 1.012 (5) | 0.981 (6) |
| periods | 60 | 8,625.3 | 11,837.4 | 9,745.2 | 0.801 (11) | 1.063 (4) | 1.031 (5) |
| periods | 200 | 5,109.7 | 6,692.5 | 4,796.0 | 0.779 (9) | 1.092 (3) | 1.041 (4) |
| periods | 1024 | 2,395.1 | 4,756.1 | 2,631.7 | 0.541 (11) | 0.890 (7) | 0.944 (7) |
| periods | 8192 | 1,736.8 | 3,381.7 | 1,796.3 | 0.527 (11) | 0.996 (7) | 1.004 (5) |
| runs | 100000 | 18,210,089.5 | 17,635,375.8 | 15,434,198.8 | 1.070 (3) | 1.236 (1) | 0.980 (6) |
| coupons | 46 | 153,143.5 | 1,746,676.9 | 1,272,776.0 | 0.088 (11) | 0.137 (11) | 0.067 (11) |
| decimal | 734561 | 13,146.1 | 13,217.2 | 17,166.6 | 1.030 (3) | 0.772 (10) | 0.996 (6) |
| grid | 734561 | 15,693.6 | 15,191.3 | 23,203.7 | 1.063 (4) | 0.711 (10) | 1.056 (4) |
| layers | 16 | 10,192.0 | 117,412.0 | 48,590.6 | 0.087 (11) | 0.234 (11) | 0.060 (11) |
| queue | 734561 | 8,620.0 | 8,513.6 | 12,626.8 | 1.028 (5) | 0.663 (11) | 0.967 (6) |

### Portable x86-64

| Program | n | Proverb ns | Rust ns | C ns | P / Rust | P / C | P / previous |
|---|---:|---:|---:|---:|---:|---:|---:|
| ackermann | 9 | 1,798,543.8 | 3,977,036.0 | 2,368,673.8 | 0.454 (11) | 0.761 (9) | 0.321 (11) |
| binarysearch | 123456789 | 6,480.7 | 6,507.1 | 5,948.4 | 0.924 (7) | 1.049 (4) | 1.055 (4) |
| collatz | 100000 | 16,512,635.8 | 12,663,824.8 | 16,446,207.2 | 1.343 (2) | 1.068 (4) | 0.970 (8) |
| dot | 123456789 | 1,525.8 | 1,599.8 | 3,043.1 | 0.967 (6) | 0.501 (11) | 0.985 (7) |
| fibonacci | 35 | 816,119.8 | 17,138,816.8 | 8,963,506.8 | 0.049 (11) | 0.097 (11) | 0.996 (6) |
| fnv1a | 65536 | 91,803.0 | 90,187.9 | 85,588.2 | 1.018 (5) | 1.046 (5) | 1.001 (5) |
| histogram | 123456789 | 8,807.6 | 8,191.7 | 9,248.1 | 1.128 (4) | 1.034 (5) | 1.044 (5) |
| matmul | 123456789 | 11,258.0 | 10,578.0 | 11,366.7 | 0.980 (6) | 0.857 (7) | 1.045 (5) |
| quicksort | 123456789 | 8,370.2 | 8,234.8 | 8,191.5 | 1.016 (5) | 1.061 (2) | 0.964 (6) |
| sieve | 32768 | 79,860.4 | 86,849.2 | 69,733.5 | 0.848 (9) | 1.091 (3) | 0.976 (6) |
| blur | 87654321 | 11,050.1 | 8,984.7 | 16,276.0 | 1.270 (2) | 0.710 (10) | 1.038 (4) |
| charges | 39 | 209,464.1 | 2,306,288.0 | 1,369,949.4 | 0.089 (11) | 0.161 (11) | 0.087 (11) |
| gcd | 87654321 | 30,366.7 | 29,045.1 | 23,887.0 | 1.031 (4) | 1.095 (3) | 1.097 (5) |
| halves | 100000 | 14,817,864.5 | 18,465,502.0 | 13,621,725.5 | 0.906 (9) | 1.098 (2) | 1.046 (4) |
| paths | 185 | 119.0 | 2,276,135.8 | 2,700.8 | 5.2e-05 (11) | 0.043 (11) | 4.8e-05 (11) |
| periods | 3 | 34,108.6 | 36,127.8 | 35,931.2 | 0.949 (7) | 1.043 (5) | 1.019 (4) |
| periods | 60 | 8,537.1 | 9,755.0 | 8,895.4 | 0.864 (10) | 0.956 (7) | 0.998 (6) |
| periods | 200 | 4,326.3 | 5,713.8 | 4,772.2 | 0.738 (10) | 0.918 (10) | 0.989 (6) |
| periods | 1024 | 2,433.2 | 4,061.6 | 2,791.8 | 0.567 (10) | 0.864 (8) | 1.098 (2) |
| periods | 8192 | 1,963.8 | 3,927.5 | 2,419.5 | 0.532 (11) | 0.872 (10) | 0.960 (8) |
| runs | 100000 | 16,564,938.2 | 16,517,935.8 | 13,465,140.8 | 1.018 (3) | 1.182 (1) | 1.059 (4) |
| coupons | 46 | 140,867.8 | 1,998,037.1 | 1,008,491.9 | 0.077 (11) | 0.139 (11) | 0.073 (11) |
| decimal | 734561 | 15,412.9 | 17,731.4 | 20,016.2 | 0.882 (9) | 0.828 (9) | 1.027 (3) |
| grid | 734561 | 16,343.0 | 18,423.9 | 22,893.4 | 0.919 (10) | 0.720 (11) | 0.965 (8) |
| layers | 16 | 10,197.7 | 120,495.5 | 52,333.6 | 0.091 (11) | 0.199 (11) | 0.052 (11) |
| queue | 734561 | 11,326.2 | 11,950.9 | 16,944.6 | 1.041 (5) | 0.664 (8) | 1.157 (5) |

## Adaptive vectorization

[Generate](proofs/adaptive.py) two versions of the marking loop. Short
strides call a helper eligible for vectorization. Longer strides retain
the scalar preference for nested marks on native AVX-512. With threshold
256, the native sweep and periods entries each grew from zero static
divisions and scatters to six divisions and three scatters. The portable
target is a control for the branch and code shape.

These are paired versioned / unchanged time ratios. The 256 split
saved 15% on native sweep at 4096 but cost 20% at 32768. All three
splits lost on the largest native sweep. Keep this as an experiment.
A useful follow-up is to profile trip counts and outer-loop setup costs
before deciding whether to duplicate a loop.

| Native | n | 128 | 256 | 512 |
|---|---:|---:|---:|---:|
| periods | 3 | 1.096 | 0.960 | 1.093 |
| periods | 60 | 1.209 | 1.025 | 1.106 |
| periods | 200 | 0.937 | 1.088 | 1.110 |
| periods | 1024 | 1.089 | 1.073 | 1.135 |
| periods | 8192 | 1.097 | 1.047 | 1.043 |
| sweep | 120 | 1.029 | 0.896 | 1.051 |
| sweep | 500 | 0.916 | 0.902 | 0.943 |
| sweep | 4096 | 0.865 | 0.847 | 0.915 |
| sweep | 32768 | 1.256 | 1.204 | 1.390 |

| Portable | n | 128 | 256 | 512 |
|---|---:|---:|---:|---:|
| periods | 3 | 1.000 | 1.001 | 0.990 |
| periods | 60 | 1.018 | 1.013 | 1.011 |
| periods | 200 | 1.438 | 1.073 | 1.033 |
| periods | 1024 | 1.135 | 1.219 | 1.214 |
| periods | 8192 | 1.181 | 1.101 | 1.121 |
| sweep | 120 | 0.898 | 0.862 | 1.005 |
| sweep | 500 | 1.008 | 0.886 | 0.815 |
| sweep | 4096 | 0.965 | 1.018 | 0.885 |
| sweep | 32768 | 1.230 | 1.060 | 1.148 |

## Proof-backed Collatz fusion

The original one-step benchmark stays in the comparison. These are
separate source experiments. No compiler rule recognizes Collatz or
assumes termination.

For odd x greater than one, 3x+1 is even and greater than one. The
following division therefore always executes when the update fits.
Writing x = 2q+1 gives a fused result of 3q+2. The original intermediate
6q+4 fits in u32 exactly when q ≤ 715827881. [Halves](broad/halves.prvb)
checks that bound before the proved arithmetic. It counts two steps for
odd inputs and one for even inputs. Length and total additions retain
overflow checks. [Runs](broad/runs.prvb) instead masks the candidate
before multiplication to move a parity branch out of the hot path.
The native object has a conditional move, but the dependency chain
still costs time.

| Source / control | Native | Portable |
|---|---:|---:|
| Halves / original | 0.903 | 0.857 |
| Halves / guarded one-step | 0.918 | 0.906 |
| Halves / earlier paired steps | 1.055 | 1.009 |
| Runs / original | 1.075 | 0.973 |
| Runs / guarded one-step | 1.079 | 0.950 |
| Runs / earlier paired steps | 1.228 | 1.130 |

Keep [paired steps](proofs/pairsteps.prvb) as the simpler fast example.
The division-first variant beats the original on both targets and trails
the C translation. Each trial ran alongside fresh controls.
A trailing-zero experiment stopped at P0300 because the public u32
method has a pending body. The backend already has a count instruction.
Connecting the two needs a checked library implementation.

## Release costs

The [edit test](proofs/edit.py) creates a package and changes a cross-module
helper from addition to subtraction. Both versions call a generic identity
function. Every executable must exit
with 42 before the edit and 8 afterward. The sysroot is warm. Runs
alternate compiler order and discard the first pair. The first nine-round
sample showed a large movement even in the development control. The
second sample pins both compilers to CPUs 1 and 2. Entries are independent
medians before → after.

### Nine pairs with default scheduling

| Sample | Total ms | Lower ms | Setup + verify ms | Optimize ms | Object ms | Text B |
|---|---:|---:|---:|---:|---:|---:|
| dev clean | 256.88 → 221.05 | – | – | – | – | 38497 → 38497 |
| dev edit | 256.68 → 193.71 | – | – | – | – | 38497 → 38497 |
| release clean | 262.80 → 215.45 | 1.32 → 0.37 | 17.57 → 7.00 | 21.21 → 3.45 | 1.57 → 1.90 | 262 → 262 |
| release edit | 272.22 → 205.30 | 1.41 → 0.34 | 17.55 → 5.02 | 20.28 → 2.57 | 1.72 → 1.68 | 262 → 262 |

### Eleven pairs on CPUs 1 and 2

| Sample | Total ms | Lower ms | Setup + verify ms | Optimize ms | Object ms | Text B |
|---|---:|---:|---:|---:|---:|---:|
| dev clean | 247.77 → 254.83 | – | – | – | – | 38497 → 38497 |
| dev edit | 209.27 → 225.80 | – | – | – | – | 38497 → 38497 |
| release clean | 250.07 → 230.03 | 2.00 → 0.21 | 14.40 → 4.74 | 22.04 → 2.62 | 1.76 → 1.64 | 262 → 262 |
| release edit | 294.88 → 230.85 | 2.07 → 0.20 | 14.93 → 4.45 | 21.61 → 2.65 | 1.85 → 1.69 | 262 → 262 |

The eleven-pair repeat gives a median paired total reduction of 21.4%
for clean release (9/11 wins) and 18.3% for an edit (7/11). LLVM
optimization of the edit fell from 21.61 ms to 2.65 ms, consistent
with the first sample. The development edit had only a 0.3% paired
difference. Unpinned and pinned development totals moved in opposite
directions. Treat the backend stage reduction as stronger evidence
than the end-to-end percentages.

The small checker records in [the compile log](../log.jsonl) moved
from 180.17 to 141.00 ms on one thread and 108.42 to 120.13 ms with
default workers. This checker runs before LLVM and was unchanged.

### Release object costs

The [object sample](proofs/costs.py) uses five measured pairs per case,
with native release optimization. Text and read-only data sizes come
from the relocatable object. The path-counting speedup has a real
footprint cost.

| Sample | Total ms | Lower ms | Setup + verify ms | Optimize ms | Object ms | Text B | Read-only B |
|---|---:|---:|---:|---:|---:|---:|---:|
| ackermann | 352.96 → 231.00 | 2.07 → 0.64 | 24.69 → 6.99 | 41.52 → 14.13 | 3.05 → 3.82 | 106 → 259 | 0 → 0 |
| paths | 282.16 → 240.99 | 1.60 → 0.53 | 17.46 → 5.19 | 37.78 → 14.32 | 3.15 → 12.93 | 125 → 2182 | 0 → 2316 |
| charges | 259.34 → 244.40 | 1.23 → 0.34 | 14.85 → 5.63 | 31.83 → 5.32 | 3.64 → 3.31 | 102 → 137 | 0 → 0 |
| coupons | 255.51 → 230.83 | 1.67 → 0.40 | 19.62 → 6.30 | 34.90 → 5.35 | 3.69 → 3.47 | 104 → 155 | 0 → 0 |
| layers | 428.75 → 310.22 | 3.29 → 0.62 | 26.98 → 9.45 | 41.03 → 8.58 | 4.16 → 4.46 | 104 → 131 | 0 → 0 |
| grid | 556.92 → 850.52 | 4.37 → 0.91 | 31.83 → 34.49 | 57.80 → 16.08 | 10.46 → 8.75 | 474 → 474 | 0 → 0 |
| decimal | 369.40 → 541.66 | 1.55 → 0.48 | 15.47 → 7.62 | 37.33 → 10.10 | 4.56 → 5.47 | 570 → 570 | 0 → 0 |

Grid and decimal had slower total medians despite faster LLVM
optimization. Both showed large variation, with grid taking 355–1554 ms
on the new driver. A [nine-pair repeat](records/broad-recheck.csv) on
one CPU also measured process CPU time. Grid fell from 333 to 291 ms
wall time (8/9 wins) and 344 to 301 ms CPU. Decimal fell from 326 to
268 ms wall time (9/9) and 335 to 278 ms CPU. The earlier total
regressions did not reproduce. The object table retains the first run.

## Correctness and next work

* [Domain checks](proofs/domains.py) cover every accepted Ackermann,
  charges, paths, coupons and layers input plus sentinels. For both
  fused loops a test-only export checks each trajectory from 0 through
  100000 and six large values against one-step Python arithmetic.
  Twelve prefix or sentinel calls per variant use the original export.
  This avoids a quadratic pass over all prefixes.
* Both targets passed all 126 existing configurations and the existing
  exhaustive Fibonacci, tiling and sieve checks. The differential run
  compared 307 programs with Lean across 2082 backend executions, with
  64 model skips and zero disagreements. LLVM 19 and 23 passed the
  backend unit tests and selected driver tests. Widening the rank budget
  or accepting a changed carry argument broke the new unit test. An
  incorrect fused count failed the oracle on input 3. Weakening the
  bound past what the multiply and add can tolerate failed with P0312.
* Next, test stencil loops with several window widths. Native blur lost
  to Rust by 15% and portable by 27%. The native Proverb entry has 11
  static vector multiplies versus Rust's four. Inspect unroll factors,
  redundant loads and vector width separately before adding hints.
  The native dot products already have 64 static vector multiplies on
  each side, so a blanket increase in unrolling has little support.
* For partitions and searches, collect branch and cache counters on
  random, sorted and duplicate-rich inputs on dedicated hardware. Test
  branchless alternatives with fresh holdouts. For compilation, separate
  frontend and sysroot costs from LLVM startup in a persistent process.
  Keep compile latency and object size in the acceptance criteria.

## Reproduce

Use a release driver built at e33b174ad as `$OLD` and the new one as
`$NEW`. Select the same LLVM shared library for both. The original run
used native then portable and collected halves separately with fresh
controls. The command below includes all workloads in each target run.

```sh
export "$(bash .github/scripts/llvm23.sh)"
for cpu in native x86-64; do
    python3 perf/runtime/run.py --proverb "$NEW" --target-cpu "$cpu" --validate-only
    python3 perf/runtime/proofs/exhaustive.py "$NEW" --target "$cpu"
    python3 perf/runtime/proofs/domains.py "$NEW" --target "$cpu"
    python3 perf/runtime/proofs/broad.py "$NEW" --before "$OLD" --target "$cpu" \
        --experiments --assembly-dir /tmp/broad-asm > "broad-$cpu.csv"
done
python3 perf/runtime/proofs/edit.py "$OLD" "$NEW" --rounds 9 > edits.csv
taskset -c 1,2 python3 perf/runtime/proofs/edit.py "$OLD" "$NEW" --rounds 11 > pinned.csv
python3 perf/runtime/proofs/costs.py "$OLD" "$NEW" --rounds 5 > costs.csv
taskset -c 3 python3 perf/runtime/proofs/costs.py "$OLD" "$NEW" --only grid decimal --rounds 9 --cpu-time > recheck.csv
```
