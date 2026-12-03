# Runtime comparison: C, Rust and Proverb

On these three integer workloads, the LLVM release backend is within 1–5% of Rust O3 with overflow checks enabled. Ordinary Rust release and C remain faster on the straightforward programs. The optimized comparison also measures algorithm and available frontend capabilities: C/Rust can use a memo table for Collatz; current Proverb source cannot.

## Recorded setup

- Compiler base: Proverb `8b9374828fbfabe317cded88b135416829f74911` (PR #62), LLVM 19.1.7; Cranelift 0.138.0 with optimization disabled for dev.
- C: cc (Debian 14.2.0-19) 14.2.0, `-O3 -march=x86-64`; Rust 1.100.1 / LLVM 23.1.5, O3, baseline x86-64. A separate checked-Rust build changes only `overflow-checks=on`.
- Host: INTEL(R) XEON(R) PLATINUM 8573C; pinned to logical CPU 0 on the same shared Linux machine. All programs single-threaded. No LTO, PGO or native-CPU tuning.
- Nine shuffled measurement rounds, after validation, warmup and calibration targeting 150 ms per sample. Every table value is the median batch time divided by the number of calls. Compilation, startup and output are excluded; allocation inside a kernel is included.
- Four runtime inputs cycle within each batch: Fibonacci 35,34,33,32; Ackermann A(3,n) for n=9,8,7,6; Collatz stopping-time totals through N=100000,99999,99998,99997.
- These are original implementations of the mathematical workloads listed in [trizen/language-benchmarks](https://github.com/trizen/language-benchmarks) and [CanuteTheGreat/language-benchmarks](https://github.com/CanuteTheGreat/language-benchmarks/blob/main/BENCHMARKS.md). This is not a reproduction of their published scores. Values use u32 and bounded inputs so all three languages can execute the same problem.

## Straightforward benchmark implementations

These preserve the same recursive recurrence or stopping-time loop across languages. “Idiomatic” refers to straightforward implementations of those benchmark definitions, not a recommendation to use exponential recursion in production. All times below are milliseconds per call.

| Program | C O3 | Rust O3 | Rust O3 checked | Proverb dev | Proverb release |
|---|---:|---:|---:|---:|---:|
| Fibonacci | 7.680 | 17.445 | 31.232 | 44.360 | 31.769 |
| Ackermann | 1.777 | 3.782 | 4.905 | 16.717 | 4.971 |
| Collatz | 21.043 | 14.994 | 26.407 | 85.843 | 27.592 |

The checked-Rust control matters: Proverb checks u32 addition, subtraction and multiplication in both profiles. C unsigned arithmetic and ordinary Rust release arithmetic wrap. Inputs never overflow, but a guard can still cost time. The Rust on/off pair isolates that policy within one compiler; the C/Rust/Proverb results also differ in compiler and optimizer versions. These measurements do not identify every cause of a performance difference.

## Tuned implementations

Algorithms may differ across languages in this table. See the [algorithm matrix](README.md) and [screening data](tuning.json). “Optimized” means the fastest practical candidates tested, not a global optimum. Candidate selection was followed by this independent nine-round comparison. The same Proverb source is used for dev and release.

| Program | Unit per call | C O3 | Rust O3 | Rust O3 checked | Proverb dev | Proverb release |
|---|---|---:|---:|---:|---:|---:|
| Fibonacci | ns | 7.932 | 4.856 | 10.122 | 110.041 | 10.349 |
| Ackermann | ns | 1.435 | 1.472 | 1.433 | 10.208 | 2.388 |
| Collatz | ms | 0.839 | 0.605 | 1.058 | 68.248 | 21.089 |

- Fibonacci: fast doubling was best for C; paired iterative updates were best in Rust and Proverb release. This replaces exponential recursion with logarithmic or linear work, so the enormous improvement is principally algorithmic. Fast doubling was about 3% faster than paired updates in the Proverb dev screening run; the release winner is used in both profiles for a common-source comparison.
- Ackermann: for the selected family, A(3,n) = 2^(n+3) − 3. C/Rust use a shift; Proverb decomposes the exponent into multiplications because source shifts are not yet lowered. The identity-kernel harness floor was **1.43 ns/call**, so the C/Rust optimized Ackermann numbers are overhead-limited. Do not infer a precise language speed ratio from this row.
- Collatz: C/Rust allocate and free a memo table on every call; those costs are included. Proverb instead combines each odd step with its following even step. Both solve the same stopping-time sum, but do different work. Its 25–35× release gap against the memoized C/Rust versions is not evidence that LLVM lowering is 25–35× slower. The direct matched-loop row is the appropriate comparison for that question.

## Correctness and limitations

- 453 configuration/input checks passed before timing; every timed batch validates all four expected outputs and its accumulated checksum.
- Python integer references validate Fibonacci, Ackermann's formula (also cross-checked against the small recursive recurrence), and all Collatz starts through 100000. The largest observed Collatz trajectory value is 1,570,824,736, below u32's maximum.
- Negative controls deliberately return a wrong answer, first during warmup validation and then only during timed calls. The harness rejects both rather than reporting a deceptively fast timing.
- Separate compilation without LTO and runtime argv inputs prevent the harness from replacing calls with constants. Results contribute to an observable uint64 checksum. No fixed answer tables or cross-call result caches are used.
- Array and shift source probes both receive P0300 at this compiler revision. All measured Proverb kernels use the real source frontend; none use handwritten core or C helpers for their computation.
- This sample covers integer arithmetic, branches, loops and recursion. It does not assess floating point, vectors, bulk memory, I/O, real-world applications or overall language performance. Measurements on a shared machine vary; the raw samples and IQR below show the observed spread.

## Interquartile ranges

The 25th–75th percentiles of the nine per-call batch measurements, using the same units as above. No outliers are discarded.

| Program / version | Unit | C | Rust | Rust checked | Proverb dev | Proverb release |
|---|---|---:|---:|---:|---:|---:|
| fibonacci / idiomatic | ms | 7.620–8.157 | 17.262–18.680 | 30.787–31.498 | 44.304–44.894 | 31.256–32.132 |
| fibonacci / optimized | ns | 7.800–8.075 | 4.822–5.001 | 10.039–10.212 | 109.498–112.197 | 10.244–11.098 |
| ackermann / idiomatic | ms | 1.766–1.885 | 3.758–3.859 | 4.849–5.001 | 16.553–17.062 | 4.816–4.982 |
| ackermann / optimized | ns | 1.424–1.456 | 1.404–1.579 | 1.374–1.459 | 9.977–10.300 | 2.312–2.568 |
| collatz / idiomatic | ms | 20.427–21.249 | 14.819–15.699 | 25.838–28.309 | 83.591–87.628 | 27.283–27.777 |
| collatz / optimized | ms | 0.825–0.860 | 0.575–0.629 | 1.056–1.079 | 68.094–69.905 | 20.672–22.736 |

## Reproduce and inspect

- [Runner and methodology](README.md), [main runner](run.py), [negative harness controls](test_harness.py).
- [Fibonacci sources](fibonacci/), [Ackermann sources](ackermann/), [Collatz sources](collatz/). Each has readable and optimized C, Rust and Proverb files.
- [Raw samples, commands, toolchain versions and source hashes](results.json); [alternative sources](candidates/) and [screening measurements](tuning.json).
- Rebuild the compiler from the recorded base before rerunning. Its executable SHA-256 is recorded; the benchmark sources were uncommitted at measurement time and are identified by per-file hashes.
