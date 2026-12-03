# Runtime comparison

Reproducible single-threaded integer benchmarks for the compiler at PR #62.
All Proverb kernels are source programs passed through the normal frontend,
core checking, erasure and native code generation. No handwritten core or C
implementation is substituted for Proverb work.

The workloads are Fibonacci, Ackermann with first argument 3, and the sum of
Collatz stopping times for starts 1 through N. Fibonacci and Ackermann are
listed by https://github.com/trizen/language-benchmarks. Collatz is included in
https://github.com/CanuteTheGreat/language-benchmarks. These are original
implementations of those mathematical problems, not copied website entries
or reproductions of the websites' published scores.

`idiomatic` means a straightforward implementation of the benchmark recurrence
(or stopping-time loop), written using each language's ordinary constructs.
The optimized variants were selected by measurements:

| Workload | C | Rust | Proverb |
|---|---|---|---|
| Fibonacci | Fast doubling | Two steps per iteration | Two steps per iteration |
| Ackermann A(3,n) | Closed form with a shift | Closed form with a shift | Closed form with binary-decomposed multiplication |
| Collatz total stopping times | Memoization within each call | Memoization within each call | Combine odd steps with their following even step |

Proverb's source frontend cannot yet express the array needed for Collatz
memoization, or the shift/trailing-zero operations used in other candidates.
No C helper substitutes for those missing capabilities. Allocation and freeing
of the C/Rust memo tables are included in the timed kernel. Proverb's paired
Fibonacci iteration was fastest in release; fast doubling was about 3% faster
in the dev screening run, within the small spread between those candidates.

The optimized variants solve the same problem but deliberately do less work. Compare languages within a row; an idiomatic/optimized speedup is
not solely a compiler optimization. No fixed answer tables are used.

The supported input domains use u32 throughout: Fibonacci 0..46, Ackermann
n=0..12, and Collatz N=0..100000. Only those domains are benchmarked. On this
Collatz domain all trajectory values fit u32 (validated independently using
Python integers). The limited source fragment excludes general arrays,
allocation-heavy and floating-point benchmarks, so this is not a general
language ranking. "Optimized" means tuned implementations tested here, not a
claim that no better algorithm or implementation exists.

The common C harness obtains input from argv, calls separately compiled
kernels without LTO, checks every result against expected values, and times
only the call loop. Inputs cycle over four neighboring values. Compilation,
process startup, validation and output are excluded. A uint64 checksum makes
all results observable. A separately compiled identity kernel measures the
harness/call overhead; this cost is reported and never subtracted.

`run.py` compiles C at GCC O3, Rust at rustc O3, Proverb dev at Cranelift none,
and Proverb release at LLVM O3. A Rust O3 build with overflow checks enabled
is an additional control: Proverb retains arithmetic checks in both profiles,
while ordinary C unsigned arithmetic and Rust release arithmetic wrap.
All chosen inputs are overflow-free. Compiler versions and exact commands
are recorded. All targets use baseline x86-64; no LTO, PGO or parallelism.

Measurements pin child processes to one allowed CPU, warm each configuration,
calibrate to at least 150 ms, then execute nine shuffled rounds. Raw samples,
checksums, build logs, source hashes, host data and compilation commands are
retained. Results report median time per kernel call and interquartile range.
Very small optimized kernels can be dominated by call/harness overhead.

Run from the repository root (requires Python 3, cc, rustc and LLVM 19):

```sh
source /workspace/proverb-env.sh  # only in the managed development workspace
python3 perf/runtime/run.py --proverb /path/to/proverb --compiler-revision <git-sha>
```

The runner's generated `build/` directory is ignored. The checked-in JSON and
report contain the actual recorded run and correctness results.

`candidates/` retains the alternatives screened by `tune.py`: simple iteration,
paired iteration and fast doubling for Fibonacci; repeated versus decomposed
multiplication for Proverb Ackermann; trailing-zero skipping versus memoization
for Collatz. `tuning.json` records the five-round screening samples. Run
`python3 perf/runtime/tune.py /path/to/proverb` after the main runner to screen
again. The final comparison is a separate nine-round run after selecting the
implementations, not a selection of the lowest individual samples.
