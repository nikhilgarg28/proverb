# How much does fusion buy without AVX?

A shared rewrite can eliminate a complete array pass before any backend
chooses instructions. Across the six cases selected by the new rule, the
geometric mean speedup was **1.58× with GCC vectorization disabled**,
**1.59× with normal GCC**, **1.71× with Cranelift**, **1.98× with
baseline x86-64 LLVM** and **2.84× with native LLVM**. The last figure
isolates the rewrite with Proverb's custom LLVM vector strategies
disabled on both sides. These are selected microbenchmarks on one VM.

The [previous study](STENCILS.md) compared the full LLVM path against an
older compiler. Here each pair uses the same compiler and backend settings.
The six-case mean measures the scalar alternative. For adjacent differences
the native compiler still prefers the faster specialized vector reduction.

## What is shared

The [pass](../../compiler/crates/codegen/src/optimize/fuse.rs) replaces a
fully populated private array with the expression that computes an element.
For example, [lag](external/lag.prvb) computes `data[i] = x[i] >> 19`
and later uses `data[i] ^ data[i + 29]`. The replacement computes the
two projections directly in the second loop. LLVM can then form
`(x[i] ^ x[i + 29]) >> 19`. The baseline x86-64 object does the XOR
first and shifts the combined result with SSE2. The same scalar rewrite
also works when the second loop has an ordered recurrence or a branch.

The release driver enables the same rule for C, Cranelift and LLVM.
It accepts one read site, or two for a one-step map. The consumer's
operators, checks and evaluation order stay intact. An applicable LLVM
vector reduction still takes precedence. See the [legality checks and
budgets](../../compiler/crates/codegen/README.md#portable-array-fusion).
There is no new proof search or construction of proof terms.

## Selected cases

Each cell gives the median of 21 paired ratios, original time divided
by rewritten time. Parentheses count faster rounds out of 21. Scalar GCC
uses the Proverb C backend with tree vectorization disabled. Both GCC
columns use baseline x86-64. The two LLVM columns allow LLVM's own
optimizer to vectorize. Baseline x86-64 permits SSE2 and excludes AVX.

| Program | Scalar GCC | GCC | Cranelift | LLVM x86-64 | LLVM native |
|---|---:|---:|---:|---:|---:|
| adjacent | 1.32× (18) | 0.95× (7) | 1.55× (18) | 1.69× (19) | 3.09× (20) |
| energy | 1.91× (21) | 1.92× (21) | 2.01× (21) | 3.35× (21) | 6.54× (21) |
| lag | 2.01× (21) | 3.09× (21) | 1.65× (20) | 2.14× (21) | 3.33× (21) |
| feedback | 1.71× (20) | 1.68× (21) | 1.66× (21) | 1.25× (21) | 1.13× (19) |
| correlation | 1.41× (12) | 1.26× (17) | 1.68× (17) | 2.76× (21) | 3.73× (21) |
| gate | 1.25× (14) | 1.37× (18) | 1.71× (17) | 1.44× (16) | 1.84× (15) |

* [Adjacent](external/adjacent.prvb) sums differences of neighboring
  projected bytes. [Energy](external/energy.prvb) squares masked words
  and sums with wrapping arithmetic. [Lag](external/lag.prvb) uses
  projections 29 positions apart. [Feedback](external/feedback.prvb)
  mixes each sample into an ordered recurrence.
* [Correlation](external/correlation.prvb) and [gate](external/gate.prvb)
  were added after choosing the cutoff. One takes products seven places
  apart. The other conditionally accumulates a mixed word. Both improved
  in all five configurations on the median, with some close comparisons.
* The [repeat run](records/portable-repeat.csv) measured random, zero,
  alternating and sparse arrays. Across those 84 rounds, correlation
  and gate won at least 72 and 79 rounds respectively in each configuration.
  GCC on adjacent won only 26, with a median 0.96×. Its original first
  loop shifted four words per `psrld`. After fusion, the scalar loop
  repeated shifts for the two neighbors. Disabling vectorization reversed
  the result to 1.27×. The other three configurations improved by 1.52–2.88×.
  This is a known cost of the shared choice. More tests of overlapping
  projections and cheap conditional consumers would inform a better rule.

## Cases outside the shared cutoff

The adapter also times each legal alternative that the cost rule declines.
These are experimental numbers. Repeating even a cheap projection can
prevent vectorization. For example, ridge and crest became branchy
scalar loops on baseline LLVM. The [contrast](external/contrast.prvb)
case repeats five producer steps at three offsets. Its native LLVM gain
came with losses on all four other configurations.

| Program | Scalar GCC | GCC | Cranelift | LLVM x86-64 | LLVM native |
|---|---:|---:|---:|---:|---:|
| ridge | 1.67× (21) | 1.66× (21) | 1.36× (19) | 0.52× (1) | 4.51× (21) |
| mix | 1.35× (17) | 3.85× (20) | 1.08× (14) | 0.79× (7) | 2.38× (18) |
| triad | 1.63× (16) | 3.71× (21) | 1.31× (12) | 0.84× (7) | 2.37× (19) |
| crest | 1.57× (17) | 0.76× (3) | 1.47× (17) | 0.30× (0) | 2.23× (21) |
| taps | 1.33× (20) | 0.74× (5) | 1.31× (17) | 1.36× (16) | 2.11× (20) |
| contrast | 0.74× (4) | 0.98× (9) | 0.84× (8) | 0.65× (3) | 1.61× (17) |

## What the specialized path still buys

The six existing programs also ran against native Rust, C and manual
assembly. Times are median ns per call. Plain LLVM uses the original
loops. Fused LLVM uses ordinary scalar IR. Full Proverb includes the
specialized reduction. The final column divides fused time by full
Proverb time in each round, then takes the median. This isolates the
additional benefit of explicit vector lowering on this host, with the
same native target throughout. The benefit includes algorithmic changes
such as counting runs of rises and using narrower accumulators.

| Program | Plain LLVM | Fused LLVM | Full Proverb | Rust | GCC | Hand | Additional speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| ridge | 1,978 | 432 | 226 | 978 | 565 | 206 | 1.92× |
| mix | 2,833 | 1,227 | 546 | 1,330 | 1,062 | 664 | 1.97× |
| triad | 1,866 | 720 | 417 | 753 | 781 | 278 | 1.44× |
| crest | 2,019 | 940 | 588 | 1,079 | 936 | 625 | 1.62× |
| taps | 2,522 | 1,189 | 1,077 | 1,160 | 1,684 | 1,044 | 1.55× |
| adjacent | 1,881 | 576 | 400 | 1,858 | 1,349 | 427 | 1.41× |

[External implementations and hand assembly](external/README.md) ·
[Byte kernels](external/stencil.S) · [Word kernels](external/peer.S)

Hand uses the faster median where both packed and ordinary assembly
were available. The native LLVM scalar rewrite captured substantial
gains, and the existing explicit vector paths still improved all six
paired medians. Comparisons against Rust, C and assembly cover these
six existing cases only.

## Cost and checks

* [Planning samples](records/portable-plans.csv) cover 55 programs.
  Thirteen had a legal scalar candidate and six met the shared cutoff.
  The median across all programs was 2.01 µs fresh and 63 ns on a
  same-image lookup. Among the six selected it was 4.83 µs and 47 ns.
  Planning includes constructing alternatives even when declined.
  This is a warm in-process measurement, excluding the frontend and
  final emission. It does not establish an edit-cycle speedup.
* The [small checker log](../log.jsonl) moved from 161.81 to 228.84 ms
  single-threaded and from 123.09 to 120.51 ms with default parallelism.
  This stage precedes the rewrite and its implementation was unchanged.
  The two wall-clock samples are too noisy to attribute a change.
* The adapter verifies each transformed runtime program structurally.
  Every binary is checked against an independent Python result and
  input contents before timing. Across the twelve programs that covered
  1,112 arrays and 13,406 binary/input comparisons. Each timed batch
  also checks its checksum. The release driver test exercises the real
  build paths on an exported function, compares dev and release output
  and checks the result for five inputs. A temporary mutation allowing
  partial fills incorrectly selected 192 writes into a 193-element array
  and failed the rejection check.

## Reproduce

Run from the repository root with a release driver in `NEW` and
`PROVERB_LLVM_LIBRARY` pointing to the shared LLVM 23 library. Choose
available logical CPUs. The main comparison used one pinned logical CPU
on a shared EPYC 9V74, rustc 1.100.1 and Proverb with LLVM 23.1.5,
and GCC 14.2. These settings compare targets on the same host.
Measurements on other CPU families are still needed.

```sh
python3 perf/runtime/external/portable.py "$NEW" --cpu 4 --rounds 21 --assembly-dir /tmp/portable
python3 perf/runtime/external/portable.py "$NEW" --only adjacent correlation gate --cpu 4 --rounds 21 --distributions
taskset -c 2 python3 perf/runtime/proofs/plans.py "$NEW"
```

Use `--rounds 0` for correctness only. On a host without AVX-512 use
`--only energy lag feedback contrast correlation gate` to omit the
assembly peers. The [runner](external/portable.py) calls a [temporary
adapter](external/portable.rs) for a single shared input array. No public
ABI changes. All implementations receive the same warm caller-supplied
array with data generation and correctness checks outside the timed loop.

In [the raw samples](records/portable-perf.csv), `novec` and `c-before` /
`c-after` use emitted Proverb C compiled at `-O2 -march=x86-64`. The
former adds `-fno-tree-vectorize`. The standalone `c` label is the native
handwritten C peer. `cl` uses Cranelift's speed setting. For each pair the
only intended change is the replacement function. For declined candidates
the probe substitutes the alternative in a fresh verified image. In both
LLVM arms it suppresses custom target selection while leaving LLVM's own
passes enabled. The separate `proverb` build retains full selection.
The runner shuffles order and calibrates calls separately for each binary.
Paired ratios can differ from ratios of the displayed medians.
