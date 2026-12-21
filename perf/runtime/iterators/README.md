# Iterator workloads

These are paired entries for 34 existing benchmarks. Keeping the old
sources lets us measure lost optimizations and keeps the compiler regression
tests that expect particular plans meaningful. The iterator track is run
by [compare.py](compare.py). The existing runners still use the original
entries.

## What changed

* [FNV-1a](fnv1a.prvb) folds a range. [Dot](dot.prvb) and
  [buckets](buckets.prvb) use stateful maps and wrapping folds. Each
  produces the same pseudorandom sequence in order, without staging it.
  Decimal, segments and crossings use range loops.
* All eleven external holdouts, six external workloads and chain use
  range iteration. A single consumer reads projected values directly.
  Seven window kernels also have a [staged control](staged) that retains
  the intermediate array. This separates changing the loop syntax from
  changing memory traffic. A direct window can compute a projection more
  than once.
* Six applications share a [checked span copy](span.prvb). Merge also
  iterates over the offset table. Aggregate iterates over the output bins,
  graph over each node's four edges, map over the old table during growth
  and DEFLATE over the code tables. The last two edits are applied in
  `source()` to keep the original applications in one place. Variable
  length records, match searches, probing and the JSON parser's token
  cursor still use their data-dependent loops. These application timings
  measure the whole function, even when only a small part changed.

## Controls and reproduction

Use a Linux x86-64 machine with AVX-512 for the assembly controls, GCC,
Rust, Python and the project's LLVM 23 setup. Set PROVERB_LLVM_LIBRARY
to the selected shared library. From the repository root run

```sh
(cd compiler && cargo build --locked --release -p proverb-driver)
PV=${CARGO_TARGET_DIR:-compiler/target}/release/proverb
I=perf/runtime/iterators
export RUST_MIN_STACK=16777216
python3 "$I/compare.py" "$PV" /tmp/iter --cpu 2
python3 "$I/report.py" /tmp/iter
taskset -c 3 python3 "$I/check_cost.py" "$PV" fnv1a dot buckets energy lag chain binary graph map deflate > /tmp/check.csv
```

Choose available CPUs on your host. Use `--cases lag energy` for a subset.
Use a fresh directory for a new build. Use `--builds 0` to remeasure
existing objects. The seed controls application inputs and timing order.
The external arrays and scalar inputs deliberately stay fixed.

* **Full** uses release Core planning, packed shared plans and LLVM target
  selection. **Hints** uses reference erasure and original bodies, with
  recursive specialization and loop tuning disabled. Both run LLVM at
  native O3 with the normal proof exports, including llvm.assume, no-wrap
  flags, unreachable and checked borrow attributes where applicable.
  This tests whether LLVM can handle the original code with the available
  hints. It cannot isolate the marginal effect of the assume intrinsic.
  The compile CSV counts calls before LLVM optimization, including calls
  in helpers. Some kernels have zero. Identical objects are stronger
  evidence of parity than small timing differences.
* The benchmark-only adapter uses the existing streams probe to expose
  the checked private root after validating its signature. The harness
  supplies complete initialized arrays and disjoint output storage. No
  new proof search or compiler switches are added to production.
* Scalar cases check eight seeds against Rust and C. They time 32768
  for FNV and 0x6192beef otherwise. Array cases check the external
  suite's edge and random inputs against Python, including input
  preservation, then time the last random input. Rust, C and assembly
  use the same native call batches. Apps compare return lengths and every
  output byte. LZ4 and DEFLATE compression also round-trip through
  independent decoders. The map processes 200000 keys from 50000 possible
  values. Raw DEFLATE processes 512 KiB sampled in 128-byte blocks from
  a dictionary of 512 blocks.
* Each timed cell uses 21 shuffled batches on one logical CPU. Values
  below are median thread CPU nanoseconds per call. The last column
  compares the two iterator objects exactly. Geometric means weight
  workloads equally and use only rows with the indicated peer. Missing
  peers were unmeasured. Application peers are outside this comparison.

## Results on the PR stack

Compiler 849fd6784 on top of #348 at ca2f44297, AMD EPYC 9V74, LLVM
23.1.5, Rust 1.100.1 and GCC 14.2. CPU 2 for runtime. The shared host
was noisy. See [samples](../records/iter-runtime-328.csv),
[repeat with seed 348](../records/iter-runtime-348.csv),
[object hashes](../records/iter-objects.csv) and
[build phases](../records/iter-compile.csv). The first run measured
map and DEFLATE separately. The repeat runs all 34 in order.

**All 34 iterator objects match across policies**, as do all seven
staged controls. 29 iterator modules contain at least one explicit
assume. FNV, dot, buckets, decimal and segments have none. The measured
runtime differences between the two iterator columns are noise. The
original loop objects differ across policies on 18 of 34 cases. This
does not establish how much any individual LLVM hint contributes.

**Changing the source matters.** In lag, the two-range version writes
and rereads an array. Its object matches the original hints build. Moving
the projection to the two reads in one range produces the original
optimized object under both policies. Contrast benefits from the same
source change. Where projections are expensive or reused many times,
recomputing them may cost more.

**Current rewrites miss important shapes.** The original dot and buckets
loops produce packed AVX-512 arithmetic. The stateful iterator versions
retain a serial scalar multiply chain. In framing, the early-return
range loop uses scalar compares while the optimized original compares
16 words per vector mask. Prioritize exposing counted loops and their
existing bounds to the shared passes before matching specific adapters.
Keep the early exit and evaluation order unless the compiler already
knows the extra reads and operations are safe.

## Iterator and compile limitations

* Arrays and slices lack a direct iterator like Rust's `x.iter()`.
  On a borrowed eight-element u32 array that expression failed with
  P0300. Indexing with `for i in 0usize..8usize` works. The equivalent
  `(0usize..8usize).fold(0u32, [&x] |s,i| s.wrapping_add(x[i]))`
  failed with P0312. The callback lacks the range's index proof.
* The checker rejected the original checked span copy after changing
  its loop to `for i in 0usize..len`. Even an explicit proof of
  `i < len` failed. Keeping a redundant guard works. Aggregate needed
  a guard for derived output indices. A stateful map over digits
  consumed by a `for` loop failed with P0200. The measured decimal
  source advances the generator inside the range loop.
* [Single-driver release checks](../records/iter-check.csv) show a
  substantial checker cost on some indexed ranges. Below are independent
  medians of three trials on CPU 3, in milliseconds. These checks
  exclude LLVM. The separate build CSV uses elab and erase, which check
  Core twice and include serialization. It has one observation per cell.
  Packing is included in lowering. Neither measures incremental edits.
  The most extreme case, aggregate, took 18–21 seconds just to elaborate
  with the range loop versus 0.31–0.39 seconds originally. Both
  policies paid that cost before any LLVM work.

| Program | Original total | Iterator total | Original Core check | Iterator Core check |
|---|---:|---:|---:|---:|
| fnv1a | 263 | 290 | 10 | 35 |
| dot | 302 | 305 | 62 | 37 |
| buckets | 278 | 360 | 43 | 65 |
| energy | 266 | 416 | 17 | 191 |
| lag | 283 | 654 | 20 | 375 |
| chain | 323 | 451 | 56 | 201 |
| binary | 448 | 524 | 133 | 273 |
| graph | 818 | 6099 | 546 | 5823 |
| map | 862 | 622 | 403 | 419 |
| deflate | 2958 | 3304 | 2732 | 3107 |

## Per-program runtime in nanoseconds

### Generated

| Case | loop-hints | loop-full | iter-hints | iter-full | rust | c | Same object |
|---|---:|---:|---:|---:|---:|---:|---|
| fnv1a | 39,285.4 | 38,750.1 | 38,697.0 | 41,866.7 | 39,189.2 | 38,177.0 | yes |
| dot | 1,282.7 | 85.9 | 1,440.7 | 1,379.2 | 1,310.7 | 2,843.1 | yes |
| buckets | 9,072.1 | 699.3 | 16,271.2 | 16,025.1 | 8,889.1 | 16,210.6 | yes |
| decimal | 11,218.8 | 11,569.5 | 10,044.3 | 10,182.6 | 11,303.7 | 16,134.1 | yes |
| segments | 32,299.4 | 30,139.1 | 29,477.5 | 32,258.5 | 29,931.7 | 58,622.8 | yes |
| crossings | 3,166.0 | 188.7 | 2,994.7 | 3,131.1 | 2,936.7 | 5,246.2 | yes |

Geometric mean speedup of iter-full over loop-hints 0.905×, loop-full 0.233×, iter-hints 0.972×, rust 0.884×, c 1.447×.

### External

| Case | loop-hints | loop-full | iter-hints | iter-full | staged-hints | staged-full | hand | rust | c | Same object |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| energy | 422.7 | 103.5 | 95.8 | 98.6 | — | — | 127.8 | 95.0 | 145.1 | yes |
| lag | 484.3 | 209.3 | 193.9 | 202.3 | 484.8 | 451.1 | 211.3 | 206.5 | 208.2 | yes |
| feedback | 2,103.4 | 1,909.4 | 2,029.1 | 2,058.8 | — | — | 2,526.9 | 1,940.0 | 1,854.0 | yes |
| contrast | 1,309.0 | 1,363.4 | 752.5 | 731.0 | 1,302.8 | 1,268.4 | 928.2 | 742.8 | 751.5 | yes |
| correlation | 867.4 | 287.8 | 267.9 | 276.6 | 870.2 | 901.0 | 289.0 | 289.7 | 295.7 | yes |
| gate | 129.3 | 72.6 | 74.4 | 70.9 | — | — | 57.1 | 70.9 | 76.7 | yes |
| scale | 667.8 | 335.7 | 469.4 | 444.0 | 652.4 | 673.3 | 319.8 | 443.6 | 448.2 | yes |
| slope | 2,170.5 | 1,902.0 | 2,465.9 | 2,067.0 | 2,045.5 | 2,178.3 | 2,627.7 | 2,123.4 | 2,037.3 | yes |
| delta | 639.8 | 237.0 | 243.6 | 248.9 | 630.2 | 651.0 | 289.2 | 334.8 | 255.5 | yes |
| echo | 1,662.5 | 1,591.6 | 1,538.6 | 1,471.8 | 1,759.4 | 1,766.3 | 1,981.1 | 1,652.7 | 1,948.8 | yes |
| calibration | 377.6 | 165.9 | 165.9 | 173.2 | — | — | 157.5 | 170.5 | 169.7 | yes |
| moments | 533.6 | 130.9 | 131.7 | 135.0 | — | — | 165.8 | 121.7 | 203.4 | yes |
| framing | 724.4 | 221.9 | 821.3 | 932.3 | — | — | 245.8 | 228.8 | 1,461.7 | yes |
| words | 1,515.6 | 535.6 | 518.7 | 539.0 | — | — | 523.1 | 547.5 | 628.2 | yes |
| drawdown | 3,154.4 | 2,589.3 | 2,847.4 | 2,852.9 | — | — | 2,583.7 | 2,702.5 | 2,385.5 | yes |
| routes | 30,052.0 | 30,867.8 | 31,828.0 | 30,960.1 | — | — | 30,800.2 | 29,678.2 | 30,521.5 | yes |
| frequency | 1,930.2 | 1,958.6 | 1,904.2 | 1,995.7 | — | — | 1,674.7 | 1,929.9 | 2,489.8 | yes |
| chain | 1,006.8 | 157.3 | 303.4 | 321.4 | — | — | 152.8 | 308.3 | 173.3 | yes |

Geometric mean speedup of iter-full over loop-hints 1.773×, loop-full 0.895×, iter-hints 0.995×, staged-hints 1.791×, staged-full 1.808×, hand 0.928×, rust 0.933×, c 1.068×.

### Applications

| Case | loop-hints | loop-full | iter-hints | iter-full | Same object |
|---|---:|---:|---:|---:|---|
| binary | 27,984.9 | 25,775.9 | 28,605.4 | 28,088.7 | yes |
| buffer | 47,908.1 | 49,675.5 | 51,418.5 | 46,955.8 | yes |
| csv | 631,628.8 | 588,162.4 | 611,907.5 | 562,922.2 | yes |
| merge | 87,169.9 | 94,319.0 | 89,883.3 | 90,564.5 | yes |
| lz4 | 305,673.2 | 298,212.3 | 300,129.6 | 286,688.6 | yes |
| lz4_encode | 1,140,501.5 | 1,140,621.5 | 1,127,847.5 | 1,124,668.0 | yes |
| aggregate | 126,547.0 | 124,686.6 | 123,549.3 | 127,965.8 | yes |
| graph | 916,289.0 | 922,558.5 | 958,865.7 | 876,150.0 | yes |
| map | 1,803,745.0 | 1,873,628.0 | 2,098,532.0 | 1,935,180.0 | yes |
| deflate | 3,611,977.0 | 3,592,312.0 | 3,557,686.0 | 3,601,451.0 | yes |

Geometric mean speedup of iter-full over loop-hints 1.014×, loop-full 1.010×, iter-hints 1.036×.
