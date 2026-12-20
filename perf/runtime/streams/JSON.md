# Matched JSON parsing and proof-dependent bounds

The practical question is how much performance is left after the
implementations do the same work. These experiments use compiler
[60832a6a9](https://github.com/nikhilgarg28/proverb/commit/60832a6a9d25407a70ba66acc92e5b752231e6e9).
They change checked programs and compare the generated code. No new
compiler rewrite, inference rule or proof search was added.

## Would iterators make fusion redundant?

[Three single-pass programs](../external/direct) isolate the benefit of
writing the loop that a streaming iterator could lower to. Each was
checked on 94 externally supplied arrays. Times below are median ns per
call over 31 rounds on the final array. [Raw measurements](../records/single-pass.csv).

| Case | Two passes, fusion off | Two passes, normal build | Single pass | Rust | C | Hand assembly |
|---|---:|---:|---:|---:|---:|---:|
| Energy | 579 | 136 | 136 | 135 | 157 | 151 |
| Correlation | 973 | 337 | 336 | 337 | 352 | 351 |
| Contrast | 1,492 | 1,497 | 751 | 758 | 777 | 989 |

Energy and Correlation had **byte-identical objects** for normal and
single-pass Proverb on native, x86-64 and x86-64-v3. For Contrast the
planner declined fusion on native. The single-pass version recomputes a
projection at three offsets and eliminates an intermediate array. It
roughly halved runtime here. Its code differs on all three CPUs. This
is evidence for exposing the streaming form directly. The test does
not predict how well a future iterator abstraction will inline or how
often an application will still materialize an intermediate collection.

## Contract and controls

The [Proverb program](json_values.prvb) reuses the [lexer](grammar.prvb)
from the original tape experiment. The [safe Rust parser](json_peer.rs)
and [C parser](json_peer.c) are separate implementations. The assembly
column is C with a [handwritten AVX2 string scanner](json_scan.S).
It changes one component. No other part of the parser is hand-written
assembly. The older [serde visitor](README.md) did extra conversion work
for a smaller output. Its figures belong to a separate comparison.

* **Structural** produces one seven-byte record per key, value, opening
  or closing delimiter. The tag is the JSON punctuation, `k` for keys,
  `"` for string values, `0` for numbers, or the first character of a
  literal. Two little-endian 24-bit offsets give the half-open span in
  the original UTF-8 bytes, including string quotes. Duplicate keys and
  input order survive. The parser checks UTF-8, escapes, surrogate pairs,
  numeric syntax and the complete input.
* **Decoded** adds a 24-bit length and UTF-8 bytes for keys and strings.
  Each number adds one sign byte, a little-endian u64 coefficient and
  a little-endian i32 decimal exponent. For example, `-1.20e3` becomes
  (1, 120, 1). The tape preserves negative zero. Conversion accepts up
  to 19 mantissa digits and six explicit exponent digits. Structural
  validation has no such restriction. These are bounded, exact decimal
  values. The experiment does not measure binary64 rounding, allocating
  a DOM, or deserializing typed objects.
* Both use a 128-level stack and separate 2 MiB input and output buffers.
  On syntax or numeric-domain failure the return is `0x80000000 | pos`,
  where pos is the rejected token's first byte or the position of a
  missing token. Capacity and API failures return `0xffffffff`. Ignore
  partial results on failure. This API requires disjoint buffers.

The [test harness](json_match.py) uses Python's parser plus an independent
byte lexer and Decimal to compare the **entire output**. A fixed suite
checks expected error offsets. On random invalid mutations Python checks
rejection and all peers must agree on the offset. Tests cover truncation,
zero and short output buffers with canaries, all 256 byte values in each
of 32 scanner lanes, 128/129 nesting and inputs ending at the capacity
boundary. The primary run made 215,314 differential calls, plus checks
for invalid API arguments and each timed file. Three separate negative
builds remove a required bound and must fail proof checking.

## Runtime

MiB of input per second, higher is better. Each table uses the first run.
The first four columns use eight-byte classification and scalar string
decoding. The last four also copy eight plain bytes at a time when
decoding. In structural mode decoding is skipped. Variation between the
two groups in that mode is a useful noise and code-layout control.

### Structural

| Input | Proverb | Rust | C | C + ASM | Proverb 8 | Rust 8 | C 8 | C 8 + ASM |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| twitter.json | 805 | 734 | 837 | 996 | 817 | 743 | 865 | 970 |
| citm_catalog.json | 950 | 851 | 1,002 | 1,048 | 891 | 850 | 872 | 1,066 |
| numbers | 671 | 714 | 720 | 773 | 674 | 698 | 787 | 758 |
| strings | 5,104 | 5,284 | 5,767 | 18,253 | 5,209 | 5,160 | 5,535 | 19,284 |
| escaped | 404 | 448 | 443 | 458 | 424 | 481 | 447 | 445 |
| telemetry | 443 | 474 | 451 | 801 | 424 | 474 | 430 | 677 |
| unicode | 656 | 687 | 646 | 875 | 658 | 712 | 673 | 858 |
| malformed | 4,341 | 4,653 | 4,879 | 18,973 | 4,645 | 4,781 | 5,055 | 14,712 |

### Decoded

| Input | Proverb | Rust | C | C + ASM | Proverb 8 | Rust 8 | C 8 | C 8 + ASM |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| twitter.json | 476 | 481 | 544 | 648 | 489 | 513 | 553 | 622 |
| citm_catalog.json | 757 | 734 | 826 | 895 | 793 | 704 | 817 | 875 |
| numbers | 371 | 379 | 402 | 386 | 388 | 370 | 392 | 410 |
| strings | 731 | 754 | 1,072 | 1,211 | 1,910 | 2,145 | 2,173 | 3,397 |
| escaped | 353 | 389 | 390 | 393 | 334 | 362 | 414 | 373 |
| telemetry | 336 | 317 | 329 | 374 | 289 | 317 | 323 | 453 |
| unicode | 332 | 292 | 367 | 451 | 325 | 379 | 432 | 401 |
| malformed | 731 | 719 | 1,077 | 1,153 | 1,982 | 2,081 | 2,327 | 3,207 |

### How repeatable were the differences?

The comparison is the median of paired peer time divided by Proverb
time per file, then the median across seven valid inputs. Above one
favors Proverb. The second run reverses file order. These ratios can
differ from dividing two independent medians. The rejected file checks
failure at the end of a large input and is excluded from the aggregates.

| Comparison | 21 rounds | 31 rounds |
|---|---:|---:|
| Structural, Rust / Proverb | 0.958 | 0.977 |
| Structural, C / Proverb | 0.944 | 0.962 |
| Structural, C + ASM / Proverb | 0.791 | 0.777 |
| Decoded, Rust / Proverb | 1.040 | 0.982 |
| Decoded, C / Proverb | 0.919 | 0.912 |
| Decoded, C + ASM / Proverb | 0.770 | 0.753 |
| Decoded, Rust 8 / Proverb 8 | 0.945 | 0.891 |
| Decoded, C 8 / Proverb 8 | 0.884 | 0.934 |
| Decoded, C 8 + ASM / Proverb 8 | 0.802 | 0.800 |

The decoded Rust comparison changed sides. The C lead and the gap to the
assembly scanner persisted. In particular the assembly scanner compares
32 bytes per load, flags a signed byte below 32, quote or backslash, and
uses a mask to locate the first exception. The ordinary scanner examines
eight bytes and falls back to one byte on a hit. A useful future target is
a checked remaining-length condition and a first-match operation with an
exact scalar tail. Any wider load must stay within the logical input.

[First raw run](../records/json-match.csv) · [Repeat](../records/json-match-repeat.csv) · [Compile samples](../records/json-match-compile.csv)

## Which part needed a proof?

1. **Direct token indexing.** A decoder receives a nonempty token with
   `start < end <= 2097152` and a bounded output limit. The caller checks
   these relations once. For instance, inside `p < end - 1`, reading both
   `x[p]` and the escape at `x[p+1]` is safe. Core checks the contracts,
   the decrement and increment, and each array access. The per-byte
   version uses a helper with a sentinel for invalid reads. The
   `guarded` version also has the outer check, retaining the helper.
   LLVM removed many capacity comparisons with that guard alone. On
   native x86-64 the record function was 2,291 bytes with per-byte checks,
   1,934 with the extra guard and 1,857 with direct proved indexing.
   Median decoded speedups over per-byte checks were 1.065× and 1.043×.
   Against the guarded control they were 1.075× and 1.016×. Removing
   the contracts alone makes the source invalid, so the executable
   controls necessarily change the access code. This comparison cannot
   isolate a benefit unique to proof export or unavailable to safe Rust.
2. **Eight-byte decoding.** Both spans must have eight remaining bytes
   and the classifier must find plain ASCII. The [snapshot version](json_copy.prvb)
   reads all eight before writing any. LLVM reused the existing i64
   classifier load and emitted one i64 store. An interleaved read/write
   loop retained byte stores and reloads. The temporary makes the read
   order explicit. A compiler applying that change generally would
   need evidence excluding harmful overlap. No global alias promises
   were introduced. The snapshot was 1.23× and 1.44× faster than the
   interleaved copy on long strings. Against scalar decoding the same
   case gained 2.52× and 2.56×. Across valid files the latter ratio was
   0.990× and 1.006×. Keep this variant experimental.

The second comparison is an algorithm and source-shape experiment.
Short and escape-heavy strings can pay for an unsuccessful attempt to
copy a block. No parser-specific rule is justified by these results.

### Compile cost

Medians of seven fresh processes for each JSON source. All times are ms.
Elaboration includes checking and Core serialization. Erasure includes
JSON transfer through the Python harness. Backend includes lowering,
verification, LLVM optimization and object emission. Packing is a worker
counter inside lowering. Timings on the shared host are noisy and are
not a measurement of incremental editor latency.

| Source | Elaboration | Erase + JSON | Lowering | Packing | Backend total | Object bytes |
|---|---:|---:|---:|---:|---:|---:|
| Per byte | 524 | 367 | 1.95 | 0.17 | 196 | 9,736 |
| Guarded | 527 | 333 | 2.07 | 0.19 | 199 | 9,368 |
| Proved scalar | 530 | 354 | 1.94 | 0.21 | 185 | 9,304 |
| Interleaved copy | 837 | 434 | 2.58 | 0.25 | 216 | 9,480 |
| Snapshot copy | 542 | 392 | 2.15 | 0.22 | 201 | 9,416 |

## Do checked bounds help outside JSON?

The [second harness](bounds.py) tests a similar idea on three loops.
Each comparison uses the same compiler for both sources. Speedup is
the median across rounds of total baseline time divided by total
candidate time, summing one call per file or map distribution. The
repeat reverses task and corpus order. The map repeat also excludes
the Rust and C controls.

| Change | 21 rounds | 31 rounds | Decision |
|---|---:|---:|---|
| DEFLATE match extension | 1.047× | 1.133× | Adopt in benchmark |
| DEFLATE back-reference copy | 0.983× | 1.022× | Experiment only |
| Resizing map insertion | 1.023× | 1.005× | Experiment only |

* In the [encoder](deflate.prvb), a successful lookup gives
  `j = slot - 1 < i < 1048576`. While `len < 258`, both
  `i + len` and `j + len` fit the 2 MiB array. Index from those fixed
  bases using one checked length. The logical end test is still needed.
  This replaces two wrapping cursors and the physical capacity tests.
  Native `bench` code shrank from 5,950 to 5,822 bytes. The same source
  change is possible in C and Rust. Proverb checks the reasoning that
  licenses removing the guards. The previous wrapping cursors made
  their relation to the fixed bases harder for LLVM to recover.
* The [decoder experiment](bounds.patch) maintains `src <= i`. Together
  with `i < end <= 2097152`, this removes a source check on every byte.
  The forward copy order is essential because matches can overlap.
  The small difference changed sign.
* The [map experiment](bounds.patch) checks capacity when growing and
  carries `size <= 131072` to insertion. With `index < size`, the slot
  at `size + index` fits in the 262,144-slot arena. The small gain across
  three distributions almost disappeared in the repeat.

For all eleven Canterbury files and generated inputs of 0, 1, 257,
65,535, 65,536, 900,001 and 1,048,576 bytes, the two encoders produced
identical bytes in raw DEFLATE and zlib modes. System zlib checked the
results. The test also ran 250 generated stream trials with four bit
mutations per trial for the decoder.

Five compile trials per source gave these medians in ms, with object
sizes in bytes. The encoder saved backend work only marginally and
median elaboration increased by 153 ms. More paired runs would be
needed to establish a stable compile-time difference.

| Source | Elaboration | Lowering | Backend total | Object bytes |
|---|---:|---:|---:|---:|
| Encoder | 2,448 → 2,601 | 2.75 → 2.30 | 150.78 → 150.05 | 11,056 → 10,928 |
| Decoder | 2,682 → 2,912 | 3.74 → 2.98 | 248.21 → 243.10 | 11,296 → 10,760 |
| Map | 611 → 591 | 1.63 → 1.95 | 47.78 → 32.58 | 1,448 → 1,432 |

[Runtime](../records/bounds-runtime.csv) · [Repeat](../records/bounds-repeat.csv) · [Compile samples](../records/bounds-compile.csv)

## Compiler issue found during development

On compiler 60832a6a9, saving the following as `small00.prvb` and running
`proverb elab small00.prvb --core` aborts with a stack overflow here.
Changing `wrapping_sub` to `wrapping_add` passes. The JSON programs use
separate helpers. The compiler issue remains open.

```rust
fn read(x: &[u8; 16], p: usize, w: u64) -> u8 {
    if p > 8 { return 0; }
    if w.wrapping_sub(1) != 0 { return 0; }
    x[p]
}
```

## Reproduce

Measured on Linux x86-64, AMD EPYC 9V74, Rust 1.100.1, LLVM 23.1.5,
GCC 14.2 and Python 3.12, targeting the native CPU. Stream trials use
thread CPU time, pinned to CPU 2 with shuffled peer order per round.
JSON batches target about 4 ms. The external array suite uses its own
wall clock harness. The pinned Twitter and CITM inputs and generated
number, string, escape and malformed inputs come from [bench.py](bench.py).
Mixed telemetry and Unicode fixtures were added after choosing the
candidate changes.

Use the [stream setup](README.md#reproduce) with a working Proverb sysroot,
`PROVERB_LLVM_LIBRARY` pointing to LLVM 23, libdeflate and the Rust
dependencies. The bounds comparison needs `patch` and commit 60832a6a9
in the checkout. The JSON assembly peer requires AVX2. The external
array controls require AVX-512F and BW. Run from the repository root
with fresh output directories and an available CPU number.

```sh
(cd compiler && cargo build --release --locked -p proverb-driver)
driver=compiler/target/release/proverb
python3 perf/runtime/external/pipeline.py "$driver" --only energy correlation contrast \
  --single-pass --languages --cpu 2 --rounds 31 > /tmp/single-pass.csv
python3 perf/runtime/streams/json_match.py --driver "$driver" --cache /tmp/corpora \
  --cpu 2 --out /tmp/json-match --compile-rounds 7
python3 perf/runtime/streams/bounds.py --driver "$driver" --cache /tmp/corpora \
  --cpu 2 --out /tmp/transfer
```
