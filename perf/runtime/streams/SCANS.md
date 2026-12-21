# Checked byte scans

Historical results at 896fed455. Use that revision for reproduction. The compiler no longer includes this whole-function specialization.

A shared plan describes a count or first match over a bounded byte prefix.
LLVM can lower that plan with a comparison mask and population count or
trailing-zero count. The implementation lives in the
[planner](https://github.com/nikhilgarg28/proverb/blob/896fed455/compiler/crates/codegen/src/optimize/scan.rs) and
[backend](https://github.com/nikhilgarg28/proverb/blob/896fed455/compiler/crates/backend_llvm/src/lower/scan.rs).
Both are compiled into Proverb. The benchmark adapter toggles selection
for measurement only.

The previous [handwritten comparisons](LANES.md) identified two gaps.
LLVM widened boolean results into integer lanes before summing. For an
early exit it searched a vector of byte positions after detecting a hit.
The compiler now tells LLVM directly which mask result is needed.

## Native results

Median nanoseconds per call on a shared AMD EPYC 9V74, LLVM 23, Rust
1.100.1 and GCC 14.2. The old control already includes readable extents
and exact unsigned conversions from 4629f87b8. All ten control objects
matched the earlier run byte for byte. Speedup is the median of old/new
ratios within shuffled rounds, which can differ from the ratio of medians.

| Kernel | Old | New | Rust | C | Handwritten | Speedup |
|---|---:|---:|---:|---:|---:|---:|
| JSON punctuation | 65022 | 24932 | 149589 | 3646145 | 31408 | 2.63× |
| CSV delimiters | 60151 | 18408 | 129071 | 1682068 | 21414 | 2.97× |
| Base64 alphabet | 58544 | 18658 | 299377 | 57469 | 29939 | 3.00× |
| Non-ASCII bytes | 18415 | 8895 | 40096 | 31850 | 10070 | 2.08× |
| Candidate match | 3.79 | 3.32 | 4.05 | 30.65 | 3.40 | 1.15× |
| Empty slot | 3.34 | 3.35 | 4.07 | 29.62 | 3.22 | 1.00× |
| Short candidate | 8.02 | 2.93 | 9.07 | 11.69 | 3.02 | 2.54× |
| Short empty slot | 9.05 | 3.16 | 9.76 | 8.98 | 3.13 | 2.82× |
| Decimal conversion | 48955 | 50628 | 46165 | 308098 | 13600 | same object |
| Byte dot product | 18820 | 20138 | 18614 | 23186 | 19683 | same object |
| Image row | 978 | 1133 | 1042 | 17581 | 556 | same object |
| Circular indexing | 18792 | 17457 | 1713427 | 1684810 | 14213 | same object |

[Raw trials](../records/scan-runtime.csv) use the same external inputs,
native batch harness, warmup, 21 rounds, independent Python oracle and
five implementations as [the prior study](LANES.md). Short means 1 to
63 bytes. The other searches vary the hit position within 256 or 258
bytes. Count workloads mix six lengths up to 2 MiB. Both Proverb and
assembly now use masks. LLVM also unrolls some loops, so the hand-written
reference is not a lower bound. Identical objects illustrate the noise
floor. Small gaps, particularly in nanosecond searches, are uncertain.

### Replay on real data

| Component | Old ns | New ns | Rust ns | C ns | Handwritten ns | Speedup |
|---|---:|---:|---:|---:|---:|---:|
| JSON punctuation | 74383 | 27451 | 187592 | 768570 | 28940 | 2.82× |
| Non-ASCII bytes | 26753 | 10351 | 54084 | 42837 | 13643 | 2.76× |
| DEFLATE candidate | 4.21 | 3.40 | 4.92 | 11.27 | 3.18 | 1.26× |

[Replay samples](../records/scan-replay.csv) cover six JSON fixtures
(two real documents, three generated and one truncated) and 462,705
candidate comparisons from eleven Canterbury files. Each round weights
the comparisons by candidate count and the documents equally. The JSON
kernel counts punctuation even inside strings. The match kernel uses
disjoint copies of candidate suffixes. These are component gains. They
do not measure a full parse, compression, UTF-8 validation or table resize.

## Why this is legal

The compiler consumes an existing checked order limiting the prefix
length to the borrowed storage. The index starts at zero and advances
by a proved unit step. Each iteration either increments an exact count
by at most one, or returns the first matching index. The count cannot
exceed the length. The analyzer follows short-circuit paths only on
intervals where the comparisons are constant. For two buffers it checks
both equality outcomes. Unrecognized effects, a different return, a
missing length bound or excessive work cancel the plan. A write test,
an invalid return and a weakened bound exercise these fallbacks.

The sealed executable supplies valid borrowed arrays. That matters for
reading ahead when an earlier match would have stopped the scalar loop.
No disjointness is needed between read-only inputs. The LLVM path uses
unaligned loads, masks inactive lanes on the last block and masks the
comparison result too, so zero padding cannot manufacture a hit. Setting
the bit after the final active byte makes a no-hit search return exactly
the length. The shift is always in 0..63. The full-block path counts
trailing zeroes only on a nonzero mask. The vector path requires native
AVX-512F/BW or x86-64-v4 and release optimization. The default baseline
and raw library ABI keep ordinary lowering. There is no proof search or
proof construction at optimization time. These rules have executable
tests but no new Lean model.

An additional [paired trial](../records/scan-pairs.csv) compares the
mask loop with and without combining intervals differing by one bit.
The condition on both endpoints ensures that setting the bit maps exactly
the two input intervals onto the upper one. JSON improved 1.58× from this
step alone. Base64 measured 0.95×, so the improvement in that workload
comes from the mask reduction. Tests exhaust all byte values for selected
paired and unpaired ranges.

### Digit validation and the remaining decimal gap

The [holdout](lanes_digits.prvb) returns the first byte outside 48..57.
Tests cover all 256 byte values at seven positions including vector
boundaries, all valid lengths through 129 and three larger endpoints.
The [validation timing](../records/scan-digits.csv) on 2 MiB of digits
was effectively unchanged at 30.3 versus 30.0 µs. Python call overhead
dominates the short validation timing. A separate ordinary driver build
with a 65,665-byte array and an invalid last byte returned status 128
on native and baseline x86-64. The native executable contained byte
comparisons and tzcnt without any adapter.

This validates bytes at runtime. It does not give the subsequent
eight-digit conversion a checked postcondition about an unchanged
region. The conversion still takes about 3.7× the assembly time.
Using saturating packed arithmetic on an arbitrary byte sequence could
change its result. No digit assumption has been added to the compiler.

## Compile cost

[Analysis](../records/scan-analysis.csv) in nine shuffled rounds compared
the earlier compiled adapter with this revision, checking emitted object
equality against the controls. The median total across ten kernels was
126.5 to 169.5 µs. JSON went from 15.9 to 29.7 µs, Base64 from 17.9
to 34.0 µs and candidate comparison from 8.7 to 11.8 µs.

[Backend time](../records/scan-cost.csv) in eleven rounds includes
lowering, verification, optimization and object emission. Packing is
already in lowering. Both policies compute the shared plan to isolate
selection. Median totals were 324.19 and 325.07 ms. Median paired
new/old was about 1.10×. Per-kernel variation was large even with
identical output. The measurements do not establish cost neutrality.
JSON objects grew from 1784 to 2760 bytes, Base64 from 1960 to 3008
and CSV from 1528 to 2080. Match and empty-slot objects shrank from
1024 to 664 and 960 to 656 bytes respectively.

The 52 earlier raw-entry controls (43 external kernels, four applications
and five planning probes) all retained byte-identical native objects.
The medium reference benchmark in perf/log.jsonl recorded one-thread
erasure of 64.27 and 76.46 ms, parallel erasure of 56.13 and 95.46 ms,
and single-thread backend preparation of 20.82 and 18.51 ms. These
single runs on a shared host include unrelated load. The new scan pass
runs after erasure, so those differences cannot isolate its cost.

## Reproduction

Use a fresh output directory, an allowed CPU, the dependencies listed
in [LANES.md](LANES.md) and an LLVM 23 installation. Adjust the target
directory for a nondefault Cargo configuration.

```sh
(cd compiler && cargo build --locked --release -p proverb-testkit --example planning)
python3 perf/runtime/streams/scan_study.py --cpu 2 --out /tmp/scans \
  --cache /tmp/corpora --measure compiler/target/release/examples/planning
python3 perf/runtime/streams/lanes_summary.py /tmp/scans
```

The [study](https://github.com/nikhilgarg28/proverb/blob/896fed455/perf/runtime/streams/scan_study.py) compiles a temporary copy of the actual
backend, exposes a typed entry for externally supplied inputs, and
switches just the scan selection for the control. Both sides use the
same release IR. The standalone earlier-binary analysis and interval
pairing trials are supplemental observations outside the main runner.
