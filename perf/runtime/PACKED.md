# What transfers to a larger program?

The [AOT handoff](../../compiler/crates/codegen/README.md#packed-bodies-for-ahead-of-time-compilation)
moves statement lowering onto the PVIR instruction stream. It adds no
optimization rule. This makes object identity a useful regression test.

## Coverage and speed answer different questions

The eleven portable external cases use caller-supplied arrays. Their
contents are unknown at compile time. Their lengths, loop structure and
operations are known, and these kernels have been used during development.
They test a family of related loops. They are no longer a blind test of
transfer to new applications.

Here are the prior native measurements at `75be10701`. Each ratio divides
the comparison time by the full Proverb time. A value above one favors
Proverb. The facts-only build retains proof exports and disables shared
rewrites and target strategies. In this group the shared-only and full
builds produced identical objects.

| Program | Rust / Proverb | Facts only / Proverb | Scalar fusion |
|---|---:|---:|---|
| [energy](external/energy.prvb) | 0.999 | 6.361 | scalar selected |
| [lag](external/lag.prvb) | 1.013 | 2.881 | scalar selected |
| [feedback](external/feedback.prvb) | 1.005 | 1.121 | scalar selected |
| [contrast](external/contrast.prvb) | 0.569 | 1.000 | fusion declined |
| [correlation](external/correlation.prvb) | 0.991 | 3.372 | scalar selected |
| [gate](external/gate.prvb) | 0.996 | 2.069 | scalar selected |
| [scale](external/scale.prvb) | 1.292 | 2.116 | scalar selected |
| [slope](external/slope.prvb) | 0.966 | 0.980 | scalar selected |
| [delta](external/delta.prvb) | 1.362 | 2.789 | scalar selected |
| [echo](external/echo.prvb) | 1.046 | 1.002 | scalar selected |
| [calibration](external/calibration.prvb) | 0.997 | 2.521 | scalar selected |

Median Rust / Proverb was 0.9986. Eight were within 5% of parity, two
favored Proverb by more, and one favored Rust. Median facts only / Proverb
was 2.12. In energy, [Rust](external/pipeline.rs) already sums squares in
one pass. Proverb first fills a temporary array. Eliminating the temporary
closes a large gap. For the contrast kernel the cost model declines fusion and Rust
uses a direct window. Neither result establishes exclusive access to a
proof. The Rust source has different data flow.

Applying the same planner census to the [whole-buffer programs](streams/README.md)
gives a much less encouraging result. Starting from each private process
entry, enumerate the reachable functions and inspect every plan, including
negative results, using [the planning probe](proofs/plans.rs). Count
fills, reductions, scalar fusion, rank and table replacements, redundant
initialization removal, byte maps and dense maps. Run from the repo root
with a release driver and its matching sysroot.

```sh
python3 perf/runtime/proofs/plans.py /path/to/proverb --streams
```

| Entry | Reachable functions | Plans inspected | Matches across these families |
|---|---:|---:|---:|
| JSON tape | 19 | 11 | 0 |
| Inflate | 29 | 10 | 0 |
| Deflate | 24 | 6 | 0 |
| Resizing map | 10 | 3 | 0 |

This census excludes operation-level exports such as no-wrap arithmetic
and bounds on loads. It also excludes LLVM's own optimizations. For
example, a zero in the table says nothing about vectorization in LLVM.

## Checking the packed handoff

Compile the same verified input twice using the LLVM backend at
`75be10701` and with packed lowering. Use the same shared analysis,
the default worker count, LLVM 23 and release mode. As in the external harness, expose
the private entry under an identical ABI on both sides before invoking
LLVM. Compare the complete ELF objects byte for byte. The 34 generated
programs, 43 external arrays, seven proof cases, seven byte scans and
four whole-buffer entries matched on native, x86-64 and x86-64-v3
(285 of 285). The 91 native kernel objects also match the baseline
artifacts from the earlier comparison. This checks machine code on
these inputs. It provides no new application throughput measurements.

## Compilation cost

On the same AMD EPYC 9V74 runner, use one thread pinned to a CPU and 17
randomly ordered before/after pairs per input after a warmup. Each sample
starts a fresh process on the same erased program. Read the counters
from the native LLVM emitter. Lowering includes eligibility, planning,
packing, target selection and reading the bytecode. Compare *paired*
lowering times. The last column gives scale using the old median time
through LLVM object emission, excluding the frontend and linker.

| Program | Pack µs | Lowering change µs | Middle 50% of changes µs | Old backend ms |
|---|---:|---:|---:|---:|
| ext-energy | 10.1 | +21 | -191 to +105 | 20.89 |
| ext-contrast | 12.1 | +48 | -179 to +160 | 30.03 |
| gen-binarysearch | 15.7 | +1 | -155 to +68 | 19.31 |
| gen-fibonacci | 10.1 | +32 | -7 to +96 | 13.10 |
| scan-dense | 14.2 | +23 | -76 to +63 | 22.01 |
| proof-span | 13.6 | +16 | -199 to +63 | 27.23 |
| json | 97.5 | +89 | -553 to +228 | 124.24 |
| inflate | 150.0 | +326 | +51 to +586 | 256.16 |
| deflate | 102.3 | +393 | +216 to +626 | 159.01 |
| map | 32.4 | +105 | +54 to +460 | 37.98 |

The codec samples show a measurable cost. Several smaller deltas are
within the noise. Ratios of these lowering differences to the old
backend time are below 0.3% here. Build latency needs separate measurement. This runner has scheduling noise. Parallel
builds can also pay for a second dispatch of workers before LLVM lowering.

For a live-image check, repeat lowering without calling LLVM. Use one
CPU, six warmups and 31 samples per process, then the median across
seven processes per configuration. The same `VerifiedProgram` supplies
the cached case. A fresh interface has no index. On JSON, inflate, deflate
and map, median packing work fell from 87, 144, 101 and 26 µs to 3, 6,
4 and 1 µs. A hit still pays for instruction decoding. Lowering in the
live-image case cost about 0.04–0.37 ms more at the paired median on
these four. Under competing CPU load with automatic threading, measured
increases reached 3.7 ms for inflate. The dispersion and worker scheduling
make the single-worker estimates inappropriate for predicting parallel
edit latency.

The [backend log](../backends.jsonl) includes five runs per backend and
profile with 100 functions, one unit and one thread. The codegen column
alone has these medians in milliseconds, with substantial scheduling noise.

| Backend | Dev before | Dev packed | Release before | Release packed |
|---|---:|---:|---:|---:|
| C | 0.84 | 1.02 | 0.55 | 1.01 |
| Cranelift | 15.32 | 13.96 | 21.31 | 24.46 |
| LLVM | 1.79 | 2.14 | 0.09 | 0.11 |

The [small fixture](../log.jsonl) had 8,913 statements. One-thread
preparation went from 0.27 to 0.28 ms and C emission from 2.89 to
3.81 ms. With automatic parallelism, C emission went from 2.55 to 2.50 ms.
These are individual samples. The full compiler benchmark exceeded the
available resource budget during resolution, so only the small fixture
was recorded on both builds. The backend recorder previously labeled all
runs LLVM 19. These two entries use the major version reported by the
loaded library, LLVM 23.1.5.

## A better test for the next rewrite

Start with JSON. The current tape checks value kinds and nesting, while
the serde visitor also decodes strings and converts numbers. Separate
structural scanning from decoding. For the first comparison give all
implementations identical input bytes, token ranges, duplicate-key order,
UTF-8 and escape handling, depth bounds, and error offsets. For the second
compare decoded strings and a specified numeric representation. Validate
the complete output outside the timed section. Compare a matched safe
Rust port and C implementation alongside an idiomatic library. Use hand
assembly on the hot loops where it helps explain a gap.

For example, look for a checked contract that the cursor advances and
remains inside the logical input, even across helper calls. Measure
whether it permits removing a repeated end test or safely grouping loads.
An upper bound on the cursor alone cannot justify an eight-byte read.
Require eight remaining readable bytes and keep the tail path. Compare
ordinary lowering, proof export alone, and any proposed rewrite with the
same algorithm. Strip just the relevant fact in a controlled build. Check
for the predicted instruction difference, quantify compile cost, and
validate the effect on a second application and unseen data before
generalizing. Count each of those wins separately from constant evaluation
or replacing the algorithm with a table.
