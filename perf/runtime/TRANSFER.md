# Which proof facts survive lowering?

Compared with [the previous classifier implementation](https://github.com/nikhilgarg28/proverb/commit/1f85a0bae6b1478ad1b433aa2e579ba777f61d90)
on Linux x86-64, native AVX-512BW/VBMI, LLVM 23.1.5. All six experiments
use consequences of the existing checker or an explicit runtime test.
There is no second proof search, theorem application or rewriting of proof
terms during optimization.

## What changed

| Opportunity | Information available to Proverb | What reaches LLVM |
|---|---|---|
| Relational bounds | Core checks both endpoints together. The previous lowering conveyed independent array bounds and omitted slice endpoint relations. | A nonzero-stride subslice uses the length from the same descriptor, with `assume(hi <= len)`. For dynamic endpoints with represented bounds, express `lo <= hi` as `lo < hi + 1` in i64. Both endpoints fit u32. Empty tails remain legal. |
| Loop invariants | The checked update maintains `lo <= i` across a data-dependent increment. LLVM sees two loop variables with different recurrences. | Reuse the **specific checked slice or subtraction** in the iteration. Never assume that an invariant holds at arbitrary points in the body or after another load. |
| Disjointness | Read and write permissions do not by themselves establish LLVM's full parameter aliasing contract, particularly across foreign calls. The map analysis does establish an independent total byte function. | Keep the runtime distance guard. On a possible forward dependence evaluate one byte at a time through lane zero of the verified map. The weighted branch only guides code layout. A disjoint-only test with LLVM `noalias` still contained the address comparison. |
| Functional postconditions | Core substitutes the actual snapshot for the result binder in the checked `gives` on every return. The old erasure dropped that information. | [Exact projection](../../compiler/crates/erase/src/chapter13/body/postcondition.rs) to a shared `ReturnBelow` annotation. Internal monomorphic u32 results with a single literal strict upper bound, no logical results or preconditions. Emit `range(i32 0, limit)` if all exits returning a value have evidence. Other backends retain ordinary returns. |
| Validated transitions | The conditional guarantee on `encode` plus the progress proof establishes `Some` at the checked unwrap. | The existing impossible arm already becomes `unreachable`. LLVM derives a tag assumption after inlining. An explicit assume after valid-tag dispatch produced the same object. No extra hint shipped. Invalid tags and explicit aborts still trap. |
| Arithmetic relationships | The proof of an unsigned subtraction establishes the operand order even when the subtraction result is discarded. | Keep `sub nuw` and supply the order via `llvm.assume` on the two loaded operands. No such hint for signed, wrapping, runtime-checked, flag-producing or literal operations. Slice length subtraction gets both no-wrap flags, narrowing gets only `nuw` because a slice length may exceed INT32_MAX. |

LLVM can often rediscover simple bounds. The experiments below isolate
facts it missed. The compiler still uses [native no-wrap flags, conversions,
division checks, and memory contracts](../../compiler/crates/backend_llvm/README.md#proofs-and-integer-lowering).
A violated LLVM assumption can invalidate the entire execution. Do not
translate arbitrary proofs, mutable place names, partial matches or raw
pointer permissions into assumptions. For example, a checked divisor need
not divide evenly. CopyBytes has a non-overlap contract, MoveBytes allows
overlap. Any direct runtime IR producer must justify proof annotations.
The structural verifier checks representation and rejects inconsistent
literal returns, but it does not prove the contract.

## Runtime and compile cost

Each runtime column is the median paired change in elapsed time per call
over 31 randomized pairs. Negative numbers are faster. The compile columns
are paired median differences in milliseconds from prepared runtime IR to
a native LLVM object, across two runs of 21 pairs each. Reuse starts with
the verified program's analysis cache populated. It still emits an object.
Dev here means LLVM O0, not the default Cranelift development profile.
Shared planning changed by less than 2 microseconds per case. Full driver
measurements including erasure are separate below.

| Checked case | Time, run 1 | Time, run 2 | Release ms | Reuse ms | Dev ms |
|---|---:|---:|---:|---:|---:|
| Slice length and circular endpoint, span | −47.4% | −52.7% | −2.87 | −2.70 | +0.06 |
| Slice length and clamped cursor | −25.2% | −23.8% | −1.20 | −0.80 | −0.03 |
| Proved distance and clamped cursor | −21.6% | −13.4% | −0.61 | −0.69 | −0.02 |
| Early exit, fixed divisor | −9.0% | −6.0% | −0.38 | −1.07 | +0.11 |
| Early exit, variable divisor | identical object | identical object | +0.41 | −0.12 | −0.01 |
| Fixed batch length, fixed divisor | +1.7% | +1.7% | +1.12 | +1.08 | 0.00 |
| Checked Option unwrap | identical object | identical object | +0.05 | +0.02 | −0.03 |

The three cursor probes are **related** controls. Counting them as three
independent applications would exaggerate the evidence. For span, a direct
`lo <= hi` assumption left 16 division instructions after unrolling. The
strict successor spelling removed them all. Both clamp probes lost eight
conditional moves. The static postcondition removed four remainders in the
early-exit fixed case. The effect is smaller and noisier than for span.
With a variable divisor it removed none. Also trying a duplicate result
assume gave identical objects. For the fixed batch the remainder disappeared,
but extra unrolling grew text from 296 to 516 bytes. This is a compile-cost
regression, with no measured speed benefit. It is worth addressing in
future unrolling decisions. Variance on unchanged controls is a reminder
to check the generated instructions.

## Vectorized maps

The old overlap case sent a second copy of an entire classifier loop
through LLVM. The [shared check](../../compiler/crates/codegen/src/optimize/byte_map.rs)
already verifies the calls, the complete byte image, the unit step, the
accesses and the live result. Only the count is live after the loop.
Reusing the mapping for one forward byte at a time preserves observations
of earlier stores. An alternative giant constant vector with dynamic
extraction spilled to a 320-byte frame. Using a single register lane
avoided that spill. Favoring the independent path in block layout helped
short inputs. The four-way vector loop and masked tail are unchanged.

Across the three maps, the median paired release compile time fell **44.8%**
(44.8% on each run). Pooled medians were 28.52 and 14.67 ms. The median
paired difference was −13.18 ms, including −6.55 ms in LLVM optimization
and −5.51 ms in object generation. Reuse fell 45.0%. Dev was essentially
flat and its three objects were identical. The maps remain gated on native
VBMI support.

| Map | Release ms | Reuse ms | Dev ms |
|---|---:|---:|---:|
| Base64 digit | −11.19 | −11.17 | −0.10 |
| Hex digit | −11.02 | −10.78 | +0.04 |
| MessagePack width | −15.06 | −15.34 | −0.06 |

Across 12 map/input pairs, the geometric mean of per-case median paired
speedups was **1.039× / 1.036×** against the previous PR, **3.91× / 3.90×**
against the non-vector-map control, and **1.16× / 1.02×** against the
handwritten assembly. These are 41 randomized rounds on each of two CPUs
with calibrated native calls and thread CPU time. The 63- and 89-byte
cases improved as a group. Large buffers were 0.997× / 0.977× versus
the previous PR, so allow for a small regression there. The dense Twitter
case fell to 0.904× on the second run. There is no claim of winning every
input. The tests also compare 109 overlap/length pairs per map against a
sequential oracle, including guard bytes, on both LLVM 19 and 23.

## Source edits

**No end-to-end speedup established.** For 87 paired one-thread release
builds of the three maps with edited classifier constants, the full
driver's median paired change was +7.23 ms (+2.6%). Per-run changes were
+0.6%, +6.2% and −0.9%. On the final repeat, process CPU time rose 1.5%.
In the same runs the LLVM stages together fell by 8.55, 10.49 and 7.51 ms
respectively. The absolute change in erasure was +0.86 ms across map pairs.
The first run overlapped other build and verification work. The second
ran after it finished. The third moved to another core. Driver totals
include startup, loading and checking, and varied even on unchanged
code paths. The next compile experiment should isolate a long-lived
driver's edit path before attributing the remaining cost to any rewrite.

## Reproduction

* [Proof runtime](records/proof-transfer.csv), [map runtime](records/map-overlap.csv),
  [prepared IR through object](records/proof-lowering.csv) and
  [edited source through object](records/proof-edits.csv).
* Use separate release drivers from the two revisions, with the same sysroot,
  target and LLVM shared library. In `perf/runtime/proofs`, run
  `python3 transfer.py BEFORE AFTER --cpu 3 --rounds 31` twice.
  The harness checks six other seeds, then checksums four inputs per
  timing batch against Python. The recorded runs reused the built
  executables. Negative controls include an inclusive instead of strict
  bound, an absent guarantee and wrapping subtraction. A mutation allowing
  a different result binder failed the Rust unit test.
* Run `taskset -c 2 python3 transfer_cost.py BEFORE AFTER --rounds 7`.
  This edits one literal in each classifier or loop on every pair,
  keeps separate warmed caches and reads driver stage timings. The map
  wrapper exports a checksum over a dynamically sized prefix so an
  internal uncalled function cannot disappear. The two additional
  map-only repetitions used 11 pairs on CPUs 2 and 3. Child CPU time
  was collected only for the last one.
* For maps use the [stream harness](streams/classify.py) and the
  [classifier protocol](streams/CLASSIFY.md). Compare the native
  `process` object from each revision with the same control and assembly.
  Pass identical inputs, randomize the four implementations and compare
  thread ns per byte within each round. Use seeds 118 and 177.
* For stage attribution, build a probe against each revision's own
  erasure, codegen and backend. The new IR adds a statement variant.
  Use `elab --core` then `erase`, verify before timing and prepare only
  the benchmark root. Use one thread, native CPU, scalar fusion enabled,
  and the private stream adapter only for `process`. Alternate the two
  long-lived probes in randomized order after two warmups. Time
  `emit_for_cpu` without retaining IR. `analysis` is included in `lower`.
  Reuse uses the same verified interface and must emit identical bytes
  to release. Inspect the raw CSV for the stage timings in milliseconds.
  Wall timings on this shared host vary considerably. Prefer within-pair
  differences to subtracting two independent medians.
