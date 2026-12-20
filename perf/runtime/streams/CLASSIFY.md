# Verified byte classifiers

[Paired trials](../records/byte-maps.csv) · [Repeat](../records/byte-maps-repeat.csv) · [Planning time](../records/byte-map-work.csv)

## Results

Across 12 whole-program cases, including the unchanged UTF-8 control,
Proverb ran **1.60×** faster than before and **1.62×** on the repeat.
Against the direct Rust and C references the corresponding results were
1.23× / 1.18× and 1.98× / 2.02×. These are geometric means of paired
median speedups with each row weighted equally. They describe this set
of programs and data, not languages in general.

* **Base64** improved 3.55× / 3.53×. Random data benefits the most.
  The explicit Rust table closes most of the gap. Hand assembly remains
  about 20× faster than the Proverb decoder.
* **Form decoding** improved 1.69× / 1.77×. GCC still wins on plain
  text and the Twitter document in the first run.
* **MessagePack** improved 1.11× / 1.17×. Small positive integers were
  2–3% slower by paired medians. Mixed tags still favor the Rust table.
* **UTF-8** has no compiler change. Rust's standard library is about
  3× faster overall. Identical objects here illustrate the timing noise.
* **Isolated byte maps** improved 3.76× / 3.79× across 12 further cases.
  Assembly time divided by Proverb time was 1.03× / 0.99× overall.
  Small buffers weigh as much as large ones in these numbers.

Median thread ns per input byte, lower is better. The last two columns
are median paired control time / Proverb time on two cores. Each line
measures the whole operation, including the error checks and any stores.
The last three groups isolate classification and byte output. The large
speedups on those components do **not** carry over automatically to an
entire decoder.

| Program / input | Proverb | Control | GCC | Rust | Rust table | Assembly | Speedup | Repeat |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| base64 / twitter | 0.592 | 1.794 | 2.352 | 1.873 | 0.833 | 0.035 | 2.83× | 2.96× |
| base64 / binary | 0.631 | 6.899 | 7.270 | 7.215 | 0.656 | 0.033 | 10.34× | 12.42× |
| base64 / zeros | 0.551 | 0.847 | 1.032 | 0.938 | 0.635 | 0.026 | 1.53× | 1.20× |
| form / twitter | 0.896 | 1.262 | 0.811 | 1.396 | 0.886 | — | 1.38× | 1.43× |
| form / binary | 1.290 | 3.698 | 3.235 | 3.392 | 1.334 | — | 2.81× | 2.84× |
| form / plain | 1.140 | 1.688 | 0.726 | 1.235 | 1.523 | — | 1.25× | 1.36× |
| packet / mixed | 1.334 | 1.512 | 2.638 | 1.733 | 0.869 | 1.186 | 1.11× | 1.42× |
| packet / small | 0.824 | 0.892 | 1.740 | 0.954 | 3.177 | 0.464 | 0.98× | 0.97× |
| packet / wide | 0.579 | 0.745 | 1.376 | 0.727 | 0.537 | 0.571 | 1.25× | 1.17× |
| utf8 / twitter | 0.778 | 0.772 | 1.039 | 0.228 | — | — | 0.95× | 1.06× |
| utf8 / ascii | 0.498 | 0.622 | 1.276 | 0.093 | — | — | 1.03× | 0.86× |
| utf8 / unicode | 1.128 | 1.136 | 0.920 | 0.656 | — | — | 1.00× | 0.89× |
| dense / binary | 0.030 | 0.063 | 4.604 | 0.064 | 0.436 | 0.035 | 1.86× | 1.97× |
| dense / twitter | 0.028 | 0.059 | 1.426 | 0.055 | 0.420 | 0.037 | 2.10× | 1.88× |
| dense / short | 0.049 | 0.407 | 1.264 | 0.591 | 0.443 | 0.057 | 7.99× | 8.97× |
| dense / tail | 0.049 | 0.199 | 1.321 | 0.214 | 0.459 | 0.045 | 4.47× | 4.78× |
| hexmap / binary | 0.031 | 0.036 | 0.048 | 0.038 | 0.469 | 0.034 | 1.15× | 1.28× |
| hexmap / twitter | 0.030 | 0.041 | 0.043 | 0.040 | 0.434 | 0.036 | 1.34× | 1.16× |
| hexmap / short | 0.055 | 0.383 | 0.806 | 0.476 | 0.578 | 0.058 | 6.93× | 5.47× |
| hexmap / tail | 0.042 | 0.194 | 0.361 | 0.197 | 0.487 | 0.039 | 4.36× | 4.66× |
| tagmap / binary | 0.028 | 0.139 | 6.594 | 0.136 | 0.387 | 0.027 | 4.79× | 7.18× |
| tagmap / twitter | 0.030 | 0.143 | 2.630 | 0.155 | 0.399 | 0.034 | 4.81× | 4.27× |
| tagmap / short | 0.057 | 0.476 | 2.245 | 0.484 | 0.430 | 0.062 | 7.61× | 8.65× |
| tagmap / tail | 0.043 | 0.285 | 2.266 | 0.307 | 0.393 | 0.043 | 6.95× | 5.60× |

## What was actually compared

* [Base64](base64.prvb) accepts complete unpadded quartets, checks the
  alphabet and emits the decoded bytes. The inputs encode the first
  600,000 bytes of the Twitter document, seeded random bytes or zeros.
* [URL form](form.prvb) decodes one component, including plus for space
  and strict percent escapes. The inputs are encoded Twitter JSON,
  encoded random bytes and plain text with plus signs.
* [MessagePack](packet.prvb) indexes an external stream of scalars.
  It emits the tag of each value and rejects truncated or unsupported
  records. It accepts fixints, fixstr, floats, signed and unsigned integers,
  nil and booleans. It skips string payloads without validating them.
  The distributions mix tags, use only small positive integers, or
  alternate randomly between uint8 and float64 records.
* [UTF-8](utf8.prvb) rejects malformed sequences and counts Unicode
  scalars. Rust uses its standard library validator and character count.
  This is a deliberate negative control for predictable partitions.
* [Dense maps](dense.prvb) apply the same three classifiers to **every**
  byte. They produce sextets, hex digits or MessagePack record widths,
  including a value for invalid input. Each sees a random 524,311-byte
  buffer, the Twitter file, 63 random bytes and 89 random bytes.

The [C](classify.c) and [Rust](classify.rs) sources implement the same
contracts. The second Rust version explicitly builds a table at compile
time. The [handwritten SysV assembly](classify.S) covers full Base64,
MessagePack and all three component maps. These are local reference
implementations, with no claim of a library record. An error returns
u32::MAX and leaves the output prefix unspecified. The oracle compares
the complete successful output, error status and a poisoned suffix. The
small probes include every byte value, invalid leading and continuation
bytes, all four sextet positions, truncations, random buffers, zero length,
capacity and capacity + 1. The timed buffers are also checked.

## How assembly changed the design

1. **Specialize individual calls.** Whole-function tabulation sped
   up a branchy decoder but destroyed LLVM's existing vectorization of a
   plain byte map. It also slowed a predictable UTF-8 ASCII path. The
   shared evaluator now offers scalar lookups inside early-return loops
   with sufficiently complex arithmetic helpers. The UTF-8 object remains
   byte-identical. Outside selected sites the same helper is unchanged.
2. **Keep a cheap half when possible.** In the scalar MessagePack loop
   the next address depends on the previous width. A naive table added
   a second dependent byte load on every small positive integer. The
   assembly checks the sign bit first. When entries 0 through 127 are all
   identical the generated lookup can also return immediately. This costs
   a branch on mixed tags. The Rust table column makes that tradeoff visible.
3. **Use the whole byte domain for independent maps.** GCC and LLVM
   can vectorize comparisons. A naive scalar table makes the compiler
   gather bytes instead. A VBMI permute chooses from two 64-byte registers
   using seven bits. Select by the original high bit, replacing a uniform
   half with a constant. No input is assumed ASCII. The shared recognizer
   checks the actual read, write, bounds, narrowing wrapper, proven
   increment and exits. LLVM checks the addresses at runtime. The original
   loop is still available when a write may affect a later read.
4. **Check tails and unrolling.** An initial full-block prefix handed
   1–63 bytes to the old scalar loop. The 63-byte hex case suffered.
   Masked loads and stores now cover only the remaining bytes. Trials with
   unrolling disabled, four-way and LLVM's default showed no consistent
   advantage for the larger default body. Four-way kept part of the code
   size savings without serializing the main loop. The fixed x86-64-v4
   target cannot assume VBMI and keeps its existing loop.

The [shared planner](../../../compiler/crates/codegen/src/optimize/bounded.rs)
uses the verified u8 input domain and executes the actual erased operations
on each value. The evaluator checks for overflow even for proved arithmetic.
This is bounded constant evaluation. There is no new proof search, assumed
range, inferred pointer validity or source-name recognition. A wide sentinel,
an effect, an unsupported path, or a budget miss keeps the original. The
[complete map](../../../compiler/crates/codegen/src/optimize/byte_map.rs)
uses a specific checked loop form. Equivalent spellings can miss it.

## Remaining limits

The Base64 assembly checks a block with a high-bit mask, then packs four
six-bit digits into three bytes with two multiply-adds and a byte permutation.
Mapping alone cannot do this. A general block rewrite would need to identify
a checked packing operation, preserve the first failing group and all earlier
writes, and avoid speculatively reading an invalid suffix. The benchmark
allows an unspecified prefix on failure. That weaker contract cannot be
assumed by the compiler. UTF-8 likewise needs a way to skip independent
ASCII runs while preserving the continuation state and precise failures.
Neither transformation is enabled here.

## Costs and validation

Across 21 cold planning calls for each build, the six selected kernels
had 63–74 µs median total reported analysis work each. UTF-8 took 13 µs.
These totals cover planning and strategy selection. Both arms can analyze
the function on this native target. Their difference does **not** measure
the incremental cost. The separate small compiler benchmark recorded
245 / 209 ms before and 230 / 138 ms after for single / automatic thread
Chapter 13 checking. That stage precedes this change. Those timings
provide no evidence of a compiler speedup.

GNU size reported 143, 247 and 249 additional read-only bytes respectively
for the three scalar programs, including code and lookup data. The three
vector maps grew by 624, 640 and 592 bytes. The fallback remains available
for possible address overlap.

The reference run used an AMD EPYC 9V74, LLVM 23.1.5, rustc 1.100.1
and GCC 14.2. Each measurement run included 39,261 kernel comparisons.
All seven control objects matched pre-change release objects on the same
IR. Separate checks covered LLVM 19, fixed v4 execution, all possible
tail lengths with both halves varying, and source variants with a shorter
limit, wrapping step, different index, extra store and wide sentinel.
Replacing the evaluator's checked result conversion with truncation made
the unit test fail. The production check is restored.

## Reproduce

Use the [stream harness setup](README.md#reproduce) with the release
driver, Linux x86-64, GCC, Rust, Python and LLVM 23. Run from this directory
with an unused build directory. The data cache can be shared with the
other stream studies. The existing harness checks corpus hashes. The first
run retains the original IR, optimized IR, objects and peers in the build
directory. Choose available CPU numbers for the two timed runs.

```sh
python3 classify.py /tmp/byte-study --cache /tmp/stream-data --driver "$PB" --rounds 3 --out /tmp/check.csv
taskset -c 2 python3 classify.py /tmp/byte-study --reuse --cache /tmp/stream-data --rounds 21 --seed 12 --out /tmp/maps.csv --costs /tmp/work.csv
taskset -c 3 python3 classify.py /tmp/byte-study --reuse --cache /tmp/stream-data --rounds 21 --seed 59 --out /tmp/repeat.csv
objdump -d -Mintel /tmp/byte-study/{base64,packet,dense}.o
objdump -d -Mintel --disassemble=bench /tmp/byte-study/{rust,gcc}.so
```

[Harness](classify.py) details follow. Each process loads the same compiled
objects and supplies disjoint external buffers through the private test ABI.
The control disables shared scalar rewrites on the same verified IR. GCC
uses -O3 and Rust uses -O, both targeting native. Calibration chooses calls
per sample, then each round shuffles implementations. One C loop repeats
the opaque function pointer call so short trials avoid per-call Python
overhead. The timer includes that native call overhead. Divide thread_ns
by bytes × calls and pair within the same program, data and round. Timings
are warm-cache measurements on a shared VM. Small differences are noisy.
