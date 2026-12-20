# What the assembly can teach LLVM

The [full comparison](../COVERAGE.md) adds 25 generated-input programs.
[Recurrences](recurrence.S), [searches](search.S), [array algorithms](arrays.S)
and [serial loops](serial.S) share the suite ABI. Run them with
[remaining.py](../proofs/remaining.py). Some peers exploit different
algorithms. See the comparison before interpreting an instruction gap.

The [window study](../WINDOWS.md) adds four more assembly comparisons for
[peaks](peaks.S) and [three, five and seven taps](filter.inc).

Four hand-written x86-64 implementations of existing programs exposed two
opportunities. For three programs, advancing a wrapping recurrence in
parallel improved the **unchanged Proverb source by 3.9–4.3×**. For the
fourth, fusing loops in Proverb recovered much of the gain. An isolated
LLVM intrinsic experiment reached the speed of the hand-written code.

[21-round samples](../records/hand23.csv) · [Transfer checks](../records/hand-transfer.csv)
· [Build costs](../records/hand-costs.csv) · [Runner](../proofs/hand.py)

## Same inputs and answers

These are medians in ns per call including generation of the input arrays.
The previous compiler is [128a2bc33](https://github.com/nikhilgarg28/proverb/commit/128a2bc33aaf108db2a76fbd1c8c4609a39f7a17).
Speedup is median previous time divided by new time within each paired
round. A ratio of separate medians can differ. The hand implementations
provide attainable reference points. They do not establish optimality.

| Program | Previous | New | Rust | GCC | Hand | Same-source speedup |
|---|---:|---:|---:|---:|---:|---:|
| [Weighted buckets](buckets.S) | 10,237 | 2,665 | 9,556 | 16,831 | 682 | 3.90× |
| [Threshold crossings](crossings.S) | 3,539 | 826 | 3,348 | 5,637 | 251 | 4.29× |
| [Dot product](dot.S) | 1,462 | 384 | 1,472 | 2,919 | 114 | 3.98× |
| [Adjacent differences](edges.S) | 1,678 | 1,567 | 1,514 | 1,118 | 502 | 1.01×, identical code |

All three improved programs beat the prior compiler and GCC in 21/21
rounds. Buckets beat Rust in 20/21 and the other two in 21/21. Assembly
beat the new compiler in 21/21 rounds on all four. These are selected
programs on one shared AMD EPYC 9V74 VM. Many benchmarks generate input
with the same recurrence. Count this as one compiler optimization with
multiple applications. It does not make arbitrary dot products or
classifiers four times faster.

Each binary must match an independent scalar Python answer on 15
boundary seeds, 64 deterministic pseudorandom seeds and the four timed
inputs. The runner checks every seed before measuring. The common C
harness checks individual results and the timed checksum. The runner
calibrates each implementation separately, discards warmup, pins execution
to one CPU, shuffles order and normalizes by calls. Proverb and Rust
1.100.1 used LLVM 23.1.5, GCC was 14.2, all at native release settings.
The assembly uses the SysV ABI and requires AVX-512. It never enters a
Proverb executable. The initial [loaded run](../records/hand-loaded.csv)
overlapped compilation and had large swings even between identical
controls. The table uses a full repeat after those builds finished. Other
validation work ran on separate CPUs. Hardware counters were unavailable.

## Finding the dependency

The original dot product in both Rust and Proverb already has 64 static
vector multiplies in the reduction. Both have 16 scalar multiplies in the
generator. In crossings the generator has eight in Proverb, sixteen in
Rust and one in GCC. Merely unrolling still passes a scalar result from
one group to the next. A separate experiment compiled identical development
IR at O3 with and without `llvm.loop.unroll.count = 64` on the fill.
Paired time ratios were 0.907 for buckets, 0.945 for crossings, 1.000
for dot and 1.102 for edges. The dot entry grew from 2,150 to 4,614 bytes.

[The assembly macros](common.inc) compute coefficients at assembly time.
Let T(x) = a·x + b modulo 2³². If Tⁱ(x) = m·x + c, the next coefficients
are a·m and a·c + b modulo 2³². This follows by substitution and works
even for zero or even multipliers. With m outputs per iteration, stream j
and lane i begin at T^(m·i+j+1)(seed). Applying T^(64·m) independently
to each lane advances the entire block. Dot uses two streams so it
multiplies the high halves of successive pairs, in the original order.

The [shared matcher](../../../compiler/crates/codegen/src/optimize/affine.rs)
requires the complete loop, including its condition, backedge and exit.
It checks distinct private storage, wrapping multiply and add by constants,
one or two shifts below 32, matching array indices, sufficient static
length and a proved unit increment. The pure wrappers are identified
by their bodies. Additional operations or borrowed slots prevent the
rewrite. A nonzero starting index takes the original loop. For a zero
start, the vector prefix covers 64·floor((limit−1)/64) iterations,
so every store is in range. Its last raw lane restores the seed. At
least one original iteration remains to produce the exact final values
of all temporaries, including the old array elements.

[Lowering](../../../compiler/crates/backend_llvm/src/lower.rs) emits
ordinary vector integer operations for release x86-64-v4 and native
AVX-512F only, with a minimum of 1,024 iterations. There are no new
no-wrap flags, assumptions or proof axioms. LLVM legalizes the 64 lanes
into hardware vectors. Disabling additional unrolling on this vector
loop cut entry sizes from 2,056 to 1,210 bytes for buckets, 2,258 to
1,538 for crossings and 3,110 to 2,632 for dot, compared with the
[initial vector prototype](../records/hand-unrestricted.csv).

### How proofs reach LLVM

Proverb checks proofs before erasure. The backend translates specific
checked facts into textual LLVM IR, including `nuw`, `nsw` and calls to
`llvm.assume`. The [native C API bridge](../../../compiler/crates/backend_llvm/src/llvm.rs)
parses that IR with `LLVMParseIRInContext`, verifies the module, applies
target attributes, runs `LLVMRunPasses` with verification and emits the
object with `LLVMTargetMachineEmitToMemoryBuffer`. The compiler does not
use an LLVM instruction builder to construct these facts. LLVM checks
IR well-formedness. Proverb is responsible for the truth of its facts.
The recurrence rewrite uses modular algebra and the exact loop shape.
Iteration independence would be false for the original scalar sequence.

## What still separates the programs

* Buckets uses the two highest bits to index four weights via `vpermd`.
  Crossings packs signs and counts changed bits with XOR and `popcnt`,
  carrying the final sign across blocks. Dot consumes both streams in
  registers. All three avoid the intermediate arrays. The production
  compiler still stores and reloads arrays, including a scalar tail.
  Next test producer-consumer fusion with exact read sets, no escapes
  and preservation of observable array values. Try independent, externally
  supplied data as well as generated arrays.
* Edges computes the absolute differences of 8,192 neighboring samples.
  The top byte of x XOR (x >> 13) equals the top byte of x. Generate the
  inputs by adding a stride, shift adjacent vectors with `valignd` and
  use `vpsadbw` with three zero bytes per word. The extra initial
  comparison contributes zero because the first sample is zero.
  [Recomputing adjacent inputs](adjacent.prvb) took 880 ns,
  [carrying the previous sample](fused.prvb) 693 ns, and [using bytes](bytes.prvb)
  814 ns. LLVM emitted the alignment instruction for the carry version
  and a min/max/subtract sequence for absolute difference. The
  [standalone LLVM experiment](edges.ll) requests the byte reduction
  directly via `llvm.x86.avx512.psad.bw.512`. It took 504 ns against
  502 for hand assembly, a paired ratio of 1.003. Only the experiment
  assumes this exact layout. A general lowering would need a proven
  byte range, compatible accumulator and lane layout, and correct
  handling of the first sample and tail.

## Transfer and cost

The additional programs have no hand-written variants. Each improvement
below beat both peer compilers in every one of 17 paired rounds. The
[remaining three controls](../records/hand-transfer.csv) were unchanged
in disassembly, including a smaller generator inside quicksort and two
different ways to generate inputs for filters.

| Program | Previous / new | Rust / new | GCC / new |
|---|---:|---:|---:|
| Five-tap blur | 3.34× | 3.13× | 5.39× |
| Three-tap smooth | 3.98× | 3.79× | 6.49× |
| Peak detection | 4.26× | 3.73× | 6.66× |
| Absolute deviations, different multiplier and increment | 4.35× | 3.72× | 6.37× |

**Cost matters.** In seven alternating release builds with warm libraries,
the median sum of lowering, verification, LLVM optimization and object
emission increased by 0.7–9.1 ms on the affected programs. The two-stream
dot product is the most expensive. Its code and constants grew by about
1.5 KiB. Development builds skip the transform. These data do not justify
applying it to small loops or other CPUs without further measurement.

| Program | Backend ms before → after | Object text bytes | Constant bytes |
|---|---:|---:|---:|
| Buckets | 23.02 → 23.71 | 1,048 → 1,210 | 32 → 552 |
| Crossings | 22.63 → 27.24 | 1,298 → 1,538 | 4 → 524 |
| Dot | 27.16 → 36.30 | 2,150 → 2,632 | 0 → 1,032 |
| Deviations | 25.91 → 30.17 | 1,486 → 1,664 | 0 → 520 |
| Edges | 26.66 → 23.30 | 1,616 → 1,616 | 128 → 128 |

[Earlier timings under load](../records/hand-costs-loaded.csv) show why
small differences warrant caution. The small synthetic Core check in
the [compile log](../../log.jsonl) measured 132 → 375 ms on one worker
and 108 → 144 ms on the default count. Three further runs of the new
compiler were 157, 135 and 196 ms on one worker, and 139, 129 and 149 ms
on default workers. This control does not execute LLVM lowering.
Check the instruction-count gate separately.

## Reproduce

Use release drivers built from 128a2bc33 and this revision, the same
LLVM 23 shared library and a Linux x86-64 machine supporting AVX2,
AVX-512F/BW/DQ and POPCNT. Run from the repository root with
`PROVERB_LLVM_LIBRARY` set. The optional IR trials use Cargo and rustc
to link the existing LLVM bridge in a standalone adapter. Use
`--assemble-only` on machines lacking those CPU features.

```sh
P=perf/runtime/proofs
python3 "$P/hand.py" "$NEW" --before "$OLD" --experiments --rounds 21 \
    --assembly-dir asm > hand.csv
python3 "$P/score.py" hand.csv
python3 "$P/score.py" hand.csv --candidate hand
python3 "$P/broad.py" "$NEW" --before "$OLD" --target native --rounds 17 \
    --only smooth blur peaks deviations quicksort diffusion wide \
    --assembly-dir transfer > transfer.csv
taskset -c 4 python3 "$P/costs.py" "$OLD" "$NEW" --only buckets crossings \
    dot deviations edges --rounds 7 --cpu-time > costs.csv
```

The runner retains only the relevant disassembled symbols with
`--assembly-dir`. The CSV stores per-round seconds with calls and
checksums. Its ratio column uses Proverb as the denominator.
The scoring command normalizes each time by its call count before
comparing the selected candidate with peers.
