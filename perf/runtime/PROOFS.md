# What integer proofs bought on LLVM 23

Two focused loops got faster. **All 24 previously measured Proverb release
kernels still have byte-identical `.text` sections on both native and portable targets** with LLVM 23
held fixed. Those kernels mostly use wrapping arithmetic or already expose
the relevant bounds to LLVM. The [earlier release comparison](TARGETS.md)
remains useful. The sieve improvement below comes from a separate source
variant. The Cranelift improvement is specific to development builds.

## Local facts

[Core](../../compiler/crates/core/src/chapter13/check.rs) checks the
obligations in `prim_bound`. [Erasure](../../compiler/crates/erase/src/chapter13/body.rs)
preserves the mode on the operation. The [LLVM policy](../../compiler/crates/backend_llvm/src/facts.rs)
consumes only that local evidence. It never extends a proof to later reads
or to a caller. The [backend guide](../../compiler/crates/backend_llvm/README.md)
lists each LLVM precondition. Checked, wrapping and overflow-flag operations
receive no new promises. Existing arithmetic flags use the same policy.

| Native release loop | LLVM | Before µs | After µs | Paired time change | Faster rounds of 15 |
|---|---:|---:|---:|---:|---:|
| [Bounded cursor](proofs/cursor.prvb) | 23 | 43.64 | 40.26 | −8.1% | 14 |
| [Signed quotient](proofs/div.prvb) | 23 | 87.93 | 70.55 | −17.8% | 13 |
| Bounded cursor | 19 | 40.79 | 41.28 | +1.8% | 7 |
| Signed quotient | 19 | 75.68 | 62.52 | −15.0% | 14 |

* The cursor advances at most once per iteration. Its invariant proves
  that converting to a 16-bit slot is lossless. LLVM 23 uses `trunc nuw`
  to cancel the zero extension when accumulating slot numbers. Twelve
  `movzwl` instructions disappear from the unrolled loop. Code size still
  grows from 313 to 392 bytes. LLVM 19 leaves the masks in place.
* The quotient loop divides signed samples by varying signed divisors.
  Proverb proves both that the divisor is nonzero and that MIN with −1
  is impossible. LLVM can execute `sdiv` directly. Eight conditional moves
  disappear and code size falls from 279 to 190 bytes on LLVM 23. The
  same exclusion lets us emit `srem` directly. Remainder has a correctness
  test but no separate timing. There is no divisibility proof for `exact`.

A unit test enumerates every 16-bit input under all four source and
destination signedness combinations, filters to values that fit, and
checks the emitted flags against zero and sign extension from eight bits.
The other widths use the same classification. The source test inspects
unoptimized IR, runs boundary cases at O3, and requires rejection of
unproved narrowing. Deliberately adding an invalid sign flag or admitting
wrapping division made the tests fail. These checks do not constitute a
formal proof of LLVM lowering.

## Direct wrapping arithmetic in Cranelift

| Optimized source, dev profile | Before µs | After µs | Paired time change |
|---|---:|---:|---:|
| Matrix multiplication | 494.72 | 373.58 | −23.8% |
| Dot product | 20.99 | 17.20 | −18.4% |
| FNV-1a | 535.07 | 330.34 | −44.6% |
| Histogram | 244.57 | 155.94 | −36.7% |

All four improved in every round. This adapts the wrapping forwarder from
[8d59ecbb4](https://github.com/nikhilgarg28/proverb/commit/8d59ecbb41b3006a88617382fecac962f0eb2f60)
to wrapping add, subtract and multiply. Matrix object call sites fell from
55 to 41. A test catches an extra statement even when the final arithmetic
and return still match. Imported definitions remain calls because their
bodies are absent from a cached caller's key. An edit test changes a helper
in a second module and checks the new result. These measurements use
single-object `--emit=obj`. A partitioned executable may keep more calls.

## Pointer-width sieve

The [usize variant](sieve/usize.prvb) retains the odd-only representation,
counts and stopping condition. It changes the length and index types in
all three languages. The original u32-index row stays in the suite.

| Upper bound | Proverb u32 µs | Proverb usize µs | Rust usize µs | C size_t µs | Paired Proverb change | Paired usize Proverb / Rust |
|---:|---:|---:|---:|---:|---:|---:|
| 8,192 | 2.68 | 2.04 | 2.06 | 2.04 | −25.5% | 1.007× |
| 16,384 | 6.13 | 4.36 | 4.19 | 4.41 | −27.2% | 1.010× |
| 32,768 | 12.55 | 9.34 | 10.08 | 10.21 | −30.0% | 0.954× |

The wider indices improved Proverb in 14, 15 and 14 rounds. Proverb beat
the corresponding Rust variant in 6, 7 and 8 rounds, respectively. Treat
those as close results on this host. A general index-widening optimization
needs a proof that every widened intermediate preserves modular semantics.

## Costs and reproduction

Compared drivers built with `cargo build --release --locked -p proverb-driver`
from [7df797ae3](https://github.com/nikhilgarg28/proverb/commit/7df797ae30fb98f56942ed23d9325f5a079f825a)
and [c52162061](https://github.com/nikhilgarg28/proverb/commit/c52162061d15160db1f93279f8ba159e943aa7e7)
on a shared AMD EPYC 9V74 Linux VM. Both drivers compiled the same input
files for each pair. Rust 1.100.1 supplied LLVM 23.1.5. The control used
Debian LLVM 19.1.7. GCC was 14.2. Release builds used native targeting.
Each row reports median time per call. Ratios and changes use the median
of within-round ratios, which can differ from a ratio of medians. The
[runner](proofs/compare.py) warms once, shuffles in each round, pins to
CPU 0, cycles four inputs and checks results and timed checksums against
independent reference values. Compare drivers **within** a version.
The LLVM versions ran separately.

[LLVM 23 and dev samples](records/proofs23.csv) ·
[LLVM 19 samples](records/proofs19.csv) ·
[Compiler samples](records/proofs-compile.csv)

Run from this checkout with absolute paths in BEFORE and AFTER. Select
the [LLVM 23 library](../../README.md#llvm-setup) first. The suite step
builds the six sieve binaries that the comparison reads.

```sh
python3 perf/runtime/run.py --proverb "$AFTER" --target-cpu native --validate-only
python3 perf/runtime/proofs/compare.py "$BEFORE" "$AFTER" --suite
PROVERB_LLVM_LIBRARY=/usr/lib/x86_64-linux-gnu/libLLVM-19.so \
  python3 perf/runtime/proofs/compare.py "$BEFORE" "$AFTER"
```

Seven alternating compile pairs on CPU 0 after a warm-up showed a median
of 355.9 → 344.5 ms for the cursor release object and 401.9 → 412.5 ms for
the matrix dev IR. Backend stages alone took 57.4 → 53.8 ms and 7.54 →
7.21 ms respectively. The initial dev comparison had unequal cache states.
I repeated both measurements after building a dev object with each driver
and verified all 369 native functions were reused in every measured
`--emit=clif` run. The CSV sums lowering, verification, optimization and
object stages for LLVM, and code generation plus assembly for Cranelift,
using `--timings-json`. Noise is large enough to preclude a compile-time
claim. The separate small compiler benchmark excludes both native backends.

## Next proof targets

[Range and enum results](RANGES.md) follow up on these experiments.

1. In [memoized Collatz](collatz/optimized.prvb), Core now proves
   `(x >> 1) + 1`. LLVM already removed the corresponding carry test.
   Concentrate on the next trajectory value and step count. Keep the
   sentinel path until each bound is proved. The standard library's
   `trailing_zeros` body is still pending, which blocks a direct source
   experiment skipping even runs.
2. Measure how often a proven narrow result feeds an index, comparison or
   wider sum in library clients. Prioritize those paths over adding new
   flag combinations that the optimizer already infers.
3. For broader range facts, associate evidence with the exact value and
   control-flow edge where it holds. Test mutations, joins and loop exits
   before introducing any LLVM assumption. Pointer provenance and alias
   claims need their own evidence.
