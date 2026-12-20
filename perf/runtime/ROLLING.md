# Shared rewrites and LLVM specialization

The release driver selects a [shared implementation](../../compiler/crates/codegen/src/optimize/mod.rs)
before the backend decides how to lower it. A whole-function reduction
describes what the original function computes. It survives scalar
rewriting so a target can still lower the reduction directly. A fill
inside one loop depends on the original statement IDs and cannot be
applied to a replacement body.

The shared layer now handles [rolling reuse](../../compiler/crates/codegen/src/optimize/rolling.rs),
proved arithmetic in maps and [bounds for packed arithmetic](../../compiler/crates/codegen/src/optimize/reduce/window.rs).
For example, a backend asks whether an interleaved filter with a chosen
lane count fits in 16 bits. The shared code checks the weighted
numerator and the worst partial sum. For repeated diffusion it also
checks whether a pass preserves the byte maximum. The backend still
chooses the instruction set, register widths and size thresholds.

## Did the previous LLVM optimizations survive?

* The previous [release driver](https://github.com/nikhilgarg28/proverb/commit/abd728b79cb2fe4665a2227eb16d2af9d132e477)
  and the split driver produced **68 identical objects** for 34 programs
  each built for baseline x86-64 and native. This covers the ten idiomatic
  programs and 24 broader examples, including recursion, fills, filters
  and diffusion. [Object hashes](records/rewrite-objects.csv)
* All 15 native external kernels and all five supported AVX2 kernels
  produced identical objects with the shared rewrite enabled and with
  the previous LLVM backend alone. These tests use the same checked
  program and current shared library dependencies in both arms. They
  also check expected LLVM operations and compare results and inputs
  with independent references. The private entry adapter in the
  [runner](external/run.py) now enables the same rewrite as release builds.
* The generated-input runner found identical linked kernel disassembly
  across both drivers for all nine cases. This includes the code that
  generates each input. Each binary passed 83 inputs per case.

The following comparison uses paired median time ratios on an EPYC 9V74
with LLVM 23.1.5, Rust 1.100.1 and GCC 14.2. Greater than one favors
Proverb. Each column is the geometric mean across the indicated programs.
These are selected kernels, some with related computations. Timing on
a shared VM varied even for identical objects. Use byte equality as
the regression check and treat close races as ties.

| Suite | Rounds | Rust / Proverb | GCC / Proverb | Hand assembly / Proverb |
|---|---:|---:|---:|---:|
| [15 external](records/rewrite-split.csv) | 15 | 1.78× | 1.98× | 1.07× |
| [9 generated](records/rewrite-hand.csv) | 11 | 7.22× | 10.19× | 1.13× |

The assembly comparison uses the primary `hand` variant throughout.
Alternative packed and VNNI implementations for taps and product are
separate rows in the raw external run. The largest gaps to the
primary assembly peer were external ridge (0.84×) and generated edges
(0.87×). The earlier [window measurements](STENCILS.md) provide
additional context. None of these parity checks implies a speedup over
the previous driver.

## Reuse without target-specific instructions

[Scale](external/scale.prvb) maps each word to `(x[i] >> 8) * 17 + 29`.
The multiplication and addition carry existing Core no-overflow facts.
The consumer sums XORs of samples two places apart. Instead of storing
4,079 samples, evaluate the first two once and carry them as scalars.
At iteration i the state contains map(i) and map(i+1). Compute map(i+2)
at its original use, then slide the pair forward. Every map operation
uses the same operands it had in the complete original fill. No new
proof obligations, assumptions or searches are introduced.

[Legality and budgets](../../compiler/crates/codegen/README.md#portable-array-fusion)
require a complete pure producer, unchanged inputs, proved increments
and stable proved offsets. A changed index, conditional read or alternate
backedge rules out rolling reuse. Other legal direct substitutions can
still apply. The default selects reuse for a multi-step producer and
two read sites separated by one or two elements. Short one-step maps
with two reads keep direct substitution.

### Five new external inputs

[21 paired rounds](records/rewrite-rolling.csv) compare materialization
with the shared rewrite on the same backend. GCC compiles Proverb C at
`-O2 -march=x86-64`. Scalar GCC adds `-fno-tree-vectorize`. Cranelift
uses speed optimization. Both LLVM arms suppress custom target strategies
and retain LLVM's own optimization pipeline. The other 12 programs in
the CSV are controls from the [previous study](PORTABLE.md).

| Program | Scalar GCC | GCC | Cranelift | LLVM x86-64 | LLVM native |
|---|---:|---:|---:|---:|---:|
| [Scale](external/scale.prvb) | 1.61× | 1.75× | 1.43× | 1.13× | 2.40× |
| [Slope](external/slope.prvb) | 1.48× | 1.60× | 1.60× | 0.95× | 0.75× |
| [Delta](external/delta.prvb) | 1.41× | 2.83× | 1.62× | 1.58× | 3.44× |
| [Echo](external/echo.prvb) | 1.26× | 1.39× | 1.42× | 1.07× | 1.08× |
| [Calibration](external/calibration.prvb) | 1.36× | 1.36× | 1.87× | 1.42× | 3.02× |
| Geometric mean | 1.42× | 1.72× | 1.58× | 1.21× | 1.82× |

Scale and slope informed the cutoff. Delta, echo and calibration were
added to test it. Delta reverses read order, echo has wrapping products
and an unused suffix, and calibration has a single read and a branch.
Calibration benefits from proved arithmetic alone. It uses no history.
All 17 programs passed 18,106 comparisons on 1,582 input arrays, including
unchanged-input checks and structural validation of rewritten IR.

The delta disassembly shows the same transformation taking two forms.
With vectorization disabled GCC loads one new word per iteration, shifts
it and multiplies by 37 with two address calculations. The previous value
stays in a register. Native LLVM forms packed products with `vpmaddwd`
and aligns neighboring samples with `valignd`. Neither instruction is
requested by the shared pass.

Slope is sensitive to timing noise. The first run above was slower on
both LLVM targets. A [separate repeat](records/rewrite-repeat.csv)
covered random, constant, alternating and sparse inputs with 15 rounds
each. Slope was faster in 44/60 baseline rounds (median 1.09×) and
42/60 native rounds (1.10×). The native loop still has a dependent
multiply and XOR chain. Treat this case as inconclusive. In the same
repeat, native echo reached 1.09× (52/60) and scale 2.46× (60/60).

The wider alternatives remain disabled. Rolling mix, triad and taps
gave 0.98×, 0.93× and 0.98× on GCC. Contrast at distance five gave 0.95×
on baseline LLVM. Native LLVM's specialized reductions for mix, triad
and taps still beat their rolling alternatives by 1.94×, 1.58× and
1.44× respectively. These alternatives are measured by substituting
a candidate into a fresh structurally verified image.

The [planning census](records/rewrite-plans.csv) across 60 programs found
18 legal scalar candidates and selected 11. Median planning time per
program was 2.28 microseconds fresh and 66 nanoseconds cached. For the
five new programs fresh planning took 5.8–7.0 microseconds. These are
warm isolated planning measurements, excluding checking and emission.

One separate frontend problem surfaced. Adding `+ 11` after `* 37` in
delta kept `proverb elab --core` busy for over 55 seconds before the run
was stopped. Dropping that final addition let the benchmark run. Scale
still exercises both proved arithmetic operations. The cause of the
slow elaboration remains open.

## Reproduce

Use the same LLVM library and host for both drivers. Set OLD to a saved
release binary from abd728b79 and NEW to the current release binary.
Choose available CPU numbers. The assembly runs need the CPU features
checked by the scripts. Use `--only scale slope delta echo calibration`
for the five portable cases without assembly peers.

```sh
python3 perf/runtime/proofs/objects.py "$OLD" "$NEW"
python3 perf/runtime/external/run.py "$NEW" --before abd728b79 --require-identical --rounds 15 --cpu 4
python3 perf/runtime/external/run.py "$NEW" --before abd728b79 --require-identical --target-cpu x86-64-v3 --only ridge mix triad spread drift --validate-only
python3 perf/runtime/proofs/hand.py "$NEW" --before "$OLD" --rounds 11 --cpu 4 --assembly-dir /tmp/hand
python3 perf/runtime/external/portable.py "$NEW" --rounds 21 --cpu 3
python3 perf/runtime/external/portable.py "$NEW" --only slope echo scale --rounds 15 --cpu 4 --distributions
taskset -c 2 python3 perf/runtime/proofs/plans.py "$NEW"
```
