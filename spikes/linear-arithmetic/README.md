# Where linear arithmetic spends its time

**Question.** Can we speed up Proverb's linear arithmetic without changing the proof kernel or running Lean at compile time?

**Answer.** Yes, on the cases measured. The largest win came from choosing a simpler proof for a chain of comparisons. For general arithmetic, a balanced sum with a single final coefficient check captured most of the gain. Both still produce ordinary, checked Proverb proof terms. Caching only the elimination plan left the expensive work in place.

## Twelve u32 parameters and eleven inequalities

Medians in milliseconds for `direct12`. The solver is inside fill, which is inside elaboration plus fill. The separate recheck checks the filled program without search. Each column is a median of its own samples.

| Approach | Solver | Fill | Elaboration + fill | Recheck |
| --- | ---: | ---: | ---: | ---: |
| Current, fresh (0) | 25.79 | 30.36 | 39.15 | 12.06 |
| Current, warm plan (5) | 24.46 | 29.22 | 37.98 | 11.92 |
| Build only used proofs (1) | 23.53 | 28.28 | 36.37 | 12.24 |
| Balanced weighted sum (2) | 7.31 | 10.72 | 18.84 | 6.39 |
| Elimination graph (3) | 10.24 | 13.76 | 23.12 | 6.56 |
| Direct order path (4) | **0.68** | **3.59** | 12.39 | **2.84** |
| Order path then compact arithmetic (6) | 0.69 | 3.64 | 12.04 | 2.85 |
| Balanced sum without atom sharing (9) | 5.41 | 9.58 | 18.00 | 6.91 |

The current solver spent 11.82 ms closing and sharing the proof, and 10.89 ms interning and checking the candidate. Together those stages accounted for about 88% of the median solver time. Elimination took 0.63 ms, including 0.47 ms inside row combination. Input preparation took 0.33 ms. The numeric version of the same search took 0.19 ms. The baseline created 80 rows and kept 23 row bindings. All 16 warm-plan samples hit the cache, produced 47 rows and kept the same 23 bindings. Even a perfect plan still has to build and check those terms.

The middle half of solver samples ranged from 24.86 to 27.73 ms for the baseline, 6.97 to 7.51 ms for the balanced sum and 0.65 to 0.80 ms for the direct path. On this example the path cut solver time by 38× and elaboration plus fill by 3.2×. These are synthetic, single-obligation measurements. They do not predict a whole build speedup.

## Where the result transfers

Median time inside the solver in milliseconds. These smaller series ran under more variable load. A dash marks a variant outside that series. Mode 2 delegates to mode 1 when rounding is needed.

| Input | Current | Deferred | Balanced | Graph | Combined (6) |
| --- | ---: | ---: | ---: | ---: | ---: |
| Automatic u32 postcondition, 12 variables | 36.28 | 51.03 | 10.00 | 13.52 | 0.81 |
| Two relevant edges among 11 | 9.03 | 6.75 | 3.61 | 3.75 | 0.31 |
| Sum of eight naturals | 17.99 | 18.53 | 5.03 | 6.50 | 4.93 |
| Numeral multipliers | 4.96 | 5.29 | 3.12 | 3.06 | 2.78 |
| Signed addition | 11.06 | — | 5.98 | 6.38 | 7.29 |
| Natural subtraction with case splits | 21.71 | 17.61 | 9.87 | 9.23 | 9.65 |
| Integer parity contradiction | 5.36 | 4.64 | 4.98 | 4.40 | 4.06 |
| Weighted inequality requiring a cut | 4.63 | 4.55 | 4.73 | 4.56 | 4.06 |

### What to try in production

1. Reuse the existing order lemmas for longer exact paths. Proverb already tries short paths automatically. For `a < b < c < d < e`, keep the first strict edge and weaken the later ones to non-strict edges. Transitivity then proves `a < e`. This avoids the entire arithmetic certificate. Measure path frequency in real packages before projecting savings.
2. Retain the existing elimination logic. For a successful branch without rounding, propagate the weights and emit a balanced sum. Restore the old certificate as a bounded fallback for difficult inputs. There is little evidence to justify deferred construction on its own.
3. For branches needing integer cuts, try keeping canonical proofs only at those cuts and shared nodes. Compare against the simpler fallback on larger proof graphs. Profile binding and atom sharing next. Skipping sharing saved construction time on the primary example but increased candidate checking and rechecking relative to mode 2.
4. Defer a new reflected proof language. The data already show a gain from doing fewer equivalence checks with the current kernel. A fully reflected checker would have to beat these smaller terms while preserving the trust boundary.

## What the variants prove

The Rust solver and all the new proof builders are untrusted. They return ordinary terms to `linear::prove_with`. Each successful candidate goes through `has_type`, and every successful package also goes through `check_program_over` with search disabled. The harness checks the exported prelude up front and admits that same prefix into each fresh store before timing the fill. No new axioms, kernel reductions or calls to Lean.

| Mode | Experiment |
| --- | --- |
| 0 | Current eager row proofs, fresh search. |
| 5 | Same code with the PR's cancellation plan retrieved from an in-memory store. Check hits in the CSV. This gives the plan a favorable comparison without disk latency. |
| 1 | Run the same elimination loop on numbers and record input and combination steps. Walk backward from the contradiction, then emit only reachable rows using the original proof constructors. |
| 2 | Propagate multipliers backward to the original inputs and build a balanced sum of the weighted facts. If the derivation needs integer tightening, use mode 1. |
| 3 | Follow the elimination graph. Keep a canonical row where a result has multiple users or needs tightening. Compose the other steps directly. |
| 4 | Try a breadth-first path of exact normalized comparisons with `Nat.lt_le` and `Nat.le_trans`, then fall back to mode 1. |
| 6 | Try the path first, then use the balanced sum when possible and the graph for cuts. |
| 9 | Mode 2 without the final pass that shares repeated atom expressions. This trades term size for fewer tree traversals. |
| 7, 8 | Break mode 2 by dropping a contributing input, or break the graph's final coefficient witness by claiming false. Only used on cases with known valid certificates and no cuts. |

For example, take `2*x + y <= 10`, `4 <= y` and the negation `4 <= x` of `x <= 3`. Give those rows weights 1, 1 and 2. The sum has identical variable terms on both sides and constants 12 and 10. The kernel reduces the coefficient and constant tests of `Lin.farkas` once at the root. This avoids computing the equivalence of two row presentations at each `Lin.restate`. It is **partial reflection**. Input normalization and combination steps still use the existing `Lin.le_nf`, `Lin.scale_le` and `Lin.sum` lemmas. We did not time a new, fully reflected interpreter for a serialized proof language.

Where `2*x = 2*y + 1`, a single weighted sum cannot capture the parity contradiction. There is a rational solution. The graph keeps the integer rounding step checked by `Lin.tighten`. A transitivity proof also cannot replace this step.

## Measurements

The patch applies to [e754899](https://github.com/nikhilgarg28/proverb/commit/e754899552cdb5cd960a1cf9caca0f091f17dfef) from PR #273, which already includes cancellation plans. The surrounding spike directory can live on main independently. All inputs are fresh programs, with no body reuse. This answers what a fresh obligation costs, including the warm-plan case.

- Release Rust 1.100.1, x86-64 AMD EPYC 9V74 cloud VM, one worker per process pinned with `taskset`. Two unrecorded warmups per variant. The first variant rotates each repetition. Reported values are medians, with inclusive quartiles in the generated report. The primary series runs separately from the rest of the benchmarks, 16 measurements per variant. Other timing series have 10. Some series ran concurrently on different logical CPUs, including a repository build on CPUs 0 and 1. Shared-machine wall times are noisy. Small differences and absolute times deserve little weight.
- `primary.csv` uses 12 u32 parameters, 11 strict inequalities and one explicit `prove!(x0 < x11) by linear`, matching the shape of the PR #273 log. `runtime.csv` varies size, switches to an automatic postcondition (`word12`), includes a two-edge proof among 11 connected facts (`wide12`) and checks an empty package. `logic.csv` and `additional.csv` cover logic functions and selected litmus cases. `sum8` has eight variables whose sum is at most 16, the last seven each at least 2. It proves the first is at most 2.
- All raw times are nanoseconds. `total` is the sum of time inside the linear prover across attempts. `prepare` builds inputs, `search` includes `combine`, `emit` is deferred construction, `close` binds rows and the environment and shares expressions, and `check` includes interning and kernel candidate validation. Other work includes fact discovery, case handling, final wrapping, cleanup and warm-plan replay. `rows` counts the rows built or modeled, including tightening. `used` counts emitted row lets. Zero lets can still mean many inputs. `fast` counts path or compact-certificate uses. `accepted` counts candidates passing validation.
- `elab_linear` records how much of `total` happened in elaboration. Logic definitions can solve holes during elaboration, ordinary bodies during filling. `pipeline` is the per-sample sum of `elab` and `fill`, which already includes the solver. `recheck` is a separate audit in the same store and excluded from this sum. Parsing, resolving, source type checking, library setup, startup, erasure and code generation are outside these numbers. A package with few linear obligations may see little change.

## Controls and limitations

- The normal modes agreed on the observed accept/reject outcomes. A short automatic chain was solved without calling linear. The invalid strict bound has the counterexample `x = 1, y = 4`. All four linear rejection litmus inputs also failed as expected. The harness checks outcomes and candidate counts, without matching diagnostic text.
- `mutants.csv` has six failed attempts at the package level. For both corruptions on three otherwise successful examples, the checker ran and accepted zero candidates. Some failure diagnostics call the solver again. These are targeted tests, with no general soundness or completeness claim.
- Two inputs are excluded from speedup claims. The baseline failed to infer `x <= 6` from `x+y <= 10, y >= 4` over `Int` (`signed`). It did prove `x+y <= 7` from `x <= 3, y <= 4` (`intadd`). The standard library power example `pow-numerals.accept` also failed in the baseline harness. The timing harness uses the prelude and an empty standard elaboration environment. As a separate control, I ran the unmodified `proverb_testkit::litmus::report` on main at `84aac61` with its normal standard library. The power example passed there, as did `intadd`, `direct12` and `combination.accept`. The signed example and the intentionally invalid bound returned P0312. The signed example therefore warrants a separate investigation. Its failure predates the experimental changes.
- This experiment tries the path before normal fact collection and does not enforce identical limits and failure reasons for every input. A production design should preserve the specified bounds, retain ordinary search on misses, cap aggregate weights and expression growth, and measure proof size as well as time. The mode 9 result alone is insufficient reason to disable sharing for large expressions.
- No production compiler, specification, cache format or Lean files change. The patch is for this disposable experiment only.

## Reproduce

Use a Linux machine with Bash, Python 3.9+, Git, Rust and taskset. From the repository root, with the pinned commit available locally, run the following. Change CPU_A, CPU_B and CPU_C if CPU IDs 3, 4 and 2 are unavailable. The script writes new CSVs inside the disposable checkout. Running only `python3 spikes/linear-arithmetic/report.py` checks and summarizes the committed data.

```bash
set -eu
spike="$PWD/spikes/linear-arithmetic"
scratch=$(mktemp -d)
git worktree add --detach "$scratch/src" e754899552cdb5cd960a1cf9caca0f091f17dfef
git -C "$scratch/src" apply "$spike/experiment.patch"
cd "$scratch/src/compiler"
cargo build --locked --release -p proverb-elab --example linear_spike
bash "$spike/reproduce.sh" > "$scratch/summary.csv"
```

Rejection messages on stderr for the controls are expected. To run one input after generation, use `RUNS=16 MODES=01234569 taskset -c 2 target/release/examples/linear_spike inputs/direct12`. The CSV includes two extra counters for in-memory plan hits and misses. Logic definitions are solved during elaboration and cannot use that store in this harness.
