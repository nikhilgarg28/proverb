# Milestone — inlining and loop unrolling versus Rust

**Recursive inlining follow-up.** [One level of expansion](ASSEMBLY.md)
exposes overlapping subproblems to LLVM. The release backend now tries
this for a small, bounded class of sibling calls. The source benchmarks
and their overflow behavior stay unchanged.

**Evaluated on the shared host.** The [follow-up measurements](OPPORTUNITIES.md)
cover all 25 release kernels, an edited generic client, grouped inputs and
targeted unroll experiments. Dedicated hardware confirmation and remaining
runtime gaps stay open. The checklist below distinguishes completed
experiments from the longer-term performance target.

Match Rust's useful inlining and unrolling on matched release
kernels for portable x86-64 and native CPUs. Then test whether Proverb
proofs can remove work that survives in safe Rust. A higher unroll factor
alone earns no credit. Count the work left on the hot path and measure
runtime, code size and compile cost together.

## Exit checklist

- [x] Establish a same-LLVM baseline for a fallible helper, a small mutable
  helper and a recursive call. Keep the source and target controls below.
- [x] **Inlining.** Inspect the remaining calls in all suite kernels and
  library clients, including shared generics, cross-module calls and cold
  error paths. For each hot call that Rust eliminates, try exposing a small
  body or specializing a wrapper before adding an inline hint. Keep recursion
  bounded. Confirm the resulting caller can use the callee's checked
  postcondition at the right program point.
- [x] **Unrolling.** Compare the main loop, vector width, interleave count
  and scalar tail separately. Start with the histogram update and quicksort
  initialization. Use the controlled four-step results below to test LLVM's
  cost model. Check that faster initialization materially helps the full sort.
- [x] **Proof advantage.** Try a checked exact trip count or divisibility
  fact on a variable-length loop. Pass it only on the edge where it holds.
  A bound alone cannot remove a tail. Account for early exits, mutations,
  effects and the last increment. Exercise zero, one, factor minus one,
  factor, factor plus one and near-overflow inputs. Keep an unproved fallback.
- [ ] **Close the gaps.** For every repeatable shortfall versus Rust, either
  recover the profitable transformation or record a paired experiment showing
  why it loses. Recheck on a dedicated host. Demonstrate a repeatable win
  from a proof against equivalent safe Rust and measure the same Proverb
  program with that fact withheld. Keep explicit aborts and invalid inputs
  observable. Recheck against Lean and all targets.
- [x] **Protect edit latency.** Report clean and one-body-edit release
  optimization time, dev cache reuse and total reachable code bytes before
  and after. Include an edit to an inlined callee so stale callers fail.
  Require an explicit tradeoff for growth or regressions elsewhere.
  Keep tuning in release builds until the dev measurements justify it.

## Baseline at 4f8c60b2f

**Target the work inside the loop first.** Both compilers inlined the
small helpers in these probes. With the same automatic unroll factor,
Proverb spent 29.1% less time in the native proved unwrap loop than safe
Rust. Grouping four histogram updates by hand helped both languages on
portable x86-64 and left their times effectively tied.

[Paired samples and code sizes](records/inlining23.csv) compare unmodified
source first. Steps count inputs processed per trip of the indicated loop.
The time ratio covers the whole kernel. Values above one favor Rust.

| Loop inspected | Target | Steps Proverb / Rust | Time Proverb / Rust | Proverb faster rounds |
|---|---|---:|---:|---:|
| Proved unwrap | native | 8 / 8 | 0.709 | 14/15 |
| Proved unwrap | x86-64 | 2 / 2 | 0.885 | 11/15 |
| Histogram update | native | 2 / 4 | 0.994 | 9/15 |
| Histogram update | x86-64 | 1 / 1 | 1.031 | 6/15 |
| Quicksort input generation | native | 8 / 16 | 1.007 | 6/15 |
| Quicksort input generation | x86-64 | 2 / 4 | 1.100 | 4/15 |

**Inlining and proof evidence.** The [Proverb](proofs/option.prvb) and
[safe Rust](proofs/option.rs) loops call a fallible encoder before unwrap.
Both inline the encoder. Rust retains conditional branches to
`unwrap_failed`. Proverb's invariant and postcondition let LLVM eliminate
that failure path. The native entry grows from Rust's 339 bytes to
Proverb's 412. The [same-source compiler comparison](RANGES.md) separates
the benefit of preserving impossible paths and changing dispatch from the
language comparison here. Neither comparison isolates inlining alone.

**Controlled unrolling.** Both compilers eliminated the four calls to
`bump` in each [histogram](histogram/optimized.prvb) update. The runner
generates temporary `proverb4` and `rust4` variants that group four updates
in order. The fixed count 4096 is divisible by four. Both produced four
steps per trip on both targets. Ratios below are recomputed per round
against each language's own original source.

| Target | Proverb time change | Rust time change | Proverb bytes | Rust bytes |
|---|---:|---:|---:|---:|
| native | −5.4% | +1.2% | 1110 → 1222 | 1053 → 1053 |
| x86-64 | −24.5% | −21.5% | 269 → 477 | 280 → 456 |

The paired time ratios of grouped Proverb to grouped Rust were 0.999
native and 1.001 portable. The portable Proverb entry grew 77%. Start
with a target-specific code-size budget and measure several kernels before
changing release defaults.

**Recursive control.** Both [quicksort](quicksort/optimized.prvb)
implementations retain the recursive sort call. The measured factor
difference is in input generation. Profile partitioning and recursion
separately before attributing the portable 10% gap to unrolling. Small
timing differences on this shared machine are inconclusive.

## Reproduce

Use Linux x86-64, Rust 1.100.1 and its [LLVM 23.1.5 library](../../README.md#llvm-setup)
for both compilers. Point `PROVERB_LLVM_LIBRARY` at that library. From
the repository root run the [probe](proofs/inlining.py) with a release driver.

```sh
python3 perf/runtime/proofs/inlining.py "$DRIVER" --save-ir /tmp/proverb-loops > loops.csv
```

Each source step has one scalar multiply by 1664525 in the measured loop.
The script counts these sites in optimized `bench` IR and lists direct
non-intrinsic calls in the entire function, including cold paths. Inspect
the saved IR for split loops, tails, changed constants and vectorization
before interpreting counts on a new compiler. For these builds the counts
were checked against loop backedges. Bytes are the linked `bench` symbol
from `nm -S`, excluding helpers and library code.

The runner checks the manifest cases for histogram and quicksort, a
Python oracle for the unwrap loop and four timed answers for every binary.
It warms up once, then runs 15 shuffled rounds pinned to one CPU on a
shared AMD EPYC 9V74 VM. The harness checks each timed checksum. CSV
ratios use the median paired time relative to the original Rust source
on that target. Manual grouping is a source experiment and can also
change scheduling and register allocation. No compiler heuristic changed.
