# Where proofs help Proverb compete with C and Rust

The [next round](ASSEMBLY.md) changes the recursive Fibonacci and native
sieve results and revisits all ten original programs.

Three changes pay for themselves on focused programs. Preserve the range of
a proved signed conversion, expose a dynamic slice bound at both widths
LLVM uses, and lower repeated bytes directly to a fill. The 25 existing
suite kernels produce **identical release object code in the .text section**
on both targets compared with 708b2897b. The focused results measure work
those kernels rarely do. Keep them separate when deciding what to tackle next.

## Matched results

Compare the **median paired Proverb time divided by competitor time**.
Below 1 favors Proverb. Parentheses count faster Proverb rounds out of 11.
I count a clear lead at a ratio of 0.95 or lower and at least eight faster
rounds against each competitor. A ratio up to 1.05 against both counts as
competitive, including wins. These are practical thresholds on a shared
machine. They do not establish statistical significance.

Each execution used CPU 0, one warmup and 11 rounds in shuffled order.
[Raw samples](records/opportunities23.csv) include per-call nanoseconds,
individual round seconds and checksums. The CSV expresses each build
relative to the first Proverb control, so its ratios run in the opposite
direction from this table. Compare valid inputs. Default release Rust has
overflow checks off. C uses unsigned arithmetic. Proverb retains extra
overflow handling in several recursive kernels.

### Original suite, idiomatic sources only

Four of ten kernels were competitive with both languages on native
(matrix multiply, dot product, binary search and histogram). Three were
competitive on portable x86-64 (the same list excluding histogram).
None cleared the two-competitor lead threshold. The clearest wins against
GCC were on arithmetic over arrays. Recursion remains the largest gap.

| Case | Native / C | Native / Rust | Portable / C | Portable / Rust |
|---|---:|---:|---:|---:|
| fibonacci | 3.694 (0) | 1.897 (0) | 3.430 (0) | 1.594 (2) |
| ackermann | 1.806 (0) | 1.118 (0) | 1.986 (0) | 1.140 (2) |
| collatz | 1.057 (3) | 1.273 (3) | 1.213 (1) | 1.062 (3) |
| sieve | 1.539 (0) | 0.974 (6) | 1.228 (0) | 0.864 (9) |
| matmul | 0.461 (11) | 0.941 (7) | 1.002 (5) | 1.010 (5) |
| dot | 0.468 (11) | 0.991 (6) | 0.425 (10) | 1.019 (4) |
| quicksort | 1.031 (4) | 1.074 (4) | 1.142 (2) | 0.991 (6) |
| binarysearch | 0.998 (6) | 0.777 (10) | 0.897 (6) | 0.950 (6) |
| fnv1a | 1.043 (5) | 1.107 (4) | 1.174 (2) | 1.267 (1) |
| histogram | 0.750 (11) | 1.040 (5) | 0.854 (9) | 1.092 (4) |

### Focused comparisons

All four were competitive on both targets. Three cleared the lead threshold
on native (unwrap, signed conversion and slice window), two on portable
(signed conversion and slice window). These probes deliberately exercise
the optimized operations. They do not estimate a typical application mix.

| Case | Native / C | Native / Rust | Portable / C | Portable / Rust |
|---|---:|---:|---:|---:|
| option | 0.721 (10) | 0.714 (11) | 0.901 (8) | 0.988 (8) |
| nonnegative | 0.566 (11) | 0.807 (10) | 0.620 (8) | 0.876 (8) |
| window | 0.345 (11) | 0.547 (11) | 0.501 (11) | 0.882 (10) |
| fill | 0.411 (11) | 0.886 (7) | 0.658 (10) | 0.958 (6) |

### Isolate the compiler changes

The same Proverb source was built with both drivers. Negative percentages
mean less time in this round. The unwrap optimization was already on the
branch at 708b2897b, making the option row a control for timing noise.

| Program | Control | Native change (wins) | Portable change (wins) |
|---|---|---:|---:|
| option | 708b2897b | +5.3% (5) | −0.5% (6) |
| nonnegative | 708b2897b | −14.9% (11) | −7.7% (8) |
| window | 708b2897b | −60.9% (11) | −41.1% (11) |
| window | 64-bit bound only | −60.4% (11) | −48.1% (11) |
| fill | 708b2897b | −22.9% (10) | −13.5% (10) |

Grouped FNV took 0.982× the original time on native and 1.055× the original time on x86-64. This compares two Proverb source forms on the current compiler.

### Sensitivity to the host and the exact proof

An [earlier pass](records/opportunities-first.csv) used the intermediate
compiler with only the wide comparison. Its window took 1.41× Rust time
on native and 1.58× on portable. The final paired run includes this
intermediate driver again to control for the host. On unchanged native
binary search, the Proverb/Rust ratio moved from 1.14 to 0.78. The
ordering of close results needs a dedicated host. Native matrix multiply
and dot beat GCC in every round of both runs. Recursive Fibonacci had a higher median time than
both competitors in both runs on both targets.

## Priorities for ordinary programs

1. **Recursive arithmetic.** Fibonacci and Ackermann each propagate
   overflow sentinels inside recursion. Neither competitor does that work
   on the supported inputs. Try checked bounds on recursive results and
   compare call counts and frames with the same recurrence. Keep the
   [iterative Fibonacci](fibonacci/proved.prvb) comparison separate.
2. **Loops over collections.** Try proving the final marking step in the
   idiomatic sieve and the shrinking interval in binary search. Check that
   widening preserves all exits and removes the corresponding bounds
   branches. Use the pointer-width sieve as a positive control.
3. **Histogram updates.** Test the selective unroll policy below across
   more bin sizes, input distributions and CPU families. Record bytes
   and compile time alongside throughput. Leave the source loop simple.
4. **Collatz.** Separate the cost of the overflow result from the
   recurrence. Retain the checked fallback beyond the prefix that can
   actually be proved.

## Decisions on the [twelve candidates](RANGES.md#twelve-opportunities-in-priority-order)

The [site counts](records/range-sites.csv) measure opportunities in source
lowered to LLVM. A count alone says little about which paths run or how much
LLVM already knows. The compiler consumes facts at the operation where Core
checked the obligation. It never turns an arbitrary user annotation into an
assumption.

| # | Decision | Evidence and limit |
|---:|---|---|
| 1 | Keep fixed-array bounds | The [weighted histogram](RANGES.md) lost eight byte extractions. Strict bounds apply to elements and inclusive bounds to endpoints. |
| 2 | Keep proved impossible paths and two-case dispatch | The [unwrap](proofs/option.prvb) loses the failure branch after inlining. An explicit abort remains observable. Validate tags separately. C gets the direct loop without an Option. |
| 3 | Keep layout-based offset flags | For a supported fixed array the final one-past offset still fits. Leave pointer provenance and dynamic stride calculations alone. No isolated timing claim. |
| 4 | Keep direct bounded literal shifts | The earlier suite showed no release speedup. Keep the checked left-shift overflow test and the large-count semantics. |
| 5 | Ship a limited scalar bound | In [nonnegative](proofs/nonnegative.prvb) an advancing cursor is converted to signed and divided by three. A proved same-width conversion between signed and unsigned excludes the high bit. LLVM switches from signed to unsigned division. Avoid adding a general contract solver to codegen. |
| 6 | Ship dynamic element bounds | In [window](proofs/window.prvb) an indexed read precedes a reusable circular-index helper. LLVM eliminates its redundant remainder on both targets. See the control below. |
| 7 | Keep no-wrap induction and a separate tail | [Grouped FNV](proofs/multiple.prvb) demonstrates an exact multiple. A mere upper bound cannot justify skipping the tail. |
| 8 | Keep pointer-width source where profitable | [Widening just the inner sieve loop](RANGES.md) changed sign between runs. Using pointer width throughout saved 27% in that comparison. A rewrite must cover the last increment and every exit. |
| 9 | Leave simple overflow specialization to LLVM | After returning early for n > 1431655765, both overflowing_mul(3) with an overflow sentinel and the proved multiply optimize to a comparison, mul nuw and select. [Collatz](proofs/prefix.prvb) benefits from a bounded prefix, with overflow handling still needed later. |
| 10 | Preserve conversion semantics | Use zext nneg for proved signed-to-wider-unsigned conversions. Keep the previous truncation flags. A wrapping conversion alone supplies no range. The [cursor experiment](PROOFS.md) measures an earlier narrowing change. |
| 11 | Use the known byte extent for fills, keep default alignment | [Byte bins](proofs/fill.prvb) initialize 4096 runtime bytes with one memset. Integer literals qualify only when every stored byte agrees. Forcing larger stack alignment gave mixed results. |
| 12 | Use memcpy for proven disjoint copies | CopyBytes requires nonoverlap. Repeated-element expansion copies at most the initialized prefix into the next region. Keep memmove for MoveBytes and aggregate assignments. LLVM infers captures(none) on the recursive sort pointer, which is written. No global readonly or noalias. |

### Correctness and controls

* The [fact policy](../../compiler/crates/backend_llvm/src/facts.rs) restricts
  conversion hints to proved operations. Checked operations, overflow
  flags and wrapping casts receive no new promise. Unsigned to *wider* signed can
  preserve a set source high bit. Tests enumerate the high half of the
  16-bit domain across modes, signedness and three target widths.
* For a slice element with storage, [lowering](../../compiler/crates/backend_llvm/src/lower.rs)
  loads the length from the descriptor used for the address. Core requires
  the evaluated index to be strictly below that length. Comparing the
  64-bit index with the zero-extended 32-bit length lets LLVM narrow the
  remainder from 64 to 32 bits. Since the same comparison implies the
  index fits in 32 bits, truncating it with nuw and restating that bound
  is sound. This removes all five native and the one portable optimized
  remainder sites. No new endpoint, alias, alignment or pointer guarantees.
* The [driver test](../../compiler/crates/driver/tests/build_commands.rs)
  checks the SSA operands, final-element projection, signed boundary, wrap,
  rejected missing proof and execution in both profiles. Mutating the
  fact rule to accept wrapping or inspecting just the first byte of a
  constant repeat each broke a corresponding test. Both mutations were reverted.
* A language limitation surfaced on 708b2897b. In the nonnegative loop,
  moving the cast into the call argument, using a helper taking i32 and
  converting its result back with u32::truncate caused a compiler worker
  stack overflow during checking. The measured helper accepts u32 and
  requires the explicit upper bound. The compiler crash remains open.

## Inlining and unrolling

**Keep LLVM's default policy.** With the default release pipeline only
recursive Fibonacci, Ackermann and both quicksort variants retain direct
non-intrinsic calls in the 25 Proverb kernels. The cross-module generic
client below optimizes down to one arithmetic operation in its exported
release entry. The [previous comparison with Rust](INLINING.md) found both
compilers inline the small helpers. The unwrap difference comes from
eliminating a failure path after inlining.

| Policy tested in isolation | Native .text bytes | Portable .text bytes |
|---|---:|---:|
| Default | 21,210 | 10,417 |
| Force inline internal functions without a direct self-call | 21,195 | 10,412 |
| Align byte-array stack slots of at least 100 bytes to 16 | 21,210 | 10,401 |
| Align those slots to 32 | 19,742 | 10,153 |
| Request four-way unrolling | 36,993 | 52,132 |
| Request eight-way unrolling | 88,690 | 195,993 |
| Omit the frame-pointer requirement | 19,949 | 10,031 |

[Per-object sizes and calls](records/policy-sites.csv) sum all 25 objects,
including helpers. These were temporary edits to raw release IR at 708b2897b
before LLVM 23 default O3. The policies in table order are base, inline,
a16, a32, u4, u8 and nfp. The unroll variants attached llvm.loop.unroll.count
to backward unconditional edges. The [timing screen](records/policy-screen.csv)
used seven short shuffled rounds, skipping duplicate code, legacy Collatz
with different work and forced unroll outputs above 4 KiB. Baseline bytes
were checked against the suite before timing. Treat these as exploratory.
Forcing four-way unrolling took 4.28× the default time for native idiomatic
matrix multiply. Native dot already emits 64 vector multiplies of 16 lanes
each. Portable dot processes two four-lane vectors per trip by default and
eight with the four-way request. More copies do not guarantee a faster loop.
Keep frame pointers for debugging given the mixed timing results.

### Target only the initialization or update loop

[Eleven paired rounds](records/targeted-unroll.csv) changed just the first
loop in each indicated program before O3. The factor counts scalar random
generator updates in optimized IR. Time includes the complete kernel.
Other build work ran on separate cores during this trial.

| Target and source | Updates per trip | Bytes | Time change | Faster rounds |
|---|---:|---:|---:|---:|
| Native idiomatic histogram | 2 → 8 | 574 → 894 | −8.8% | 8/11 |
| Native optimized histogram | 2 → 8 | 1110 → 1430 | −15.7% | 9/11 |
| Portable idiomatic histogram | 1 → 4 | 207 → 383 | −24.3% | 9/11 |
| Portable optimized histogram | 1 → 4 | 269 → 445 | −12.4% | 9/11 |
| Native idiomatic quicksort | 8 → 16 | 716 → 892 | +0.3% | 5/11 |
| Native optimized quicksort | 8 → 16 | 1260 → 1436 | −3.4% | 7/11 |
| Portable idiomatic quicksort | 2 → 4 | 418 → 448 | −4.3% | 6/11 |
| Portable optimized quicksort | 2 → 4 | 498 → 528 | −11.8% | 8/11 |

The histogram result warrants a size-limited, target-specific experiment
on other update loops. Doubling the size of a short loop is a material
cost. Faster initialization alone gives weak evidence for improving
idiomatic quicksort. Measure partitioning and recursive calls separately.

For a variable trip count the checked prefix of grouped FNV uses
groups ≤ 16384 and n = groups × 4. LLVM emits four scalar steps per
portable prefix trip and a separate one-step tail. Inputs above 65536
keep the original sentinel. A direct proof from a remainder precondition
to a contradictory branch was rejected with P0312, so the exact product
carries the fact without a new assumption.

## Edit and compile cost

The [cross-module client](proofs/edit.py) calls a generic identity through
a helper. Changing the helper from addition to subtraction changes the
program result from 42 to 8 on every build. Dev reuses two of three
objects and rebuilds one after the edit. Linked .text is unchanged at
38,497 bytes in dev and 262 in release. These [medians](records/edits23.csv)
compare 708b2897b with this compiler across seven alternating rounds after
warmup on cores 2 and 3. Clean means a fresh package with a warm sysroot.

| Profile and action | Driver total ms | LLVM optimization ms |
|---|---:|---:|
| dev clean | 297.94 → 290.14 | — |
| dev edit | 323.70 → 324.61 | — |
| release clean | 384.30 → 450.91 | 33.63 → 52.15 |
| release edit | 443.21 → 469.39 | 30.07 → 43.16 |

The [fill compilation](records/fill-cost.csv) exercises the changed path.
Seven alternating native release object builds after warmup with
`--timings-json` gave 266.46 → 42.63 ms in LLVM optimization
and 818.99 → 398.85 ms total. Object .text changed from
8989 to 894 bytes.

The small single-thread compiler control in [the stage log](../log.jsonl)
recorded checking at 141.68 → 179.44 ms, erasure at 5.63 → 7.37 ms and
backend preparation at 0.20 → 0.18 ms. It excludes native lowering.
The checker and erasure were unchanged in this round. Variation here
and on the client makes the total latency results inconclusive. Release
edit totals after the change ranged from 278 to 1414 ms. Recheck this
possible regression on an isolated machine before drawing conclusions.

## Reproduce

Linux x86-64, shared AMD EPYC 9V74, GCC 14.2 at O3 and Rust 1.100.1
at opt-level 3 with panic abort. Proverb release and Rust use LLVM 23.1.5.
Set PROVERB_LLVM_LIBRARY to the [matching Rust library](../../README.md#llvm-setup).
Use absolute release driver paths for the current branch and 708b2897b.
Run the commands separately for each target since the suite reuses its build directory.

```sh
for target in native x86-64
do
    python3 perf/runtime/run.py --proverb "$DRIVER" --target-cpu "$target" --validate-only
    python3 perf/runtime/proofs/opportunities.py "$DRIVER" --before "$BEFORE" \
        --target "$target" --suite-build perf/runtime/build > "$target.csv"
done
taskset -c 2,3 python3 perf/runtime/proofs/edit.py "$BEFORE" "$DRIVER" > edits.csv
```

For the optional `--wide-only DRIVER` comparison, build this branch
without the three statements in the slice projection starting with
`let narrow` and ending with the second assume. The four focused cases
each check 13 boundary inputs and four timed answers against a Python
oracle. Grouped FNV checks both sides of the first group boundary and
the maximum accepted input plus sentinel cases. The suite uses its
manifest. All timed runs check accumulated results.
