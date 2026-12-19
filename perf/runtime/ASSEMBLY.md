# What changed after reading the assembly

**Recursive Fibonacci now beats both stock compilers on both targets.**
On native, the median per call went from 31.71 to 0.89 ms, compared with
9.56 ms for GCC and 18.82 ms for Rust. This benchmark cycles through
inputs 35, 34, 33 and 32. The same compiler change reduced time by
96.4% on a second recurrence. The native sieve took 44.3% less time
at 32,768. Neither original source changed.

Five of ten idiomatic programs were competitive with both languages
on native and three on portable x86-64. Fibonacci and matrix multiply
cleared the lead threshold on native and Fibonacci did on portable.
Matrix multiply generated identical code to the previous round, so
its ranking change cannot be credited to this patch.

## Ordinary source, same inputs

| Program | Native / GCC | Native / Rust | Portable / GCC | Portable / Rust |
|---|---:|---:|---:|---:|
| fibonacci | 0.105 (11) | 0.047 (11) | 0.078 (11) | 0.039 (11) |
| ackermann | 2.103 (0) | 1.231 (1) | 1.982 (0) | 1.177 (3) |
| collatz | 1.117 (2) | 1.293 (1) | 1.076 (5) | 1.146 (4) |
| sieve 32768 | 0.746 (7) | 0.400 (10) | 1.280 (2) | 1.063 (5) |
| matmul | 0.498 (11) | 0.904 (8) | 0.840 (7) | 1.071 (4) |
| dot | 0.472 (11) | 1.024 (4) | 0.444 (11) | 0.977 (7) |
| quicksort | 1.135 (2) | 1.049 (4) | 1.120 (1) | 1.041 (3) |
| binarysearch | 0.909 (6) | 0.836 (7) | 1.266 (2) | 1.019 (5) |
| fnv1a | 0.952 (7) | 1.064 (4) | 0.978 (6) | 1.067 (5) |
| histogram | 0.761 (9) | 1.051 (4) | 0.986 (6) | 0.963 (6) |

These rows use the original idiomatic sources. The two compiler changes
affect three of the 50 Proverb release objects compared with 42830c37d.
Fibonacci changes on both targets and sieve on native. The remaining
47 .text sections match byte for byte. A changed ranking for unchanged
code is evidence of timing variation. This shared host is particularly
noisy on short runs.

The tables give median paired **Proverb time / competitor time** with
Proverb's faster rounds in parentheses. Smaller is better. As in the
[previous comparison](OPPORTUNITIES.md), a clear lead requires at least
5% less time and eight wins in eleven rounds against each language.
Competitive means at most 5% slower than each, including wins. The
[raw CSV](records/assembly23.csv) instead divides each build by Proverb
and counts wins for that build. Interpret the paired ratios separately
from the per-build medians. Default release Rust has overflow checks off.
Proverb's recursive benchmarks keep the original overflow handling.

## Recursion can hide a repeated calculation

The [original Proverb function](fibonacci/idiomatic.prvb) adds two
recursive results and returns the maximum u32 on overflow. Its old
machine code called the function twice and used a conditional move.
Rust's ordinary addition let LLVM introduce an accumulator and turn
the second call into a loop. GCC emitted a much larger body with
several recursion levels expanded. The linked entry and its helper
occupied 789 bytes in GCC versus 80 in Rust.

### Try one level, preserve every overflow result

For a call with argument n, expand the two recursive calls once.
Above the base cases this exposes the following computation, with sat
standing for the original addition and overflow result.

```text
left  = sat(f(n-2), f(n-3))
right = sat(f(n-3), f(n-4))
result = sat(left, right)
```

LLVM infers that this function has no memory effects and reuses the
middle result. The native recursive helper contains three calls and three
conditional moves. The additional static call site corresponds to far
fewer calls during execution. The original entry count is 1 for n below
2, then 1 plus both child counts. The new counts start at 1, 1, 1, 3,
then add 1 to the counts at n−2, n−3 and n−4. At n = 35 that gives
**29,860,703 → 629,846** helper entries. Across the four timed inputs
there are about 43 times fewer entries. These are counts derived from
the emitted branches, without instrumenting the timed binaries.
The object .text section grows from 83 to 150 bytes.

The [release policy](../../compiler/crates/backend_llvm/src/tuning.rs)
selects small internal functions with one integer parameter, exactly
two direct self calls in one block, and two different positive literal
decrements proved to fit. The initial cost budget is 64 statements, 24
locals and 16 bytes per local, with no explicit continue. This is a
heuristic about likely overlap. Each call still runs the original checked
body. Only direct self calls in the original point at a private copy.
Calls inside the copy and all function addresses refer to the original.
LLVM may inline the copy and prove reuse legal. The backend assumes
neither purity nor termination and never reassociates saturating arithmetic.

[Initial depth trials](records/recursive-screen.csv) edited unoptimized
release IR before LLVM O3. The all variants expanded every self call
through one to four always-inline copies. The one variants expanded only
the first Fibonacci call or the inner Ackermann call. Deeper expansion
increased native Fibonacci code to 998 bytes and lost to the single
level. One level made Ackermann **21% slower** on native. Four levels
cut its time by 36% but grew the object from 106 to 1,197 bytes.
The shipped policy leaves Ackermann alone. It uses the normal inliner,
with no always-inline attribute.

## The sieve pays to set up vector stores

GCC's native marking loop used a scalar store, add, comparison and
branch. LLVM 23 formed a vector loop and a vector remainder loop in
Proverb and Rust. Both had scatter stores. Vector setup introduced
integer division by a changing step. For many primes only a few marks
remain. Proverb's old entry had eight unsigned divide instructions
and three scatter instructions in its assembly, including alternative
widths and tails. These are static sites. A step does not execute all
eight divisions.

The [screen](records/recursive-screen.csv) compares default code with
disabling loop vectorization at backward unconditional branches (scalar)
and setting the native prefer-no-scatter feature (ns). The CPU preference
alone grew the object from 878 to 1,201 bytes. Disabling vectorization
everywhere hurt the pointer-width sieve. Restricting the hint to the
marking loop eliminated the divisions and scatters while leaving other
loops eligible. Native idiomatic sieve .text fell **878 → 503 bytes**.

An [early policy](records/stride-screen.csv) also suppressed vectorization
of standalone constant stores with a runtime stride. Cycling through
steps 1–4 increased time by 24% in that screen. The final policy requires
a real enclosing loop backedge. It applies only to release, on native
AVX-512F and fixed x86-64-v4. It recognizes a constant u32 store through
a converted index and an addition of a variable stride to that index.
The hint supplies no bound or independence promise. The separate
[sampling-period sweep](records/sweep-screen.csv) also shows why this is
a tradeoff. Short runs with few periods can lose even in a nested loop.
Retest on other microarchitectures before broadening the policy.

## Reverse experiments in the competing compilers

Change only the competing build. These [paired controls](records/assembly-controls.csv) on native use the same answers, harness and timing procedure. A ratio above one means the change took longer.

| Program | Change | Symbol bytes | Time / stock | Faster rounds |
|---|---|---:|---:|---:|
| fibonacci | c no-inline | 789 → 62 | 2.174 | 0/11 |
| ackermann | c no-inline | 571 → 146 | 2.220 | 0/11 |
| fibonacci | rust expanded | 80 → 115 | 0.048 | 11/11 |
| sieve | rust scalar | 784 → 836 | 0.539 | 11/11 |

GCC's -fno-inline reduces recursive body size and leaves call overhead.
It also changes other inlining decisions, so the test does not isolate
one depth. The [manually expanded Rust program](proofs/expanded.rs)
exposes the same common result. This speedup is available to both
languages. Proverb applies it automatically to ordinary source. Rust's
-Cno-vectorize-loops removes six static divide sites and three scatter
sites in the sieve. It affects all loops in that file, whereas Proverb
targets just the nested marking loop. An [earlier control run](records/controls-loaded.csv)
overlapped compiler tests. The sieve time ratio there was 0.910.
The direction repeated and the magnitude varied.

## Additional matched programs

| Program | Native / GCC | Native / Rust | Portable / GCC | Portable / Rust |
|---|---:|---:|---:|---:|
| tiling | 0.139 (11) | 0.069 (11) | 0.120 (11) | 0.072 (11) |
| stride 3 | 1.144 (4) | 0.744 (11) | 1.484 (2) | 1.066 (4) |
| stride 15 | 1.024 (5) | 0.591 (11) | 0.934 (6) | 0.713 (10) |
| stride 255 | 1.084 (2) | 0.480 (11) | 0.844 (8) | 0.547 (11) |
| sweep 120 | 1.030 (4) | 0.831 (9) | 0.858 (8) | 0.793 (9) |
| sweep 500 | 1.069 (5) | 1.056 (4) | 0.939 (7) | 0.844 (7) |
| sweep 4096 | 0.899 (7) | 0.819 (9) | 1.086 (3) | 0.810 (8) |
| sweep 32768 | 1.189 (3) | 0.645 (9) | 1.122 (3) | 0.821 (8) |
| sieve 1024 | 0.996 (6) | 0.649 (10) | 1.007 (5) | 0.893 (10) |
| sieve 4096 | 0.994 (7) | 0.566 (10) | 1.043 (4) | 0.732 (9) |
| sieve 16384 | 0.915 (8) | 0.475 (11) | 1.024 (3) | 0.823 (9) |

The following paired changes compare the same Proverb source with the preceding compiler. Negative values favor this compiler.

| Same source vs 42830c37d | Native time change (wins) | Portable time change (wins) |
|---|---:|---:|
| fibonacci 35 | −97.2% (11) | −98.0% (11) |
| sieve 32768 | −44.3% (10) | +11.4% (2) |
| tiling 39 | −96.4% (11) | −96.7% (11) |
| stride 3 | −9.6% (6) | +1.6% (5) |
| stride 15 | −5.5% (6) | +15.8% (3) |
| stride 255 | +7.5% (3) | −2.9% (6) |
| sweep 120 | −3.0% (6) | −15.3% (6) |
| sweep 500 | +14.4% (1) | +2.0% (4) |
| sweep 4096 | −17.7% (8) | −5.8% (8) |
| sweep 32768 | −40.2% (11) | −1.4% (6) |
| sieve 1024 | −26.5% (10) | −1.6% (7) |
| sieve 4096 | −43.5% (10) | −10.3% (6) |
| sieve 16384 | −50.8% (11) | +1.2% (5) |

The [tiling recurrence](proofs/tiling.prvb) counts arrangements of pieces
of lengths one and three. An independent oracle counts choices of positions
for the long pieces. Rust and C use ordinary addition and Proverb retains
its overflow sentinel. The [stride control](proofs/stride.prvb) marks
one sequence with a runtime period, then sums the array. The
[sweep](proofs/sweep.prvb) marks the union of all periods from 101 up to
the input. Both include initialization and the final reduction.

## What the source experiments tell us

Paired changes compare each variant with the original Proverb program on the new compiler. Negative values favor the variant.

| Program and variant | Native time change (wins) | Portable time change (wins) |
|---|---:|---:|
| ackermann 9, basecase | −99.9% (11) | −99.9% (11) |
| collatz 100000, guard | +0.5% (5) | +31.7% (3) |
| collatz 100000, pairsteps | −18.4% (10) | −11.4% (7) |
| sieve 32768, advance | +13.0% (3) | −6.7% (6) |
| binarysearch 123456789, interval | +6.8% (3) | −16.9% (8) |
| sieve 1024, advance | +15.9% (3) | +10.3% (3) |
| sieve 4096, advance | +19.7% (4) | +18.7% (2) |
| sieve 16384, advance | +32.0% (2) | +27.1% (1) |

* [Base case](proofs/basecase.prvb) uses A(1,n) = n + 2 with a guard
  preserving the sentinel. It removes a recursion tier. Keep it separate
  from the original recurrence in comparisons with other languages.
* [Guard](proofs/guard.prvb) checks x ≤ 1,431,655,764 before 3x+1.
  This rules out overflow in both operations. The count still uses its
  own overflow result. [Paired steps](proofs/pairsteps.prvb) additionally
  exploits the fact that an odd step from x > 1 always lands on an even
  value greater than one. Neither uses memoization.
* [Advance](proofs/advance.prvb) changes just the final marking addition
  to a proved addition. The solver rejects an unassisted proof of the
  variable product i × i, so the starting multiply remains wrapping.
* [Interval](proofs/interval.prvb) maintains the upper bound on right.
  The checked midpoint is in range without an explicit guard. Inspect
  the optimized loop too. LLVM can retain the assumption as a comparison
  in IR without a corresponding machine branch.

## What to try next

1. The original Ackermann still took 2.10× GCC time on native. Study
   guarded specialization of a small constant parameter. The base-case
   experiment took about 3.4 µs against 4.38 ms on native. This changes
   the amount of recursion. Any automatic version needs a proof of the
   recurrence identity, including what happens on overflow.
2. In Collatz, the single guard failed to save time. Pairing an odd
   step with the guaranteed even step saved 18.4% on native. Extend
   the step-count proof separately from the trajectory bound.
3. The scalar hint saved 40.2% at sweep input 32,768 but cost 14.4%
   at 500. Compare estimated trips per inner loop with the vector
   setup cost on a second AVX-512 machine. Restrict eligibility if
   the regression repeats. The standalone control stays unmodified.
4. Retain the original search and sieve sources. The interval version
   helped only on portable and the proved advance frequently lost.
   Investigate the extra unrolling in the 836-byte native advance
   entry against the 503-byte original. The 11.4% portable sieve
   slowdown at 32,768 occurred on identical machine code. Recheck
   small differences on dedicated hardware.

## Compiler cost and verification

[Seven alternating builds](records/assembly-cost.csv) after warmup on cores 2 and 3, in milliseconds. These are native release object builds of the original programs with --timings-json. The [earlier run](records/assembly-cost-loaded.csv) overlapped test work.

| Program | Total | LLVM lowering | LLVM optimization | Object emission |
|---|---:|---:|---:|---:|
| fibonacci | 375.60 → 344.24 | 2.87 → 4.51 | 43.92 → 38.56 | 4.02 → 5.10 |
| sieve | 446.50 → 403.01 | 2.49 → 7.38 | 50.06 → 77.48 | 11.34 → 7.09 |

[Cross-module edit](records/assembly-edits.csv) on the same machine. Every changed program returned 8 after originally returning 42. Dev reused two of three objects on every edit.

| Profile | Clean ms | Edit ms |
|---|---:|---:|
| dev | 288.06 → 295.76 | 241.88 → 239.17 |
| release | 333.58 → 319.38 | 305.44 → 325.20 |

The dev edit median is nearly unchanged. Release edits took about
6.5% longer. Sieve LLVM optimization time also increased, even as its
total fell. Recheck these costs on a quiet dedicated runner. The two
timing passes disagree on the direction of some stage changes.

The [stage log](../log.jsonl) records small single-thread checking at
150.66 → 153.29 ms, erasure at 6.12 → 6.89 ms and backend preparation at
0.19 → 0.29 ms. These stages exclude native lowering. The wall-clock
spread on this machine precludes general compile-time conclusions.

* Both targets passed 126 configurations and their timed checksums.
  [Exhaustive comparisons](proofs/exhaustive.py) cover Fibonacci 0–46,
  tiling 0–40 and sieve 0–32,768 plus two invalid inputs per kernel,
  on both targets with each of LLVM 19 and 23.
* Nine LLVM backend tests and eight selected driver tests passed on
  both LLVM versions. Allowing equal recursive offsets and accepting
  a standalone loop each broke its unit test. Both mutations were
  restored. An execution test reaches overflow inside recursive calls.
* The Lean runtime comparison covered 307 programs including 33 with
  shared generics. Across 2,082 backend runs there were zero disagreements,
  64 skips for non-executable model outcomes and zero policies blocked
  at erasure.

## Reproduce

Use Linux x86-64 with GCC 14.2 and Rust 1.100.1. Proverb and Rust use
LLVM 23.1.5 on an AMD EPYC 9V74. Set PROVERB_LLVM_LIBRARY to the matching
Rust library. Use absolute release driver paths for BEFORE (42830c37d)
and DRIVER (this branch). Run from the repository root. Rebuild between
targets as the suite directory is reused.

```sh
for cpu in native x86-64
do
    python3 perf/runtime/run.py --proverb "$DRIVER" --target-cpu "$cpu" --validate-only
    python3 perf/runtime/proofs/assembly.py "$DRIVER" --before "$BEFORE" \
        --target "$cpu" --suite-build perf/runtime/build --assembly-dir /tmp/linked > "$cpu.csv"
    python3 perf/runtime/proofs/exhaustive.py "$DRIVER" --target "$cpu"
    if [ "$cpu" = native ]
    then
        python3 perf/runtime/proofs/controls.py perf/runtime/build --assembly-dir /tmp/controls > controls.csv
    fi
done
taskset -c 2,3 python3 perf/runtime/proofs/edit.py "$BEFORE" "$DRIVER" > edits.csv
```

The runner uses one warmup followed by eleven shuffled rounds pinned to
CPU 0. Each call cycles over four neighboring inputs. It checks individual
answers and accumulated checksums. The assembly directory contains the
entry and recognized helper symbols from linked binaries. The byte counts
in the timings sum those symbols, excluding padding and library functions.
Recheck the names on other toolchains. The early screens are exploratory,
with seven rounds or nine for the sweep. They used temporary edits to
locally captured release IR and ran on a shared machine.
