# Window loops, data-dependent branches and frontend latency

Compared with [ba4ab4b64](https://github.com/nikhilgarg28/proverb/commit/ba4ab4b64f6faa58048e908c2c83c41e3103b4af),
the baseline x86-64 compiler improved several programs that generate their
input with a recurrence. The win is in filling the array. The filters
themselves still need work. **No native benchmark changed instructions.**
The largest frontend improvement came from finding proofs of array bounds
sooner. Search has a promising source-level alternative.

| Target | Clear lead over both | Within 5% of both or faster | New programs, clear / within | New holdouts, clear / within |
|---|---:|---:|---:|---:|
| Native | 6/34 | 17/34 | 0 / 4 of 12 | 0 / 3 of 6 |
| x86-64 | 12/34 | 23/34 | 4 / 8 of 12 | 2 / 3 of 6 |

[All samples](records/stream23.csv) · [21-round repeat](records/stream-repeat.csv)
· [Search alternatives](records/stream-search.csv) · [Source triples](broad/)
· [Scoring script](proofs/score.py) · [Previous 22 programs](BROAD.md)

The 12 additions are nonrecursive. Six were used to investigate the
patterns. Six were reserved to test transfer to other widths, constants,
array lengths, queries and distributions. The in-place partition was
added last, after the compiler changes. Four new programs run at three
distributions each. The 34 programs thus give 46 scored inputs per target.
The separate sweep and all alternative implementations are excluded.

For each input take the median of 11 **paired** ratios of time per call.
A clear lead requires a ratio at most 0.95 and at least eight faster rounds
against each of Rust and GCC, on **every** input. The second column of
results counts ratios at most 1.05, including leads. Timing alternates in
seeded random order on one pinned CPU after calibration and a discarded
round. Each call batch cycles over four adjacent seeds and verifies the
results before and after timing. Independent Python answers also cover
edge cases including zero and the largest u32.

Both targets ran on the same shared AMD EPYC 9V74 VM. Rust 1.100.1 and
Proverb used LLVM 23.1.5. C used GCC 14.2. The VM exposed no CPU hardware
performance counters. Other compilation and test jobs overlapped parts of
the run. Even identical binaries sometimes differed substantially. Native
grid appeared 69% slower against its identical control. Treat close
placements as provisional. Static instruction counts below come from
the linked `bench` function and do not measure dynamic execution.

## 1. Windows and input generation

In portable blur, smooth and peaks, the old compiler emitted two scalar
multiplies per fill iteration, Rust four and GCC one. Native Proverb already
emitted eight and Rust sixteen. A [seven-round pilot](records/stream-pilot.csv)
varied the unroll request on the first backedge (gen4, gen16, gen32)
separately from the last loop's vector width (w8), interleaving (i1)
and unrolling (u1 disables it, u4 requests four). These were temporary
metadata edits to the unoptimized LLVM IR, recompiled at O3. The pilot
compared against the unmodified IR and used the same batch size for
each variant within a case. Its timings are exploratory.

Requesting sixteen iterations reduced portable smooth time by 30% and
peaks by 36% in that pilot. Native smooth took 20% longer. A four-way
unroll request on the reduction helped edges in only four of seven
native rounds. Forcing the input loop on that unrelated ramp generator
expanded its native object from 3,544 to 8,184 bytes. Leave the reduction
and native policies alone.

In release builds for baseline x86-64, the compiler now asks LLVM to
unroll small straight-line fills with a wrapping constant multiply and
add, an optional shift, one indexed store into a large fixed array and
a matching unit increment. This is a cost hint. LLVM decides whether to
unroll and simplify the dependent recurrence. All original checks,
initialization, calls and memory operations go through the usual lowering.

Only seven of the 34 portable programs changed linked instructions.
The table compares the same source under both compilers. Ratios below
one favor the new compiler. Sizes count bytes from entry through the
last return, excluding trailing padding and callees.

| x86-64 program | Entry bytes before → after | First run / previous | Repeat / previous (wins) | Repeat / Rust | Repeat / GCC |
|---|---:|---:|---:|---:|---:|
| blur, five taps | 516 → 820 | 0.896 | 0.705 (19/21) | 0.835 | 0.596 |
| smooth, three taps | 356 → 676 | 0.810 | 0.682 (21/21) | 0.859 | 0.549 |
| peaks, three-way comparison | 406 → 710 | 0.626 | 0.703 (20/21) | 0.403 | 0.529 |
| buckets, three thresholds | 480 → 768 | 0.667 | 0.881 (14/21) | 0.982 | 0.569 |
| crossings, adjacent signs | 434 → 754 | 0.673 | 0.713 (19/21) | 0.654 | 0.517 |
| deviations, different multiplier and shift | 474 → 762 | 0.866 | 0.912 (17/21) | 0.976 | 0.537 |
| quicksort, 512 elements | 226 → 528 | 0.912 | 0.954 (12/21) | 1.029 | 1.072 |

Crossings and deviations were held out. The latter's narrow lead over
Rust disappeared on repeat. Quicksort has the weakest return on code
size. Test smaller trip counts and size budgets before broadening this
policy. The array size threshold is a heuristic. It gives no guarantee about trip count.

**The remaining stencil gap.** Edges and wide generate samples from
index arithmetic. Diffusion does sixteen stencil sweeps, amortizing
setup. None received the fill hint. On native, seven-tap wide took 1.20×
Rust and 1.25× GCC. Its entry contains 138 vector integer additions
versus 63 and 21. In diffusion the entry spans 15,694 bytes against
18,877 and 843 respectively. Proverb took 1.03× Rust and 1.19× GCC.
Both LLVM builds still zero buffers that GCC can sometimes avoid.
Next isolate repeated overlapping loads and outer-loop expansion on
runtime-sized rows. Before removing initialization, require an actual
proof of complete writes before any read or escape, including on exits.

## 2. Branches and query distributions

The regular Proverb and C versions use half-open intervals. Rust uses
`slice::partition_point`. The lower and upper bounds use different
predicates and tables of 4,096 and 2,048 words respectively. For lower
bound, the native entries have 76, 6 and 6 static jumps for Proverb,
Rust and GCC. Rust uses eleven conditional moves. Proverb uses none.

In the pilot, attaching `!unpredictable` to the final comparison (cmp)
reduced the native lower bound to 24 jumps and introduced 32 conditional
moves. Marking every branch (all) produced the same native code. The
comparison-only variant took 0.45× the original time on random keys and
2.66× on repeated keys. A proof of bounds says nothing about prediction.
The compiler leaves this hint off.

[Source controls](proofs/streaming.py) instead use a fixed number of
halving steps for a power-of-two array. The `fixed` version conditionally
assigns the new position. `reuse` remembers the preceding result for equal
keys. `step` selects an offset of either half the interval or zero, then
adds it to the position. All versions preserve bounds guards and use
the same public input and output. Each was checked against Python
bisect, including insertion past the end. The guards cannot fire in
the lifting loop because the sum of the successive offsets is at most
the array length minus one.

The following [15-round comparison](records/stream-search.csv) gives
step time divided by each alternative. Each cell lists **random /
ascending / repeated**. A repeated stream has one key per call, allowing
LLVM to hoist the result. Its speedup measures elimination of repeated
work. It cannot predict performance for merely similar keys.

| Target, query | Original Proverb | Rust | GCC | Fixed |
|---|---|---|---|---|
| Native lower | 0.344 / 0.222 / 0.007 | 1.294 / 0.597 / 0.004 | 0.326 / 0.231 / 0.006 | 0.482 / 0.974 / 0.915 |
| Native upper | 0.224 / 0.254 / 0.004 | 1.308 / 0.664 / 0.006 | 0.277 / 0.248 / 0.006 | 0.779 / 0.938 / 0.820 |
| x86-64 lower | 0.366 / 0.555 / 0.018 | 1.383 / 1.786 / 0.012 | 0.339 / 0.410 / 0.015 | 0.491 / 2.027 / 0.959 |
| x86-64 upper | 0.273 / 0.538 / 0.011 | 1.311 / 1.251 / 0.014 | 0.270 / 0.446 / 0.015 | 0.453 / 2.094 / 0.998 |

The step version has seven jumps on each target but grows the native
lower bound from 1,740 to 4,951 bytes. Rust uses 993 bytes and wins on
random keys. The next experiment should be a library partition point
over arbitrary lengths including empty, odd and non-power-of-two tables,
with partially repeated keys and duplicates in the table. Keep the
direct interval program as a separate comparison.

Two other holdouts test different kinds of branches. Native partition
takes 1.12×, 1.08× and 1.10× Rust on random, sorted and 75% pivot inputs.
It beats GCC on all three medians. Inspect the running output index and
guard before trying branchless stores. In longest-run tracking (segments),
both LLVM compilers generate 20 conditional moves. GCC has one and takes
about four times as long on balanced flags. Try hardware branch and cache
counters on a dedicated machine before generalizing from this result.

## 3. Frontend and edit latency

A profile of blur showed expensive automatic search on strict bounds
such as `i + 3 < len`. After written proofs and directly available
comparisons, the elaborator now tries its existing linear prover first
for a strict natural bound on a sum. The kernel checks the proof.
An unsuccessful attempt falls through to the normal search. Explicit
proof procedures retain their meaning. The one-worker results below
isolate this change from library overlap.

One-shot source compilation with multiple workers can also start
reading an installed standard library while resolving source. The
reader uses the existing validated loader and shared process cache.
Only the ordinary load can install a missing library. Preload work
overlaps wall time and is reported separately. The new regression
tests check a parse error with a missing library, worker selection,
and both sides of a window's bounds proof.

[Fresh check samples](records/stream-checks.csv) give separate medians
in milliseconds across five alternating pairs after one warmup pair per
configuration. They include process startup with a warm on-disk library.
The last column isolates the proof-checking stage with a single worker.
The two-worker comparison includes both changes.

| Program | 1 worker, before → after | 2 workers, before → after | 1 worker, chapter13-check |
|---|---:|---:|---:|
| identity | 239 → 269 | 253 → 171 | 5 → 12 |
| lookup | 515 → 387 | 1,145 → 388 | 268 → 148 |
| segments | 352 → 266 | 440 → 255 | 76 → 12 |
| smooth | 848 → 564 | 1,007 → 641 | 584 → 177 |
| blur | 2,111 → 763 | 2,160 → 718 | 1,673 → 518 |
| wide | 7,670 → 3,085 | 8,453 → 2,916 | 7,441 → 2,742 |

Each nontrivial program improved in all five one-worker pairs. Identity
has no calculated index. Its one-worker result moved in the wrong
direction and its two-worker result traded CPU time for latency.
Median two-worker library wait fell from 102 to 6 ms for identity while
process CPU rose from 250 to 266 ms. Measure memory use and wasted work
on early failures before applying preload to more commands.

[Cross-module builds](records/stream-edits.csv) changed a callee from
addition to subtraction, checking exits 42 and 8. Across seven pairs,
the median paired total-time ratios were 0.89 and 0.89 for development
clean and edit builds, 1.03 and 0.86 for release. Release edits won only
four pairs. LLVM verification including startup took about 6 ms and
optimization took 3–4 ms on the release edit. Even a small source
check alone costs much more.

[Live tests](records/stream-live.csv) timed a first request, an edit to
a function and its test, and an unchanged request in each of seven
fresh sessions after warmup. New medians were 418, 99 and 45 ms.
The live path already retains its library and does not use preload.
The edit won four pairs. No reliable incremental speedup follows from
that sample. A separate run with `--verify-incremental` checked these
revisions against fresh compilation. Time remaining on wide warrants
profiling the cost of the linear certificates themselves.

The separate `bench-run --only small` synthetic control recorded in
[the compile log](../log.jsonl) went from 173 to 186 ms with one worker
and 116 to 174 ms at the default count. This is one noisy sample per
configuration under differing load, on a Core workload that bypasses
the new automatic source search and preload. Three further runs of
the new compiler measured 155, 160 and 173 ms with one worker and 145,
203 and 134 ms at the default count. Repeat on a dedicated host and
check the instruction-count gate before drawing a conclusion.

## Reproduction

Build release drivers from ba4ab4b64 and this revision in separate
directories. Give each its own writable sysroot, either beside its
executable or by wrapping each binary to set `PROVERB_SYSROOT` before
exec. Warm both with a check of the same source. Select the same LLVM
23 shared library with `PROVERB_LLVM_LIBRARY`. Run from the repository
root on Linux, adjusting CPU IDs to suit the machine.

```sh
P=perf/runtime/proofs
python3 "$P/loop_trials.py" "$NEW" > pilot.csv
for target in native x86-64; do
  python3 "$P/broad.py" "$NEW" --target "$target" --before "$OLD" \
    --experiments --assembly-dir asm > "$target.csv"
  python3 "$P/score.py" "$target.csv"
  python3 "$P/broad.py" "$NEW" --target "$target" --only lookup ceiling \
    --experiments --rounds 15 --cpu 2 > "search-$target.csv"
  python3 "$P/score.py" "search-$target.csv" --candidate step
done
python3 "$P/broad.py" "$NEW" --before "$OLD" --target x86-64 --rounds 21 \
  --only blur quicksort smooth peaks buckets crossings deviations > repeat.csv
python3 "$P/score.py" repeat.csv
taskset -c 2,3 python3 "$P/frontend.py" "$OLD" "$NEW" --rounds 5 > checks.csv
taskset -c 2,3 python3 "$P/edit.py" "$OLD" "$NEW" > edits.csv
taskset -c 1,4 python3 "$P/live.py" "$OLD" "$NEW" > live.csv
taskset -c 4 python3 "$P/live.py" "$OLD" "$NEW" --verify --rounds 1
```

The optional [pilot runner](proofs/loop_trials.py) builds a standalone
adapter using Cargo's locked dependencies and the backend's LLVM bridge.
It locates the entry implementation through the public thunk and applies
metadata in a temporary copy of the emitted development IR. It checks all
variants against the Python answers. The regular driver exposes no extra
IR input mode.

The recorded portable partition was run separately with `--only partition`.
The step variant was added after the main run and appears only in the
separate search file. For disassembly, compare the section from
`<bench>:` to the next blank line in the matching assembly files.
Compare the full disassemblies of both Proverb builds after skipping the
first three lines containing temporary filenames. The CSV stores each
build relative to Proverb. The scoring script recomputes paired ratios
from seconds and call counts with the selected candidate as numerator.
