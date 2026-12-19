# Proof construction after compact certificates

**Question.** How much work remains after #288, and which optimizations deserve a production implementation?

**Answer.** Start with comparison paths. In a 16-function arithmetic package they nearly halved fill time on their own. There is also a separate benefit from preserving sharing. With the exact same serialized proofs, direct construction plus graph lowering reduced fill from 52.88 to 33.47 ms. Combining all switches brought it to 22.52 ms. A second run on another CPU measured 48.35, 33.18 and 22.13 ms respectively.

This is an experiment against [a64d88d](https://github.com/nikhilgarg28/proverb/commit/a64d88d959f5c76f215f47cd1d8bda3e8a04b8e8). The [patch](experiment.patch) runs only in a disposable checkout. The production implementation is separate. See the [measurements for the shipped algorithms](../../perf/README.md#proof-graphs) for the combined results. The compiler has no dependency on this directory.

## What helped

Medians of 20 paired wall times on the same unfilled program. Recheck is separate, with search disabled. Allocation counts include reallocations during a separate fill pass. The two rightmost time columns show the first run on the package and on a single obligation with 19 strict inequalities.

| Mode | Package allocation requests | Package recheck ms | Package fill ms | 20-variable fill ms |
| --- | ---: | ---: | ---: | ---: |
| 0 · #288 algorithm | 349,988 | 19.88 | 52.88 | 16.57 |
| 1 · Reuse the ID | 349,260 | 19.45 | 48.60 | 17.04 |
| 3 · Build sums with IDs, including reuse | 335,450 | 19.14 | 42.71 | 13.59 |
| 4 · Lower as a graph | 256,580 | 13.99 | 42.59 | 14.52 |
| 7 · Build and lower with IDs | 242,042 | 14.08 | 33.47 | 12.00 |
| 8 · Transitivity, eager | 273,771 | 7.83 | 26.79 | 5.92 |
| 32 · Lazy construction alone | 349,988 | 19.47 | 52.42 | 17.30 |
| 40 · Transitivity, lazy | 235,629 | 7.91 | 25.77 | 6.06 |
| 63 · All switches | 207,759 | 6.82 | 22.52 | 5.02 |

The combined mode won all 20 package pairs in each run. It reduced package store growth from 23,352 to 5,586 nodes. On the 20-variable case it won 19 pairs, then 20 in the repeat (15.82 → 4.86 ms). On the empty input the first run gave 2.44 → 2.49 ms.

**How much survives earlier stages?** A different series starts from source, including parsing, resolution and type checking with standard library sources. On the package the median from typed input through fill fell from 88.22 to 49.69 ms (9 of 10 pairs faster). Counting the front end gave 340.21 → 288.12 ms (7 of 10, about 15% less time). Process startup, file reads, prelude admission, serialization, code generation and linking are excluded. The package deliberately repeats eight proof patterns twice. The front end dominates this measurement and varies considerably on the shared host. This gives no estimate of the proof mix in a typical project.

## Recommendations from the experiment

1. **Use transitivity when the premises already form a path.** For `a < b < c`, use `a + 1 ≤ b`, weaken the second edge to `b ≤ c`, then apply `Nat.le_trans`. This experiment still requires successful numeric elimination with the existing limits. It excludes the negated goal, generated zero bounds and split cases from path search. The eager search constructs every visited prefix. The lazy one keeps predecessor links and emits only the winning path. On the package, 10 goals used a path. The combined mode used no direct sum builder there because paths handled the eligible explicit goals. The wins overlap.

   A production version should reuse the numeric plan on a miss. This prototype can prepare it twice. On `sum`, which needs addition, path-only used 13,405 allocations against 10,993. In the repeat it took 5.71 vs 5.38 ms. Keep a non-path regression case.

2. **Return the checked ID and build combinations in the store.** The prototype handles a single explicit `by linear` hole outside binders. It retains both the candidate and use-site checks. For eligible natural inequalities it keeps leaf normalization as trees, then builds scaling, balanced sums, coefficient expressions, the environment and closing proof with stored IDs. Other forms keep the tree builder. Reuse alone had mixed timings. The builder was more consistent. On the sum case with all switches, the builder ran and the path did not.

3. **Review graph lowering separately.** Lower names to indices using a memo keyed by term ID and binder depth, local to one telescope and call. Reuse kernel-shaped subgraphs through the existing `Kernel::take`. Unsupported Core constructs fall back to ordinary lowering. This reduced package fill allocations by 27% even with the original proof builder. Before shipping a change inside the checking boundary, test context changes, store lineage, name shadowing, malformed terms, depth and memory limits, and randomized agreement against the reference. The local memo and shadow check in this patch are scoped to the experiment.

4. **Compact around integer cuts when there are many.** Mode 16 stops weight propagation at each rounding step. It restates the incoming weighted sum, keeps `Lin.tighten` and uses the result as a named premise. On ten independent `2*x ≤ 5` facts proving a sum bound, all ten cuts remained. The number of restatements fell from 21 to 10 and serialized Core shrank by 77,083 bytes. Fresh elaboration plus fill took 79.04 → 72.75 ms, faster in just 5 of 10 pairs. Recheck took 18.23 → 13.86 ms. All switches together gave 60.89 ms for elaboration plus fill (9 of 10). The four-cut case had a slower combined recheck (8.39 → 9.12 ms).

5. **Defer selected proof construction.** Alongside path predecessors, mode 32 marks reachable canonical rows and delays forward applications until a derived fact is used. On `lazy`, an implication provides the first link in an order proof amid 20 unused implications. It saved 5,842 serialized bytes and reduced store growth from 867 to 614 nodes, but fill moved only from 7.65 to 7.38 ms. The `forward` control closes by ordinary modus ponens before this optimization. These results favor local changes over a general proof-plan language.

## Checks and measurement

- Rust 1.100.1 release build, shared Linux x86-64, AMD EPYC 9V74, four-CPU quota. One worker per process, pinned to one logical CPU. Some fresh series ran concurrently on different CPUs. The repeat used a different logical CPU from the first fixed series. Mode 0 runs the baseline algorithm in the instrumented binary. Eleven overlapping baseline exports matched the saved #288 programs byte for byte.
- [Inputs](inputs.py) include programs from [the #288 measurements](../../perf/compact-certificates.json). [Raw samples](samples/) retain timings in nanoseconds. In each series pass 0 warms up, pass 1 profiles allocations and stages, and the timed passes rotate and reverse mode order in pairs. Compare medians of per-run sums. Small differences are noisy. Switches are bit flags, so a mode can select several. Hit counts show which branches actually ran.
- The fresh series contains 18 successful inputs across 129 input/mode combinations. Its first pass compares graph lowering with tree lowering where the graph path succeeds. Modes 1, 3, 4 and 7 must have identical serialized Core to mode 0 wherever measured. The first output per mode is hashed and rechecked with the switches off. Every successful run is checked again without proof search. The fixed series uses a fresh store overlay per fill and excludes elaboration. The separate profile timers cover selected certificate construction, tree interning, lowering misses and kernel checks. They are partial, can overlap, and do not partition total time.
- Seven invalid inputs each produced the same rejection as mode 0 in all ten modes, including a cycle, a strict bound from a weak premise, an over-limit chain, missing evidence and impossible rounded bounds. Lean 4.36.0 independently accepted all 29 distinct audited programs. Both Lean and the unmodified Rust checker rejected [mutations](mutate.py) of a transitivity argument and a rounding divisor. These checks cover the measured cases and do not establish soundness of a new kernel implementation.

## Reproduce

From the repository root, select an available CPU on Linux. The runner clones locally into a fresh temporary directory, checks out the pinned revision, applies the patch and leaves the working copy and raw data for inspection. It runs the series serially. Set `LEAN_CHECK=1` for the optional offline Lean replay.

```sh
CPU=2 spikes/proof-graphs/reproduce.sh
```

To summarize the committed results with Python 3, without building the compiler, run the following commands.

```sh
cd spikes/proof-graphs
python3 report.py samples fixed
python3 report.py samples repeat
python3 report.py samples fresh
```
