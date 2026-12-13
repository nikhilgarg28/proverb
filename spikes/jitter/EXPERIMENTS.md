# Reading and reproducing the Jitter experiments

These are local measurements at different points in development. Each study answers a different question. The historical timings are preserved so changes to the fixtures do not silently rewrite the conclusions. Run commands from this directory unless a study specifies its own directory. Open the standalone HTML reports locally after cloning.

## From Proverb to a standalone engine

| Question | Evidence | Finding |
| --- | --- | --- |
| Can a compiled caller survive an edit or switch execution tiers? | [Cranelift tier study](studies/tiers/README.md) · [Output](studies/tiers/observations.txt) | One caller served two versions of a callee, both interpreted and native. Jitter currently goes directly to native code. |
| Can the actual Proverb frontend feed lazy native code generation? | [Original Proverb JIT](studies/proverb-jit/README.md) · [Output](studies/proverb-jit/results.txt) | The edited function recompiled once. The caller survived and reverting reused the previous code. The prototype imports private compiler modules at a pinned revision. |
| How much does it cost to read erased IR from a mapping? | [Mapped IR study](studies/mapped-ir/README.md) · [Raw timings](studies/mapped-ir/samples.csv) | A direct scan took 0.49 ms for 1,000 loop and recursion functions. Rebuilding the owned IR took 2.18 ms. |
| Can we use the same object under AOT and ORC? | [Object comparison](studies/orc/README.md) · [Output](studies/orc/results.txt) | The 15 comparisons agree, including the expected overflow termination. |
| What changes in machine code when calls use gates? | [Dispatch study](studies/dispatch/README.md) · [Output](studies/dispatch/results.txt) | After accounting for relocations the fixture's original bodies agree. Differences in linker relaxation matter. |
| Can a process share executable pages without fork? | [Shared text fixture](examples/shared_text.py) · [Measurements](BENCHMARKS.md) | An ELF shared library allowed private bindings at distinct addresses. The current test engine uses fork. |
| Where does a real Proverb edit spend time? | [Pipeline study](studies/pipeline/report.md) · [Reproduction](studies/pipeline/reproduction.md) · [Summaries](studies/pipeline/summary.txt) | Checking and reconstructing frontend state dominated the focused edit. The study used the combined tree of PRs 209–221. It ran the existing driver without Jitter. |

The small [admission probe](examples/proverb_test_probe.py) independently checks discovery, filtered tests and rejection of an invalid unselected test. Run it against a matching Proverb CLI. See the [earlier log](Proverb-Test-Probe.log) and [step 13 log](studies/pipeline/admission.log).

## Jitter workloads

| Workload | Interpretation | Data |
| --- | --- | --- |
| [300 isolated cases](BENCHMARKS.md) | Compare lazy linking, parent promotion and full prelinking under varied overlap. Prelinking can win on small hot programs. Promotion can waste work when functions are only used once. | [Raw samples](measurements.json) |
| [Original edit comparison](EDIT-LATENCY.md) | A generated Rust workload with a known edited leaf, compared with an optimistic incremental AOT driver, plus separate real Cargo baselines. | [Report](Jitter-Edit-Latency.html) · [JSON](Jitter-Edit-Latency.json) |
| On-demand symbol registration | Compare registering all symbols up front with creating only referenced gates. | [Report](Jitter-Registration.html) · [JSON](Jitter-Registration.json) |
| Compiler-owned revisions | Combine a sparse edit overlay, a preinitialized worker and host import checks. | [Report](Jitter-Revisions.html) · [JSON](Jitter-Revisions.json) · [Images](Jitter-Revisions-Images.json) |
| Resident service versus restart | Measure the extra work of a fresh host against the same file cache. The second study also tries point lookups instead of reading a full manifest. | [Restart](traces/restart.json) · [Sparse reads](traces/Jitter-Disk-Comparison.json) |
| [Disk-first invocation](STORAGE.md) | Measure fresh commands and compare batched LMDB with the loose-file implementation. The initial import is separate. | [Trials and replay traces](Jitter-LMDB.json) |

Jitter's Rust adapter uses independently compilable, trusted functions with a fixed ABI. It does not discover which file changed or integrate with arbitrary Cargo crates. A test can begin quickly and then stall on its first call. Compare entry, reaching the edited code and completion.

### Reproduction shortcuts

Use Linux x86-64, Rust, LLVM 19, a C toolchain, Python 3.12+ and the default Cargo target directory. Use private temporary caches and trusted inputs. The [edit benchmark](examples/edit_latency/README.md) also needs Wild and LLD. The output files below are local observations.

```sh
cargo build --release --locked --bins --examples
python3 examples/watch_check.py
python3 examples/compare_restart.py
python3 examples/compare_disk.py
python3 examples/disk_first/bench.py --trials 32 --output /tmp/jitter-disk.json
target/release/examples/replay Jitter-LMDB.json
```

### Previous engines

The first three commits of the spike preserve the older Rust engines so the comparative trials can be repeated. Use a separate checkout or extract each revision to a fresh directory. Each worker and its host must come from the same build. If a clone lacks the commits after a squash, fetch the head of the original pull request first.

| Revision | Behavior |
| --- | --- |
| `3b69e9df17d7f7250cbeb22f94ff81c871161393` | Initial edit benchmark with eager registration |
| `eef96dca01d23722e6f0f2d8decde03e1092a3c7` | Lazy registration, used as the previous build in the revisions comparison |
| `5559daba42804a7d342d46a4e9ebd64363a601d9` | Compiler-owned revisions and warm workers, before the disk store changes |

```sh
OLD=$(mktemp -d)
git archive eef96dca01d23722e6f0f2d8decde03e1092a3c7:spikes/jitter | tar -x -C "$OLD"
(cd "$OLD" && cargo build --release --locked --bin jitter --example edit_latency)
```

For the registration comparison, use the initial build as the baseline and the registration build as the runner. For the revisions comparison, use the registration build as the baseline and the revisions build as the runner. The branch tip also supports the revisions comparison.

### Additional traces

- [Initial suite comparison](traces/Jitter-Suite-Benchmark.json), [suite timings](traces/Jitter-Suite-Trace.json) and [promotion trace](traces/Jitter-Promotion-Trace.json).
- [Image measurements](measurements.json) and [per-function waits](traces/Jitter-Timings.json).
- [Memcheck log](traces/Jitter-Memcheck.txt) and its [stress input](traces/stress.jit). Paths and process IDs in logs describe the original machine. The log predates the latest runtime changes.
