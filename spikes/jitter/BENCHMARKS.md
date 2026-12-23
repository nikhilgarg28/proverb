# Jitter image experiments

## Test suite latency

Each number is median wall time in milliseconds for **300 isolated cases with four slots**. The three modes ran in all six orders for each scenario. That is 108 fresh process launches and 32,400 checked test results. Every launch creates a new template. The clock covers executable startup, artifact acquisition, linking, fork, execution, queue drain, output and teardown. Optional timing probes were disabled. The Linux x86-64 host had a four-CPU quota, LLVM 19 and a release build. The machine had variable scheduling load. Compare the broad patterns and link counts. Small gaps and comparisons between separately timed cache conditions are especially noisy.

| Cache at startup | Workload | Pure lazy | Promote every body | Prelink all |
|---|---|---:|---:|---:|
| Empty memory | 4 shared bodies out of 6 | 707 | 338 | 282 |
| Empty memory | 4 shared bodies out of 306 | 519 | 224 | 1,251 |
| Empty memory | 300 distinct one-use bodies | 494 | 552 | 926 |
| Populated disk | 4 shared bodies out of 6 | 676 | 343 | 292 |
| Populated disk | 4 shared bodies out of 306 | 751 | 385 | 1,023 |
| Populated disk | 300 distinct one-use bodies | 560 | 959 | 985 |

The populated disk trials ran a separate warm-only process before timing. All timed warm trials had zero compiler emissions. They still pay for disk record validation, linking and the new template. The prelink implementation requests bodies serially. Faults from independent children can overlap compiler work. These results compare the current implementations, including that difference.

The shared cases compute the same result through four functions. The sparse case adds 300 unused declarations. The distinct case uses 300 different named functions with the same arithmetic and no shared callees. The benchmark checks every answer, emission counts, private links and parent links. A private link is one successful body materialization in a child. A function called twice in that child counts once.

| Empty memory | Lazy private links | Promotion private links (median) | Promoted bodies | Prelinked bodies |
|---|---:|---:|---:|---:|
| Small shared | 1,200 | 18 | 4 | 6 |
| Sparse | 1,200 | 17 | 4 | 306 |
| Distinct | 300 | 300 | 300 | 300 |

Promotion avoided about 98% of private links on both shared workloads. The first few children can all fault before the template catches up. Promoting one-use entries duplicates work. A future policy could retain eager promotion for known common helpers and delay promoting a test-specific entry until it recurs across cases. This build promotes every successful first-use body by default.

## Multiple revisions and shared code

Eight live templates each executed a 64-function chain with only the leaf changed between revisions. There were 71 native emissions for 512 parent links. All eight gave their own expected answer again without private linking. Linux smaps_rollup measured the template processes alone after child exit. PSS apportions shared pages across their mappings. Private memory includes more than just generated code.

| Templates | Total PSS (MiB) | Total private (MiB) |
|---:|---:|---:|
| 1 | 19.4 | 10.2 |
| 2 | 30.5 | 16.0 |
| 4 | 49.3 | 32.1 |
| 8 | 82.9 | 63.9 |

A separate experiment linked one actual cached PIC object and a local call gate into a shared library. Eight fresh processes used eight different load addresses and eight private callee bindings. The same input returned 42 through 49. Each mapping reported one shared executable page (4 KiB), with no private executable bytes in that mapping. This proves page sharing and per-process binding for this object. It does not measure savings for a whole program. The library loader and private mappings still have costs.

## Reproduction

```sh
cargo build --release --locked --bin jitter --example images
python3 examples/bench.py >cold.json
python3 examples/bench.py --warm >warm.json
target/release/examples/images >images.json
python3 examples/shared_text.py >shared.json
```

See `measurements.json` for the raw trial times, link counts, compiler emissions, template memory and shared text experiment.
