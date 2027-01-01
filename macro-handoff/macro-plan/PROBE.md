# Existing derive as a restart control

[Plan](README.md) · [Probe](edit_probe.py) · [Raw CSV](edits.csv) · [Summary and paired deltas](edits.txt)

**This experiment tests a risk on today's compiler.** It uses the existing `#[derive(Copy)]` marker. Full user macros, their evaluation and their effects on latency remain unmeasured.

I built the stock Jitter-enabled release driver at `6537054edd02f3ee24aafc2a2aa07c27743e68f9` with Rust 1.101.0 and prepared the matching sysroot. The build finished with an existing unused-field warning in the eraser. This run used Linux x86-64, Xeon Platinum 8573C, two jobs, the default Gravel engine and a shared host. Driver SHA-256 was `d746f48538676df8821b38e3197c15362693b8acbc60ad338035cd3e9592457d`.

[The harness](https://github.com/nikhilgarg28/proverb/blob/6537054edd02f3ee24aafc2a2aa07c27743e68f9/perf/session.py#L463-L511) alternates which fixture runs first. A plain public `Marker` struct sits beside the edited function. The variant replaces 15 spaces with `#[derive(Copy)]` on that unrelated struct. The same driver runs both versions in separate equal-length project paths, each with its own KV directory. In each revision a fixed-width integer changes in one leaf. The guest reports the expected value to the harness, which also verifies that a requested Jitter run used Jitter. The harness deliberately uses a test result carrying the integer. An unexpected success, result, revision or runner fails the probe.

Each cell excludes the initial request. Times are median / nearest-rank p95 milliseconds to the result over 20 paired edits. Visits count the production / test target's `resident-bodies.visited` for each edit, in that order. Timing is sensitive to machine load. The deterministic work difference is the important signal.

| Functions | Process | Runner | Plain ms | With Copy ms | Plain visits | With Copy visits |
|---:|---|---|---:|---:|---:|---:|
| 100 | live | aot | 63.4 / 96.7 | 63.7 / 166.0 | 1/1 | 1/1 |
| 100 | live | jitter | 8.9 / 19.2 | 7.4 / 14.4 | 1/1 | 1/1 |
| 100 | restart | aot | 291.7 / 369.2 | 397.0 / 579.9 | 2/5 | 100/102 |
| 100 | restart | jitter | 294.3 / 382.1 | 381.6 / 582.1 | 2/5 | 100/102 |
| 1024 | live | aot | 85.0 / 130.2 | 88.8 / 137.6 | 1/1 | 1/1 |
| 1024 | live | jitter | 13.7 / 22.4 | 15.9 / 25.8 | 1/1 | 1/1 |
| 1024 | restart | aot | 311.0 / 578.3 | 681.6 / 1110.3 | 2/5 | 1024/1026 |
| 1024 | restart | jitter | 244.8 / 574.1 | 701.7 / 1022.4 | 2/5 | 1024/1026 |

## What the counters show

For **every one of the 20 warm Jitter restarts at 1,024 functions**, the plain project restored 3/4 checked components and recomputed 1/4 bodies. With the unrelated derive there was no checked-component restoration stage and 1,023/1,025 bodies were recomputed. Jitter emitted one object and reused eight from the store in **both** versions. The median paired time difference was +455.6 ms. AOT showed the same body counts, with a median paired difference of +360.3 ms. Subtracting separate medians need not give the paired difference.

In the **live** process, both variants visited one body per target on each edit, at both sizes. Live Jitter medians moved in opposite directions at the two sizes. This shared-host control does not establish a small constant overhead or a general timing ratio. It demonstrates a repeatable difference in the amount of frontend work after restart. The comparison changes the source, so it does not isolate the time spent inside any single stage.

[The restart eligibility check](https://github.com/nikhilgarg28/proverb/blob/6537054edd02f3ee24aafc2a2aa07c27743e68f9/compiler/crates/driver/src/restart.rs#L12-L41) rejects a whole library with a non-test attribute, derive arguments or a bang expression. That is consistent with the missing restoration stage. Keeping JIT object hits high by itself would miss this regression.

## How this changes the plan

Keep the plain project and existing derive as controls. For milestone 03, add a third version with a fixed macro in an unrelated function. Require sparse visits for live and restarted edits, zero re-expansion on an unrelated change and identical results to a fresh compile. Repeat after generating declarations, changing a helper and deleting a generated name. Validate the new dependencies before widening restart eligibility. An existing restriction in main is useful for detecting a failed test harness, even when a separate effort fixes it later.

[Reproduction instructions](PERFORMANCE.md#reproduction-and-gates) use the release driver and the repository's own session harness. The CSV includes 16 initial requests and 320 subsequent requests. A dash means no such counter was reported.

