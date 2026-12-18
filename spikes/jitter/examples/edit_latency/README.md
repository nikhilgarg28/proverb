# Time from a saved edit to test execution

This experiment runs trusted synthetic Rust through Jitter and a minimal incremental AOT driver. It also times real incremental Cargo invocations for two crates. The optional comparison interleaves a previous Jitter build.

## Reproduce

Use Linux x86-64, the normal Jitter build requirements (including the LLVM 19 runtime), Rust with the bundled LLD, GCC, GNU binutils, Wild and Python 3.12+. The measured run used rustc 1.100.1 (LLVM 23.1.5), GCC 14.2, LLD 23.1.5 and [Wild 0.11.0](https://github.com/wild-linker/wild/releases/tag/0.11.0). Use the path to the real Wild executable. Run these commands at the crate root with a fresh scratch directory. Generated sources, targets and cache records stay there. Do not point it at an existing project.

```sh
cargo build --locked --release --bin jitter --example edit_latency
d=$(mktemp -d)
export WILD=/path/to/wild
python3 examples/edit_latency/bench.py --wild "$WILD" --work "$d/full" --output "$d/10k.json"
for n in 1 30; do
  python3 examples/edit_latency/bench.py --wild "$WILD" --only-matched \
    --work "$d/scale$n" --size "$((n*1000))" --trials 12 --output "$d/$n"k.json
done
python3 examples/edit_latency/render.py "$d" "$d/1k.json" "$d/10k.json" "$d/30k.json"
```

The main run downloads and verifies the published regex-automata 0.4.13 crate, then fetches its locked dependencies outside the timer. Pass `--archive` for a local copy of the crate. Timed Cargo builds are offline. The isolated guest is trusted native code. Use only benchmark-generated input.

## Compare with the previous release build

Build the [registration baseline](../../EXPERIMENTS.md#previous-engines) in its own directory using the same cargo build command. Set OLD to its crate root. Each executable must be paired with its own worker. With WILD and a fresh scratch directory d set as above, run the following from the current crate root.

```sh
for n in 10 1 30; do
  trials=12
  if test "$n" = 10; then trials=24; fi
  python3 examples/edit_latency/bench.py --wild "$WILD" --baseline "$OLD" --only-matched \
    --work "$d/run$n" --size "$((n*1000))" --trials "$trials" --tag 800000 --output "$d/$n"k.json
done
python3 examples/edit_latency/render.py "$d" "$d/1k.json" "$d/10k.json" "$d/30k.json"
```

This writes Jitter-Revisions.html and Jitter-Revisions.json. The previous host uses a separate cache and the same fixture. The comparison rotates six modes. Both Jitter versions register symbols lazily. The previous version rehashes the entire program and starts a new ORC worker per edit. The current version uses an immutable compiler view, a prewarmed factory and host-side import checks. The raw factory_ns field records the initial blank worker startup outside the edit timer.

## Matched paths

- The fixture contains an entry function, 16 helpers, a changing leaf and many independently callable arithmetic functions. The test takes a known path of 18 bodies. Each edit changes the constant in the leaf, including the revision ID it reports. Every trial checks the computed result and three markers. The 10,000-function Cargo equivalent occupies 129,889 lines, mostly repetitive generated arithmetic. It has no procedural macros, generics or complex type relationships.
- Each edited Rust body is its own small `no_std` compilation unit with a fixed unary C ABI and no cross-function inlining. The adapter hands source to an external rustc on each miss. There is no separate reusable Rust IR in this experiment. Both matched paths run the same rustc executable at O0 with the same flags and read the leaf after save. During setup the driver checks that the two ways of producing its object yield exactly the same bytes.
- Jitter keeps a resident service, indexed unchanged source, a disk-backed store with a hot memory tier and two image slots. Each new revision combines the constant base digest with a new leaf and its own digest, then forks a fresh template from the blank factory. It forks for the test and promotes on each successful first use. No timed edit reuses an old image. On-demand mode waits to compile the leaf until it is called. Prefetch mode starts the known edited function after building the snapshot and overlaps that work with template preparation. Both enforce one new native emission per edit. The changed function's object is written through to disk. The unchanged hot objects are generally served from memory.
- The optimistic incremental AOT driver knows exactly which function changed. It reuses the 17 unchanged hot-path objects seeded by Jitter, a small assembly gate table, a C test launcher and one aggregate object for the remaining Rust functions. It runs rustc only for the leaf, then GCC invokes Wild or LLD with section GC and produces a fresh PIE. A runtime dispatch table retains all the cold functions. The driver checks symbol counts with nm and verifies linker identification with readelf. This path gives a strong lower-cost baseline for a language with perfect function-level invalidation. It omits normal crate-wide checking and build planning.
- The Cargo synthetic test instead builds a normal Rust crate with direct Rust calls, split into modules of 125 cold functions and a table kept live through black_box. The leaf is in an included source file. This path pays for Cargo, rustc incremental queries and libtest. It is a separate comparison. The tiny adapter cannot load arbitrary Rust crate objects or run Cargo's tests itself.
- The real crate baseline modifies one existing function, meta::Regex::new, in a private copy of regex-automata. The edit changes an emitted revision ID while preserving matching behavior. The existing meta::regex::tests::regression_suffix_literal_count test retains its actual assertion. This measures compilation of a local edit on a real codebase without intentionally breaking the test. Each Cargo configuration has its own warmed target directory, CARGO_INCREMENTAL=1, CARGO_PROFILE_TEST_DEBUG=0 and four build jobs. The driver checks that Cargo reports recompilation and that the intended linker wrote the executable.

## Measurement boundaries

Time zero is a monotonic sample immediately after closing the changed file. The experiment excludes editor handling, file detection, debounce, fsync and initial provisioning. The driver knows the changed file and selected test. The first guest statement calls an inlined CLOCK_MONOTONIC probe, before invoking helpers. Two more probes mark the first statement of the edited body and the end of test work. Each samples before writing its own 32-byte record. The next interval includes the preceding write. The test body end excludes process teardown. For the matched paths it precedes the driver's external value check. For Cargo it follows the test assertion. A marker is a close approximation to the first instruction and includes the function prologue and clock syscall.

The raw data uses nanoseconds from save for entry, edited, done and exit. Exit is receipt of the host response including promotion drain for Jitter, or CLI return for the other modes. Snapshot and prepared are cumulative from Jitter host request handling through snapshot creation and image preparation, respectively. Compile and link are separate elapsed intervals for AOT. Summaries use independently computed medians and nearest-rank p90s. The runner uses two unmeasured warmups per mode and rotates execution order over complete cycles. There are 16 trials per mode for the full run and 12 per mode at each extra size. Each size is measured separately on a shared machine. OS page cache is warm. No claims about cold builds, full-suite throughput, a production compiler or a physical-disk-only cache follow from this measurement.
