# Jitter

**Can a checked program start executing before all its functions have native code?** Yes, in this prototype. Jitter resolves the bodies that a run reaches, caches relocatable objects across commands and shares linked code across isolated tests. The benefit depends on how much code is shared and how expensive it is to validate the program before execution.

> The engine has changed since. It no longer uses LLVM's ORC, promotes code or prefetches, and its interface is another one. Everything here describes and needs the engine of commit `87d1ce765`, so check that out to build this directory or to repeat a measurement.

Start with [the vision and compiler interface](VISION.md). This directory is an independent spike. Nothing in the Proverb build depends on it. The standalone engine and its storage crate live at the repository root. This CLI runs a small unary language. The [earlier Cranelift experiment](studies/proverb-jit/README.md) runs a subset of actual Proverb, and the [compiler study](studies/pipeline/report.md) measures the existing AOT driver.

| For a review of… | Start here |
| --- | --- |
| Runtime, isolation, revision lifetime and first-call timing | [Design](DESIGN.md) |
| Compiler responsibilities and proposed rollout | [Vision](VISION.md) · [Test driver integration](PROVERB-TEST.md) |
| Persistent artifacts, LMDB and replacing it with Gravel | [Storage](STORAGE.md) |
| Prelinking, promotion, sharing and parallel tests | [Image experiments](BENCHMARKS.md) |
| Edit to execution, AOT, Cargo, Wild and LLD | [Edit measurements](EDIT-LATENCY.md) |
| Earlier prototypes, raw data, historical builds and reproduction | [Experiment index](EXPERIMENTS.md) |

Run the commands below from `spikes/jitter`. For a first review, try the two-run example, then compare `--jobs 4` with and without `--no-promote`.

## Try it

Linux x86-64 with a recent stable Rust toolchain and the LLVM 19 shared library. The linker must find `libLLVM-19.so` at build time, and the loader must find `libLLVM.so.19.1` at runtime. LLVM headers and llvm-config are unnecessary. Tested with Rust 1.100.1 and LLVM 19.1 on Debian 13.

```sh
cargo build --locked --release
./target/release/jitter --runs 2 20 21
./target/release/jitter --shards 4 --prefetch twice --program examples/demo.jit 0 20
cache=$(mktemp -d)
./target/release/jitter --cache "$cache" 20
./target/release/jitter --cache "$cache" 20
```

Use trusted input and a private cache directory. The default execution path runs in process, where a runaway recursion can terminate the host. Use the isolated suite mode below for crash containment. Both modes require trusted code. Neither provides a security sandbox.

```text
main = ifzero zero work
zero = add 7
work = call twice | call inc | call inc
twice = mul 2
inc = add 1
unused = add 999
```

Each line defines a function that accepts and returns a u64. Instructions chain left to right, passing the current value to the next operation. Arithmetic wraps. `ifzero` calls exactly one of its two named targets. The example returns 7 for 0 and 42 for 20. The compiler parses bodies on request. The fixture has no proofs or effects.

In the default mode, inputs on one command line share an ORC session. `--runs 2` repeats the batch with a new ORC session and the same artifact store. The loaded list records materializations in each session. On the second run the linker still needs to load relocatable objects, but native cache hits avoid the compiler and code generator. Stats count aggregate requests per service. With no `--cache`, storage is memory only. With `--cache DIR`, Jitter uses LMDB in `DIR/lmdb-v1` and a bounded hot cache. Use a trusted private local directory and leave both database files intact while open. The former loose-file backend is available with `--cache-backend files`. Both can coexist in one directory. No old records are migrated. Building the bundled LMDB dependency requires a C compiler.

## Isolated test suites

Use Linux x86-64 with pidfds (Linux 5.3+), /proc, Unix descriptor passing and permission to fork and signal children. Set `--jobs` to cap active children. Each input becomes a separate test of `main`. Use `--test NAME=U64` for named entry points. Test-only manifests can omit `main`.

```sh
j=./target/release/jitter
"$j" --jobs 4 --prelink main --prelink work --test twice=6 20 0
"$j" --jobs 4 --prelink-all --timeout-ms 5000 --memory-mib 1024 \
    --timings-json suite.json $(seq 1 300)
"$j" --jobs 4 --runs 2 --timings 20 21 0
python3 examples/bench.py "$j"
python3 examples/bench.py "$j" --warm
```

Each suite starts one template process. The host checks each delivered object’s imports against its snapshot. ORC registers the referenced symbols as needed. The worker receives no full list of functions. `--prelink NAME` links a selected function once in that template. Its callees remain lazy unless separately selected. `--prelink-all` links every body, so even an unused invalid body can fail preparation. By default, child faults promote every successfully linked function into the parent once. Newly forked cases can then inherit that code. Already running children retain their previous view. Use `--no-promote` with no prelinks for purely lazy linking. The output lists the extra bodies linked privately by each case. In this mode `--runs` repeats the cases against the same image. Cases report return values or execution errors. Assertions belong to the test adapter.

The defaults are one slot for named tests, 30 seconds per admitted case, a 120-second preparation deadline and a 1 GiB virtual address limit per process including LLVM. A crash or timeout fails its own case. The CLI continues the suite and exits unsuccessfully if any case failed. Dropping an active run future cancels that child. The JSON report separates shared prelink costs, per-case queue and elapsed times, and first-use waits. A crash can prevent delivery of the child's final timing records.

```rust
use jitter::isolate::{Limits, Pool};
let pool = Pool::new(service.client(), "/path/to/jitter", 4)?;
let image = pool.prepare(snapshot, &["common".into()], Limits::default()).await?;
let (first, second) = tokio::join!(image.run("test_a", 0), image.run("test_b", 0));
```

Use the same pool for overlapping revisions to bound concurrency across them. Each image pins its own immutable program. Releasing its last `Arc` retires the template. Supply a matching Jitter executable to the library. The helper knows the host ABI and symbol names. It has no dependency on a particular compiler's input format.

## Keeping several revisions ready

```rust
use jitter::isolate::ImageCache;
let cache = ImageCache::new(pool, 8, vec![], Limits::default())?;
cache.prewarm().await?; // Optional. The first miss can initialize the worker.
let a = cache.get(revision_a).await?;
let b = cache.get(revision_b).await?;
let (x, y) = tokio::join!(a.run("main", 10), b.run("main", 10));
let progress = a.flush_promotions().await?;
```

Keep one cache in a long-running host. Each cache owns a single blank LLJIT worker in addition to the configured image slots. A cache miss forks a revision template from this worker. A standalone `Pool::prepare` still launches a dedicated template directly. The worker protocol changed, so rebuild the CLI and host together.

Both APIs accept `Program` or an implementation of the async [Revision trait](../../jitter/src/revision.rs). The compiler owns the immutable inputs. A view only needs to identify the revision and answer point lookups. Override `declared` for efficient batch checks. See [the example adapter](examples/edit_latency/main.rs). Each lookup takes a pinned snapshot and returns a handle to the matching process. Concurrent lookups coalesce. Drop handles when done to make entries evictable. The cache reports an error if all entries are pinned and a new version needs space. `image.linked` lists initial prelinks. The barrier returns cumulative parent additions and fault counts. Disable promotion at pool construction with `pool.with_promotion(false)`.

Run `cargo run --release --example images` after building the release CLI to measure eight overlapping revisions. Run `python3 examples/shared_text.py "$j"` with Python 3 and cc to try sharing executable pages across independent processes. See [DESIGN.md](DESIGN.md) for the process protocol and tradeoffs.

## Compiling while idle

```sh
cache=$(mktemp -d)
j=./target/release/jitter
"$j" --cache "$cache" --program examples/demo.jit --warm-only --prefetch inc
"$j" --cache "$cache" --program examples/demo.jit --jobs 4 --prelink-all 20 21
"$j" --cache "$cache" --program examples/demo.jit --watch --timings
```

`--warm-only` populates the persistent store and exits. `--watch` polls a file every 200 ms, warming the selected functions initially and then only changed inputs relative to the last successful snapshot. It reports invalid edits and keeps watching until interrupted. Repeat `--prefetch NAME` to choose functions or omit it to select all. Neither mode creates a guest. Keep the same private cache path for later runs. Separate processes share published disk artifacts. To also coalesce simultaneous work, embed the watcher in the host and call `client.warm(functions).await` with functions from each new program.


## First-use waits

```sh
./target/release/jitter --timings --timings-json waits.json --runs 2 20 21
```

Both flags are optional and independent. `--timings` prints the slowest requests first on stderr, in microseconds. Each batch shows the sum, nearest-rank p95 and maximum across requests, including failures. The first run of the example compiles four bodies. The second loads all four from the native cache. Repeated calls to `inc` within a session produce just one row. Prefetches are reported separately and may overlap execution.

`--timings-json FILE` writes per-run events in completion order plus a separate prefetch array. Durations are integer nanoseconds. For lazy calls, `total_ns` measures entry into the materialization callback through ORC's Ready notification. It splits into `object_ns` and `orc_ns`. Initial entry registration precedes this timer. For isolated tests, validating the caller’s imports contributes to its object delivery time. In process, declaration lookup during linking contributes to its ORC time. The end-to-end edit benchmark includes both. A failed request records the elapsed time to failure and an error. The CLI groups cache reads and writes as `cache` and labels the codegen queue as `sched`. JSON keeps each stage separate.

Library users can attach a log to a client. Call `take()` periodically to drain completed records. The log retains every event until drained.

```rust
let log = jitter::Timings::default();
let observed = service.client().with_timings(log.clone());
let result = observed.request(function, jitter::Priority::Demand).await;
let events = log.take();
```

## Navigate

| File | Responsibility |
|---|---|
| [src/lib.rs](../../jitter/src/lib.rs) | Program manifest, identities, compiler channel and codegen traits |
| [src/store/kv.rs](../../jitter/store/src/kv.rs) | Storage engine contract and artifact adapter |
| [src/store/lmdb.rs](../../jitter/store/src/lmdb.rs) | LMDB transactions and environment |
| [src/engine.rs](../../jitter/src/engine.rs) | Shard ownership, priority, coalescing, limits, shutdown |
| [src/timing.rs](../../jitter/src/timing.rs) | Per-request timings and stage counters |
| [src/store.rs](../../jitter/store/src/lib.rs) | Artifact store, bounded memory and legacy file records |
| `src/orc.rs` | Application thread, ORC callbacks, lazy reexports, cleanup |
| [src/isolate](../../jitter/src/isolate) | Image preparation, process control, lazy object transport and cancellation |
| [src/watch.rs](src/watch.rs) | File watcher and selective warming |
| [src/demo.rs](../../jitter/src/demo.rs) | Fixture compiler and serialized IR |
| `src/demo/llvm.rs` | Example synchronous LLVM object generator |
| [tests](tests) | Execution, cache, failure and concurrency regressions |

## Check

Tests also need a host C compiler (cc) for the state, crash and cancellation fixture.

```sh
cargo fmt --check
cargo clippy --all-targets --locked -- -D warnings
cargo test --locked
cargo test --release --locked
```

The large-manifest regression starts four independent processes with a shared disk cache. It exercises 100 functions, leaves 900 unused, changes just the last callee and reverts it. The expected native miss counts are 100, 0, 1 and 0.
