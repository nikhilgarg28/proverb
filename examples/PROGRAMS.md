# Verified programs and benchmarks

These [examples](README.md) exercise Proverb in working programs. Each program
poses a question about the language, has an independent way to tell whether
it works, and supplies the same source for compile-time and runtime measurements.

Start with **[01 · LZ4](lz4/)**. Work down the list one program at a time.
If a compiler or library gap blocks one, save the smallest reproducer, link
it here and take the next independent item.
The numbers stay with the programs even when priorities change.

## Reading the specs

Start at the bottom of each spec file. The last one or two functions are
small programs with claims about their results. The signatures above
them tell you which facts and theorems a caller can use.

| Case | Spec | Implementation | Independent caller |
|---|---|---|---|
| Map | [Write one key twice](hashmap/src/spec.prvb) | [Prove the second write fits and wins](hashmap/src/impl.prvb#L94) | [Iterate for any nonempty list of values](hashmap/tests/updates.prvb) |
| LZ4 | [Round-trip 0–14 literal bytes](lz4/src/spec.prvb) | [Connect the two payloads](lz4/src/impl.prvb#L158) | [Use the law and check both limits](lz4/tests/blocks.prvb#L130) |
| JSON | [Locate a field and emit it](json/src/spec.prvb) | [Identify the last matching field](json/src/impl.prvb#L64) | [Apply the same theorem to a one-call projection](json/tests/documents.prvb#L173) |
| B+ tree | [Separate adjacent scans](bplus/src/spec.prvb) | [Reassemble a leaf and partition ranges](bplus/src/impl.prvb#L319) | [Recover the key at any rank](bplus/tests/index.prvb) |
| Allocators | [Allocate and release any width](allocators/src/spec.prvb) | [Recover all 64 bytes](allocators/src/impl.prvb#L568) | [Reuse an aligned span in a fragmented arena](allocators/tests/arena.prvb) |
| Archive | [Read a record by index](rkyv/src/spec.prvb#L81) | [Prove the size and source of every byte](rkyv/src/impl.prvb#L397) | [Show two records agree on their common prefix](rkyv/tests/archive.prvb#L33) |

The [archive model](rkyv/tests/schema/model.prvb) also drives a
[source generator](rkyv/derive.py). The [generated client](rkyv/tests/derived.prvb)
checks a nested fixed record and an owned user with text, a vector,
an option and a box. Run [the generator check](rkyv/README.md#checks)
to exercise the extra proof and client mutations.

Each package pairs a public `spec mod api` with an `impl mod api` over
the existing algorithms. The compiler checks the public contracts, theorem
signatures and their implementations. Only the unfinished scenarios use
`#[cfg(false)]` so the package can contain both copies. The implementation
copies the entire function and fills in each `todo` with proof steps.
The completed function checks for arbitrary inputs satisfying its `needs`.

## Checking the scenarios

Run these commands from the repository root.

```sh
python3 examples/check_scenarios.py
python3 examples/check_scenarios.py --mutations
python3 examples/check_scenarios.py --mutations --package json --driver /path/to/proverb
```

The first command compares eight functions byte for byte outside eleven
`todo` replacements. It checks the signatures, calls and claims, including
whitespace. The [script](check_scenarios.py) expects the layout used here.
It counts nested braces and refuses strings, character literals and comments
inside scenario bodies. It does not check helpers or module scope. The
compiler checks the completed proofs but does not enforce this editing rule.

With `--mutations`, each program runs in a temporary copy. First the
original must verify and pass its client suite. The script then removes
one proof block at a time and requires P0312 at that exact `prove!`.
The first five programs passed the nine omission checks on `6537054ed`.
All six passed the eleven checks on the [RFC 0111 build](https://github.com/nikhilgarg28/proverb/pull/914) at `5a13be68`.

Finally the script restores the proofs and makes one algorithm change
per program from the table below. Each altered program still verified,
and a named client failed in each case. This identifies a property that
a caller cannot deduce from the public guarantees. A future proof that
rules out a mutation will require revisiting the experiment.

## Field notes

My most useful test was to make a client depend on a theorem, then
deliberately break the implementation in a scratch copy. A wrong program
that still checks shows where the contract stops. An equivalent rewrite
that fails tells us something different about proof search.

| Diary | What the proof establishes | A bug that still checked |
|---|---|---|
| [01 · LZ4](lz4/DIARY.md) | Successful decoding accounts for the entire block and each output byte. Short literal-only blocks with room must succeed | Rejecting every block that needs a match |
| [02 · JSON](json/DIARY.md) | Successful projection compacts the last top-level value whose decoded name matches the query | Rejecting every nonempty query |
| [03 · Hash map](hashmap/DIARY.md) | An immediate lookup after successful insertion returns the written value. Failure requires a full table without the key | Deleting to an empty slot hides a colliding key |
| [04 · B+ tree](bplus/DIARY.md) | Split and merge preserve every key at its rank. Results of adjacent scans cannot overlap | Skipping the inclusive lower bound |
| [05 · Allocators](allocators/DIARY.md) | A failed search rules out all aligned fits. A reset arena is fully reusable after a take and release | Returning the highest fitting offset instead of the lowest |
| [51 · Archive](rkyv/DIARY.md) | Each in-range lookup returns exactly the bytes named by the directory. A failed write preserves the destination | Accepting an unsupported format version |

All six programs use the proofs in client packages. The diaries include
counterexamples, equivalent rewrites and reduced compiler cases.
The [papercut inventory](PAPERCUTS.md) links reports and workarounds.
The [delivery plan](PLAN.md) maps work on the first five programs to PRs,
acceptance tests and performance checks.

## Measurements for 51

[The archive](rkyv/README.md#work-per-call) needs the RFC 0111 build.
Five initial samples on Linux x86-64, Intel Xeon Platinum 8573C, gave the medians
below. The [diary](rkyv/DIARY.md#initial-measurements) records the ranges
and environment. Each call includes packing, opening and 256 lookups.

| Program | Check | Dev build | Dev rebuild | Release build | Release time per call |
|---|---:|---:|---:|---:|---:|
| [Archive](rkyv/) | 2,251 ms | 2,499 ms | 2,332 ms | 2,602 ms | 0.999 µs |

After adding the typed collection and proof modules, the [same
workload](rkyv/DIARY.md#measurements-after-adding-the-codecs) had a
2,660 ms median check and a 1.158 µs median call. The release benchmark's
machine code was unchanged. The generator runs outside this benchmark.

## Measurements for 04 and 05

Five samples per program with `python3 examples/bench.py PACKAGE --samples 5 --json`.
The release driver used Rust 1.101.0 on Linux x86-64, Intel Xeon Platinum
8573C, Cranelift for development and LLVM 23 for release. All 40 timed
compiler invocations and 10 checked runtime batches succeeded. The medians
include fresh builds and unchanged rebuilds. The diaries record the spread.

| Program | Check | Dev build | Dev rebuild | Release build | Release time per call |
|---|---:|---:|---:|---:|---:|
| [B+ tree](bplus/README.md#work-per-call) | 448 ms | 473 ms | 507 ms | 802 ms | 2.22 µs |
| [Allocators](allocators/README.md#work-per-call) | 482 ms | 567 ms | 645 ms | 618 ms | 2.69 µs |

## Follow-up checks

I compared each stronger contract with the previous version using ten
pairs of fresh checks per program, alternating which version went first.
The last column is the median of the individual differences. These changes
include refactoring executable code. Each diary also compares release
runtime and describes the limits of the new proof.

| Program | Earlier check | Stronger check | Paired increase |
|---|---:|---:|---:|
| [LZ4 block](lz4/DIARY.md#runtime-and-checking-cost) | 244.21 ms | 600.96 ms | 363.23 ms |
| [JSON projection](json/DIARY.md#cost-of-the-projection-proof) | 320.47 ms | 1,967.03 ms | 1,638.51 ms |
| [Hash map lookup](hashmap/DIARY.md#what-it-cost-to-check-and-run) | 260.67 ms | 511.25 ms | 275.10 ms |

## Measurements

These original measurements predate the stronger proofs above. They are
medians from ten samples per program at `86134d5af`, using
`python3 examples/bench.py PACKAGE --samples 10 --json`. The release
driver was built from `7121e1c56` with Rust 1.101.0 on Linux x86-64,
Intel Xeon Platinum 8573C. The standard library was warm. Development
used Cranelift and release used LLVM 23. All 120 compiler invocations
and 30 timed batches succeeded. Each row times a different workload.

| Program | Check | Dev build | Dev rebuild | Release build | Release time per call |
|---|---:|---:|---:|---:|---:|
| [LZ4](lz4/) | 248.66 ms | 300.00 ms | 282.43 ms | 334.67 ms | 1.32 µs |
| [JSON](json/) | 324.16 ms | 442.31 ms | 367.10 ms | 554.17 ms | 276 ns |
| [Hash map](hashmap/) | 211.59 ms | 236.99 ms | 224.31 ms | 330.11 ms | 5.53 µs |

### What did the first proofs cost?

In a separate experiment I alternated the order of ten pairs of fresh
checks per program. Each pair used the same executable statements.
I removed the content proof from a scratch copy, keeping the bounds
checks and the proofs needed to run the code. For LZ4 I removed the
history and recurrence proofs, for JSON the emission model and transition
contracts, and for the map the membership model and related contracts.
These are source-level costs, including parsing and checking the extra
code. The paired column takes the median of the ten individual differences.

| Program | Extra library lines including comments and formatting | Lighter check | With content proof | Paired increase |
|---|---:|---:|---:|---:|
| LZ4 | 88 | 181.99 ms | 272.19 ms | 97.05 ms |
| JSON | 125 | 234.16 ms | 327.50 ms | 78.53 ms |
| Hash map | 130 | 135.08 ms | 171.30 ms | 35.09 ms |

Timing varied on this shared host. The stronger check was slower in
8, 9 and 7 of the 10 respective pairs. I built and ran a release
executable for each variant and compared its `.text` section with
`objcopy`. Within each pair the machine code was byte-for-byte identical.
That result applies to these three builds.

## Run a benchmark

From the repository root on Linux x86-64 with Python 3.9+, a C compiler and
the pinned Rust toolchain installed, run

```sh
(cd compiler && cargo build --locked --release -p proverb-driver)
export "$(bash .github/scripts/llvm23.sh)"
python3 examples/bench.py lz4
python3 examples/bench.py json
python3 examples/bench.py hashmap
python3 examples/bench.py bplus
python3 examples/bench.py allocators
python3 examples/bench.py rkyv
python3 examples/bench.py lz4 --samples 10 --json > lz4-results.json
```

The runner tests the package first. It measures `check`, development and
release executable builds in separate driver processes with one compiler
worker and a warm standard library. Each starts with a fresh copy of the
sources and an empty package cache. The `rebuild` measurement repeats the
development build with its cache intact. Each executable must run successfully.
The compiler's `total_ms` includes linking for builds. The JSON retains
individual stages, profiles and backends from `--timings-json`.

For runtime the runner links a separate release object to the
[existing harness](../perf/runtime/harness.c). The harness checks four
inputs before timing, cycles through them and checks the sum of all results.
Only the batch of calls is timed. Compare medians on the same machine with
the same workload. A change to the inputs or the work per call starts a new
series. See [perf](../perf/README.md) for incremental edits and compiler
stage benchmarks.

## The 51 programs

Only linked entries have code. Each row names a first useful implementation
and a repeatable task for the benchmark. No program needs a live service.
The host can supply bytes, clock ticks, device replies and failure schedules.

### Libraries and data structures

| ID | Program | First workload | Check against |
|---|---|---|---|
| [01](lz4/) | LZ4 block decoder | Expand overlapping matches into a caller's page | liblz4 and malformed block tests |
| [02](json/) | JSON reader and writer | Parse a nested document, select fields and serialize | JSONTestSuite and Python's json |
| [03](hashmap/) | Generic hash map | Grow, remove and reinsert colliding keys | A linear list of pairs |
| [04](bplus/) | B+ tree | Split and merge nodes, then scan a key range | A sorted vector |
| [05](allocators/) | Allocator suite | Replay mixed-size allocations through a pool and a buddy allocator | A bitmap of live bytes |
| 06 | Graph library | Find shortest paths over several vertex and weight types | Bellman–Ford on small graphs |
| 07 | Regular expression engine | Compile a pattern to an NFA and search a byte buffer | Rust regex on the shared syntax |
| 08 | Protocol Buffers | Decode and encode a bounded message with unknown fields | Protobuf conformance vectors |
| 09 | DEFLATE | Inflate stored, fixed and dynamic blocks | zlib |
| 10 | UTF-8 and Unicode normalization | Decode chunks split inside code points and normalize to NFC | Unicode NormalizationTest |
| [51](rkyv/) | Borrowed archives | Write an archive and read shared byte ranges and typed records in place | Hand-written wire bytes and a single-byte mutation oracle |

### Embedded systems, storage and networking

| ID | Program | First workload | Check against |
|---|---|---|---|
| 11 | Peripheral drivers | Drive GPIO and SPI with exclusive ownership and no heap | Recorded bus traces and rejected double loans |
| 12 | Real-time scheduler | Step priority queues, timers and wakeups on a virtual clock | A tick-by-tick scheduler |
| 13 | Flash filesystem | Commit a directory update on simulated flash and replay power cuts | Allowed pre- and post-commit states |
| 14 | USB device core | Enumerate endpoints and process control transfers | Descriptor fixtures and request transcripts |
| 15 | CAN transport | Segment and reassemble ISO-TP messages with flow control | Known frame traces |
| 16 | TCP/IP stack | Replay loss, reordering and retransmissions through an in-memory link | Scripted packet and state traces |
| 17 | HTTP/1.1 parser | Feed fragmented requests through a streaming parser | httparse for the common grammar |
| 18 | Reverse proxy router | Compile location rules and match paths and headers | Nginx routing fixtures |
| 19 | SSTable reader and builder | Prefix-compress keys, seek and iterate a block | LevelDB block fixtures |
| 20 | RV32I emulator | Execute an integer instruction trace over bounded RAM | Architectural tests and Spike |

### Graphics, numeric computing and simulation

| ID | Program | First workload | Check against |
|---|---|---|---|
| 21 | QOI image codec | Encode and decode RGBA tiles | QOI reference images |
| 22 | PNG decoder | Unfilter scanlines and expand palettes | PNGSuite and libpng |
| 23 | TrueType rasterizer | Read glyph outlines and rasterize a fixed alphabet | FreeType outlines and coverage fixtures |
| 24 | Software rasterizer | Clip and depth-test triangles into a framebuffer | Small pixel-exact scenes |
| 25 | Rigid-body simulator | Advance a stack of boxes a fixed number of steps | Analytic collisions and bounded energy drift |
| 26 | Entity-component store | Join component sets while recycling entity handles | A map per component and stale-handle tests |
| 27 | Linear algebra | Multiply matrices of several static shapes | A scalar triple loop and rejected shape mismatches |
| 28 | Sparse solver | Solve a banded system in compressed row storage | Residual bounds and a dense solve |
| 29 | Signal processing | Run a fixed-point FFT over a window of samples | Direct DFT with a stated error bound |
| 30 | Neural network inference | Evaluate quantized layers in a preallocated arena | A scalar reference and peak live storage |
| 31 | Robot state estimation | Replay noisy observations through a Kalman filter | A double-precision reference trace |
| 32 | Spatial index | Insert bounding boxes and query intersections in an R-tree | Exhaustive search |

### Tools, languages and applications

| ID | Program | First workload | Check against |
|---|---|---|---|
| 33 | Chess move generator | Count legal positions after a fixed number of plies | Published perft counts |
| 34 | Lox interpreter | Execute closures, recursion and lexical scope | Crafting Interpreters tests |
| 35 | SAT solver | Propagate watched literals and backtrack | Exhaustive assignments for small formulas |
| 36 | Text editor core | Apply edits across rope boundaries and undo them | A flat byte buffer |
| 37 | Diff and patch | Compute shortest edits and apply a patch | Dynamic programming and round trips |
| 38 | Markdown renderer | Parse nested lists, emphasis and links | CommonMark examples |
| 39 | Package resolver | Select versions and explain conflicts | Exhaustive solutions of small dependency graphs |
| 40 | Build planner | Invalidate and reschedule a dependency graph after an edit | Full rebuilds |
| 41 | Limit order book | Replay placements, partial fills and cancellations | A price-time ordered list |
| 42 | Double-entry ledger | Post and reverse batches with exact amounts | Balanced accounts and replayed journals |
| 43 | Columnar query engine | Filter nullable columns and aggregate by group | A row-wise scan |
| 44 | Replicated text | Deliver concurrent edits in different orders | Convergence and idempotence tests |
| 45 | WebAssembly interpreter | Validate and run integer modules on a typed stack | WebAssembly spec tests for the subset |

### Larger systems built from earlier packages

| ID | Program | First workload | Check against |
|---|---|---|---|
| 46 | Redis-compatible store | Replay RESP commands, transactions and logical expiry | Redis replies and scripted clock tests |
| 47 | SQL database | Plan joins, update indexed rows and roll back | SQLite and sqllogictest |
| 48 | Raft key-value store | Deliver messages, partition nodes and restart a leader | Log agreement and a sequential store |
| 49 | Embedded UI toolkit | Lay out widgets, dispatch events and repaint dirty regions | Full redraws and event traces |
| 50 | Proverb frontend | Tokenize and parse repository sources, including rejected inputs | The Rust frontend's tokens, spans and diagnostics |

## Adding a program

1. Give it a package named after its directory. Pair `src/spec.prvb` with
   `src/impl.prvb` from `src/lib.prvb`. Keep the benchmark and a self-checking
   entry point in `src/main.prvb`, and independent client tests in `tests/`.
2. Document the supported subset, the guarantees in its signatures, and
   what only the tests check. Include boundary cases and a deliberate
   mistake that the compiler or test suite catches.
3. Export `pub extern fn bench(seed: u32) -> u32`. Derive the input from the
   seed and consume the result. Record the workload, starting seed, four
   expected answers for descending seeds and a positive multiple of four
   calls in [bench.json](lz4/bench.json). Keep setup costs explicit.
4. Run the tests and both benchmarks, record the initial measurements with
   their environment, and link the program in the table. Keep a reduced
   regression case for each compiler failure.
5. Keep a `DIARY.md` alongside the code. Record a useful guarantee, a bug
   it missed, and what happened when you rewrote equivalent code. Include
   the edit and test experience, timings, surprises coming from Rust and
   small reproducers for missing functionality. Link it in the field notes.
