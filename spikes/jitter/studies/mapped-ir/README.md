# Reading packed erased IR directly from a mapping

**Question.** On a Jitter native cache miss, how much work would it take to read cached Proverb IR? Can a backend use the same bytes that live on disk?

**Finding.** On the loop and recursion workload, looking up and reading one mapped function took about **0.50 µs**. Encoding one function took **0.62 µs**. These are warm throughput measurements, before any storage lookup, compiler work or native code generation. Rebuilding all 1,000 owned functions took 2.18 ms. Reading their instructions directly took 0.49 ms. The corresponding walk of already resident Rust structures took 0.28 ms.

For Jitter I would start with a per-function record and a borrowed reader for the first codegen pass. Keep any decoded data a backend needs for repeated passes local to that job. A native hit should bypass this path entirely.

## What ran

[Fixtures](src/fixtures.rs) builds three 1,000-function programs from source with the real Proverb compiler on this branch. It uses the ordinary erasure path, one compiler worker, and no compiler changes. The IR dumps, packed bodies and name files matched the earlier experiment at [step 13](https://github.com/nikhilgarg28/proverb/commit/6d6be524e631f6730447cf4b2262ba8bb2a2072d) byte for byte.

- **Leaves** (`flat`) return distinct integer constants.
- **Branches** (`normalmix`) combine parameters with a constant, compare and branch.
- **Loops** (`full750`) repeat six [runtime benchmark](../../../../perf/runtime) variants of Ackermann, Fibonacci and Collatz. 750 entry functions call or contain 250 additional helpers in total. Repeated shapes are friendly to branch prediction. All three inputs are synthetic.

### Whole-program costs

Median elapsed **microseconds per 1,000 functions**. The phases are separate experiments. In particular, the direct reader already performs structural checks as it goes. Adding validation and scan would charge for two passes.

| Operation | Leaves | Branches | Loops |
|---|---:|---:|---:|
| Encode main image | 44 | 218 | 540 |
| Encode names alone | 8 | 139 | 294 |
| Encode both in one job | 48 | 388 | 871 |
| Postcard serialize entire Program | 62 | 544 | 1,211 |
| Check main image structure | 34 | 143 | 362 |
| Decode from mapping and checksum every statement | 42 | 184 | 490 |
| Fresh mapping, same scan, unmap | 48 | 199 | 505 |
| Rebuild owned Program including names | 170 | 1,080 | 2,178 |
| Rebuild and drop owned Program | 221 | 1,457 | 3,077 |
| Same checksum on already resident owned IR | 7 | 99 | 284 |

The loop workload's p95 batch means were 766 µs for encoding the main image, 1,125 µs including names and 742 µs for a direct scan. Owned reconstruction alone had a p95 of 3,023 µs. Scheduling mattered. In three earlier CPU-pinned 51-sample trials the median loop scan varied from 500 to 1,017 µs. Treat the results as an order of magnitude. The recorded run used the default CPU affinity and collected both wall time and thread CPU time.

### Sparse access

Median elapsed **nanoseconds per operation**. Open reads the fixed header and boundary offsets on an existing mapping. Lookup adds no statement traversal. The final row includes lookup and all operands of one function. The driver visits every function in a permuted order using a stride of 7,919 modulo 1,000. These are means within timed batches. Individual function delays depend on body size.

| Operation | Leaves | Branches | Loops |
|---|---:|---:|---:|
| Control loop | 1.3 | 1.3 | 1.3 |
| Open an existing mapping | 10.2 | 10.3 | 10.6 |
| Map file, open header and unmap | 6,037 | 8,415 | 11,465 |
| Encode one body into reusable buffers | 46 | 256 | 623 |
| Lookup one function and check its header and local type IDs | 14 | 16 | 18 |
| Lookup and scan one body | 46 | 199 | 497 |

The map/unmap cost is large compared with a single function. Share one mapping across many records. Pin the underlying bytes for the duration of the read. For a database such as LMDB, keep the read transaction short and avoid holding it across queued work or asynchronous waits. Measure the cost of copying a small record if a long-lived read transaction would impede page reuse.

### Storage

Bytes, uncompressed. The name file holds internal function names and interned local names. An external symbol name that affects linkage would have to remain available to codegen.

| Fixture | Statements | Main | Names | Combined | Postcard |
|---|---:|---:|---:|---:|---:|
| Leaves | 3,000 | 20,780 | 11,898 | 32,678 | 23,797 |
| Branches | 13,000 | 70,778 | 16,916 | 87,694 | 138,796 |
| Loops | 33,750 | 181,418 | 24,487 | 205,905 | 309,149 |

Indexing and names cost enough that Postcard wins on the smallest bodies when all names are retained. Separate the data used on every request from optional debugging information.

## Implementation and boundaries

- [Encoder](src/encode.rs) walks the compiler's owned IR. The main file starts with PIR1, three little-endian u32 fields for function count, type count and total record bytes, a u32 offset directory with end sentinel, primitive type tags and contiguous records. Each record starts with six bytes for parameter count, local count, result type ID, entry statement ID, statement count and offset width. Next come local type IDs, relative statement offsets with a sentinel, and tagged operands and instructions. Statement offsets occupy one, two or four bytes. Scratch space is reused. A production builder could write this layout as it lowers each function.
- [Reader](src/format.rs) uses checked slices. It decodes scalars into temporary Rust values and borrows variable-length blocks and call arguments. The direct scan builds no heap tree. It visits statements in storage order, including unused ones. Codegen may visit them in a different order or revisit them.
- [Reconstruction](src/owned.rs) rebuilds the compiler's actual Program, including the name file. Each workload checks structural equality to the original and runs Proverb's IR verifier on the result outside the timing loop. The [benchmark](src/bench.rs) compares checksums from independent owned and mapped walks. Opening the header alone establishes very little. Structural checks do not establish semantic validity, cache identity or proof validity.
- [Independent reader and C emitter](oracle/emit.py) takes the Rust-generated mapping alone, walks child IDs starting at the entry statement, and emits C directly. On Linux x86-64, all 11,000 sample calls agreed with the Cranelift objects from the #221 driver. The harness exposes internal symbols on disposable object copies and assumes the observed ABI for these scalar functions. This checks outputs for selected valid arguments. It gives no codegen timing or guarantee about all inputs.

This is a trusted-input study. The schema is restricted to little-endian 64-bit targets, internal scalar functions, by-value parameters in order, and a small statement subset. Local reads have seven-bit IDs, statement and local counts fit one byte, and a block contains fewer than 32 children. Child IDs must precede their parents. Large programs would need escape encodings, stable import and layout identities, plus support for statics, projections, generics and foreign calls. File offsets and numeric callee IDs here are specific to one program. Do not use them as persistent per-function keys.

The production backends still take owned IR. Before choosing a permanent layout, compare real Cranelift emission through a view against per-function reconstruction, including semantic verification, a realistic mix of body sizes and cache misses. This experiment measures neither cold storage latency nor end-to-end Jitter performance.

## Reproduce

From this directory on Linux with Rust 1.100.1 and Python 3.12 or later, use the same repository checkout for compiler crates and fixtures. The package is independent of the compiler and Jitter workspaces.

```sh
cargo test --release --locked
cargo clippy --release --locked --all-targets -- -D warnings
cargo build --release --locked
SAMPLES=101 target/release/mapped-ir-study > /tmp/mapped-ir.csv
python3 summarize.py /tmp/mapped-ir.csv
python3 summarize.py /tmp/mapped-ir.csv thread_ns
```

The [recorded CSV](samples.csv) contains 101 samples per phase per fixture on an Intel Xeon Platinum 8573C Linux x86-64 cloud guest. The [summary script](summarize.py) defaults to that file. Each job warms up once. Timing rotates job order and uses an optimization barrier. Divide each duration by repetitions before taking the median and nearest-rank p95. The standalone rebuild times one reconstruction per sample, stopping before destruction. Other jobs include dropping results. The two timers bracket the same work with small differences in clock overhead. Mappings use newly written anonymous temporary files with warm page cache. The timed regions exclude frontend work, persistence, cache keys, semantic verification and compilation.

For the independent execution check, set PROVERB to the absolute path of the release driver built with `cargo build --release --locked -p proverb-driver` in the compiler directory at the step 13 revision above. GNU binutils and GCC are required.

```sh
PROVERB=/absolute/path/to/proverb bash oracle/run.sh
```

The script leaves the generated sources, images, objects and comparisons in the printed temporary directory.
