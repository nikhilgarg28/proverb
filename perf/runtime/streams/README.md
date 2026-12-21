# Whole-buffer codecs, JSON and a resizing map

See [bounded ranges, calls and application measurements](apps/README.md).

See [historical checked byte scans and first-match extraction](SCANS.md).

See [handwritten scans, digit conversion and mixed-width indexing](LANES.md).

See [matched JSON parsers and checked bounds](JSON.md) for the latest
JSON tests and DEFLATE match extension measurements.

See [verified byte classifiers](CLASSIFY.md) for Base64, URL forms, MessagePack and UTF-8.

See the [follow-up codec study](CODECS.md) for the current DEFLATE and zlib results.
The measurements below describe [the original version](https://github.com/nikhilgarg28/proverb/tree/f85c9a3ce3ef3a934b21f678949850eb45fac6fc/perf/runtime/streams).

[Raw trials](../records/streams.csv) · [Per-file results](../records/streams-summary.csv) · [Reproduction](#reproduce)

The [Rattle example](https://github.com/anthropics/rattle/tree/main/rattle/examples/zlib)
implements zlib, including DEFLATE, with a proof down to x86. Its headline
is about 1.5× libdeflate on whole-file decoding. The
[benchmark](https://github.com/anthropics/rattle/tree/main/rattle/examples/zlib/benchmark)
also measures two Rust codecs. This smaller experiment shares the Canterbury
inputs and measures those libraries locally. It does not run Rattle or
reproduce its profiles, hardware, cold-process trials or held-out files.
Canterbury is part of Rattle's tuning data. Its headline cannot be combined
with these ratios to estimate a head-to-head result.

## Results

On the eleven Canterbury files, Proverb's zlib decoder gained **1.23×**
over its scalar control. It still took about **2.0×** the time of zlib-rs
and **2.5×** the time of libdeflate. All rates below are MiB/s, higher is
faster. The last column uses paired times.

| Canterbury | Proverb | miniz_oxide | zlib-rs | libdeflate | Scalar Proverb / optimized |
|---|---:|---:|---:|---:|---:|
| Raw decode | 346.9 | 431.6 | 701.5 | 867.3 | 1.14× |
| zlib decode | 344.3 | 433.8 | 698.7 | 855.6 | 1.23× |
| Raw encode | 186.5 | 144.3 | 266.4 | 216.5 | 1.01× |
| zlib encode | 185.9 | 143.3 | 261.3 | 214.4 | 1.07× |

**Compression quality changes the interpretation.** The 2,810,784 input
bytes took 1,259,473 bytes as zlib with Proverb, 989,594 with miniz_oxide,
1,151,201 with zlib-rs and 790,685 with libdeflate. Proverb encoded faster
than miniz_oxide while producing 27% more bytes. Raw encoding saw little
overall benefit from wide matching. Future comparisons should measure a
range of speed and output size tradeoffs.

| JSON tape | Proverb | serde_json | Scalar Proverb / optimized |
|---|---:|---:|---:|
| twitter.json | 734.0 | 504.6 | 1.14× |
| citm_catalog.json | 950.6 | 761.2 | 1.01× |
| Numbers | 514.0 | 363.5 | 0.93× |
| Plain strings | 4,374.1 | 2,825.5 | 4.87× |
| Escapes | 452.0 | 269.9 | 0.89× |
| Malformed at end | 4,451.3 | 2,640.9 | 5.05× |

Proverb was faster on the common output task, with different conversion
work as described below. Wide scanning paid off on long plain strings.
It cost time on the escape-heavy case. The numbers fixture has no strings
and also moved, so small differences can reflect code layout or machine
variation. A preliminary 15-round run gave 5.38× on strings and 0.83×
on escapes. No conclusion about full JSON deserialization follows.

| Running frequencies | Proverb | Rust | GCC |
|---|---:|---:|---:|
| Uniform | 285.8 | 306.7 | 314.8 |
| Skew | 624.6 | 664.9 | 699.9 |
| Bursts | 795.3 | 844.1 | 883.6 |

Paired times put Proverb about 5–8% behind Rust and 10–12% behind GCC.
These gaps are small relative to run-to-run variation. Uniform keys
changed order against Rust on an earlier run. The comparison here uses
the final Rust implementation with fixed-size chunks.

### Next experiments

1. Reduce the dependency chain in inflate. Test multi-literal table entries,
   then smaller first-level tables with a fallback for long codes. Measure
   table construction separately on short inputs. Require exact consumption
   and test every invalid and truncated prefix of the new cases.
2. Improve compression quality with a bounded search across candidates
   and dynamic codes. Use output size as a second axis and include held-out
   binaries and incompressible inputs.
3. Test shared recognition of consecutive byte stores from one word. In the
   map LLVM generated a broadcast, variable shift and narrowing store where
   GCC could use a single word store. An experiment proving the word count
   and arena bounds before the loop removed checks without a consistent win.
   Reordering the byte writes still generated the same vector operations.
   Validate endianness, alignment, independent destinations and observable
   effects on serializers before changing code generation.
4. Measure selective scanning for escape-heavy strings. Add a second task
   that requires decoded UTF-8 and numeric values, plus a graph workload
   with a working set beyond cache. Keep a separate set of files for
   evaluation after the next round of changes.

## What ran

* [Inflate](inflate.prvb) accepts stored, fixed and dynamic blocks, including
  overlapping matches. It checks the end of the final block, lengths, trees,
  distances, output limit and, for zlib, the header, window and Adler-32.
  It rejects preset dictionaries and trailing bytes. Buffers are disjoint,
  initialized arrays of 2 MiB each. Input has seven bytes reserved for lookahead.
  Lookahead can read padding. Only the consumed bits count, and success requires
  exact byte consumption.
* [Deflate](deflate.prvb) accepts up to 1 MiB. It hashes triples into 32,768
  buckets, greedily extends the latest candidate and emits fixed codes with
  a stored-block fallback. Reserve input length plus one eighth plus 16 bytes
  of output capacity. On failure ignore the output of any of these programs.
  There is no level search, dynamic encoder, ZIP container or streaming I/O.
* [JSON](json.prvb) checks structure, numbers, literals, escapes, scalar Unicode,
  raw UTF-8 and trailing input. Container nesting is capped at 128. Both parsers
  emit a byte per value, key and close delimiter. The tape uses opening and
  closing punctuation, a quote for a string, 0 for a number and t, f and n
  for the literals. Duplicate keys are preserved. Proverb checks the grammar
  of numbers and strings. The [serde visitor](rust/src/lib.rs) also receives
  converted numbers and decoded strings. Neither constructs a DOM. This
  difference matters, especially for escapes and numbers. Test data includes
  two nativejson-benchmark files, numbers, long ASCII strings, escapes, and
  a trailing comma after the long strings. The last input must fail.
* [Map](map.prvb), [Rust](rust/src/lib.rs) and [C](peer.c) use the same
  multiplicative hash, linear probing, 1,024 starting slots, doubling at half
  capacity, and a preallocated 2 MiB arena. They emit the running frequency of
  each little-endian u32 key. The limit is 65,536 distinct keys. Each case
  has 262,144 keys from a pool of 52,000. Skew sends 90% to 64 hot keys.
  Bursts repeat each selected key 32 times. This measures rehashing, probing
  and initialization, with no allocator calls.

## How the Proverb code changed

The controls in [scalar](scalar/) compile with the same release optimizations.
Both versions pass the same checks. Each paired result measures the combined
effect of the corresponding source changes. There are no new compiler rules,
proof searches, trusted operations or per-CPU intrinsics here.

* A checked [eight-byte load](word.prvb) serves three algorithms. A string can
  skip eight bytes only when every byte is ASCII, at least 32, and neither
  quote nor backslash. A match can skip only complete equal groups within
  the 258-byte limit. A DEFLATE length and distance together need at most
  48 bits, so one load covers both at any starting bit offset. Remaining
  bytes, string escapes and short matches use scalar paths.
* The decoder precomputes bases and extra widths when building the code tables.
  [Forward copying](copy.prvb) preserves overlapping matches. Distance one
  becomes a byte fill, which LLVM lowered to memset here.
* For a checksum chunk ending at exclusive index e, byte i adds once to the
  first sum and e − i times to the second. Add the entering first sum times
  the chunk length to the second sum as well. This removes the per-byte
  dependency between sums. The 5,552-byte bound keeps both below 2³²
  before modular reduction. LLVM emitted vector multiplies and additions for
  [the weighted version](adler.prvb).

## Correctness and limits of the evidence

The [adapter](adapter.rs) checks the private function signature and exposes
only its linkage and name in a temporary LLVM build, as in the external suite.
The driver elaborates each assembled source, checks Core and erases it.
The compiler checks local obligations such as indexing. The programs use
explicit wrapping arithmetic and checked guards. There is **no proof of
equivalence to the RFCs**, termination or a machine-code theorem here.

Each benchmark compares the output before timing and after every timed batch.
It checks return sizes or rejection on every call. Python zlib independently
decodes each compressor's output. Every zlib decoder must reject a damaged
checksum. The Python JSON reference preserves object pairs. A dictionary
provides the map reference. Separate tests exercise stored, fixed, dynamic
and multiple blocks, truncation, overlap, size limits, invalid Unicode,
surrogate pairs, syntax errors and growth boundaries. A fixed seed generates
1,000 additional round trips and four bit changes per trial for comparison
with zlib. A changed stream may still be valid. The comparison checks bytes
in that case. As a negative control, disabling recognition of backslash in
the wide scan fails the lane test on byte 92 at offset zero.

Two compiler limitations surfaced. On this host the assembled codecs can
overflow the default elaboration worker stack. The runner sets RUST_MIN_STACK
to 16 MiB for elaboration only. A separate reproducer is to keep just
insert from map.prvb, replace its zero guard and subtraction by
`let mask = size.wrapping_sub(1);` and run `proverb elab`. This also hit
a stack overflow here. The map keeps checked subtraction. Calling the
standard u32 leading_zeros method in the encoder reached a MissingBinding
error at preparation. A bounded binary search computes the integer logarithm
instead. These compiler problems remain open.

## Reproduce

For the original timings use commit f85c9a3ce. Use the repository’s LLVM 23 setup, x86-64 Linux, Python 3.11+, Rust,
GCC, libdeflate.so.0, a normal 8 MiB or larger stack and a free CPU.
Run from the repository root, with the release driver on the path shown
or adjust it for CARGO_TARGET_DIR. The first run downloads the three
SHA-256-pinned inputs and locked Rust dependencies. Use `--cache DIR` for
an existing corpus. Replace 2 by an available CPU.

```sh
(cd compiler && cargo build --locked --release -p proverb-driver)
python3 perf/runtime/streams/bench.py --driver compiler/target/release/proverb \
  --cpu 2 --rounds 21 > /tmp/streams.csv
python3 perf/runtime/streams/summarize.py < /tmp/streams.csv
```

The recorded run used AMD EPYC 9V74, CPU 2, LLVM 23.1.5, Rust 1.100.1
(native CPU), GCC 14.2, system libdeflate 1.23, miniz_oxide 0.9.1
(simd), zlib-rs 0.6.10 (avx512), serde_json 1.0.157, Python 3.12.14 and
zlib 1.3.2. Python zlib level 6 supplies the same compressed bytes to
all decoders. Peer encoders use level 1. Every call starts a fresh codec
or table, with reusable input and output buffers. Whole files stay warm.
Timing includes foreign call overhead, state setup and cleanup. It excludes
I/O, generating inputs, compiling and checking results.

Each round shuffles peer order per input. Batches target four milliseconds of
thread CPU time. Divide each batch by its call count. Canterbury throughput
uses the sum of uncompressed bytes divided by the median time for one pass
over all eleven files, summing per-file times within a round. Ratios take
the median of paired times, peer divided by Proverb. Values above one favor
Proverb. JSON and map rates count input bytes. The machine is shared, and
small gaps can change sign. These results stay separate from the older
77-program suite.
