# Bounded ranges in applications

See [compile cost breakdown and retired specializations](COST.md).

The useful change was a reusable [delimiter search](find.prvb) and
[range transfer](span.prvb) written in checked Proverb. These programs
exercise the release compiler at 896fed455. They add no optimization-time
proof search or trusted code. The two experimental compiler changes live
only in the [measurement adapter](probe.py). Neither changed machine code
in its comparison, so neither is enabled in the compiler.

## Five experiments

1. **Arbitrary ranges.** The call to append establishes separate bounds
   on src, dst, len and both sums. Inside the loop i < len makes both
   accesses valid. Six programs use this helper with different cursors and
   lengths. Failure returns a sentinel before copying. A disjoint input
   and output are essential. LZ4 match expansion still copies forward
   one byte at a time because the match can consume its own output.
2. **Safe lookahead.** Search first checks that eight logical bytes remain.
   XOR with a repeated delimiter maps matches to zero. Masking each lane
   to seven bits and adding 127 cannot carry into the next lane. OR with
   the original lane restores the high bit for non-ASCII nonzero bytes.
   A possible hit goes through scalar search, as does the tail. In a
   separate LLVM trial, extending fixed-byte-array dereferenceability
   from eligible leaves to eligible non-leaves changed 0/13 objects.
   The four original whole applications also produced unchanged objects
   in a preliminary comparison. This does not license overreading a slice.
3. **Bulk copy.** The ordinary loop became llvm.memcpy in all six apps.
   LLVM even recognized the [per-byte guarded control](guarded.prvb).
   Five of six guarded objects were identical to the contract variant.
   Stable sorting changed, with the guard variant slightly faster in both
   runs. Adding a copy recognizer here would duplicate LLVM's work.
4. **Loop guards.** Compare a checked i <= len invariant with and without
   exporting the remaining local orders as LLVM assumptions. All six
   objects matched. The verified search also carries start <= p <= end
   through both loops. This permits removing two caller checks via the
   result contract. The experiment does not establish that arbitrary
   arithmetic relations survive erasure.
5. **Call facts.** Compare a separate append function with checked
   preconditions against putting its body and explicit local bounds in
   the caller. Only stable sorting changed. Across the six programs,
   median backend times summed to 198 ms with the helper and 201 ms
   inline. Search returns a position between start and end. The CSV
   caller subtracts start directly, and the JSON caller keeps a witness
   of the upper bound across the conditional call. Removing either
   result bound fails checking. These are uses of existing checked
   contracts. No general postcondition exporter was added.

## What improved

The [paired parser experiment](search.py) compares scalar unquoted CSV
search and the existing matched JSON decoder with checked span processing.
CSV stops at comma, quote or LF. JSON searches validated string bytes for
backslash, then copies whole raw UTF-8 spans. Short tails and escapes
retain scalar decoding. This is a source algorithm comparison. It does
not isolate the speed contribution of any one proof.

| Old time divided by new time | CPU 2 | CPU 3 |
|---|---:|---:|
| Mixed CSV | 1.365 | 1.350 |
| CSV first field 4 bytes | 0.980 | 0.957 |
| CSV first field 16 bytes | 1.208 | 1.515 |
| CSV first field 256 bytes | 2.741 | 2.793 |
| JSON decoded, seven documents | 1.089 | 1.143 |
| JSON structural, seven documents | 0.966 | 0.969 |
| Decoded Twitter | 1.333 | 1.268 |
| Decoded long strings | 3.628 | 3.516 |
| Decoded Unicode | 1.174 | 1.159 |
| Decoded escaped | 0.980 | 0.955 |
| Decoded telemetry | 0.985 | 0.979 |

These gains justify a reusable source example. The short-field and
structural regressions argue against a default rewrite. The structural
mode shares the binary but does not run the new decoder. Code layout
and measurement noise can matter. The new tests do not establish an
advantage over other languages or over the earlier eight-byte copy variants.

| Source | Elaboration + erase, ms | Backend, ms | Object bytes |
|---|---:|---:|---:|
| CSV scalar | 504 | 21.8 | 1,080 |
| CSV search | 1,478 | 39.1 | 1,328 |
| JSON baseline | 1,690 | 172.8 | 9,304 |
| JSON search | 2,758 | 267.6 | 9,568 |

Five shuffled builds per parser variant. Frontend wall time includes
CLI startup, Core and JSON serialization and Python conversion. Backend
time adds lowering, verification, optimization and object emission.
Packing is already in lowering. The shared host had considerable variance.
These figures measure compiling larger standalone source files, including
their helper definitions, not incremental latency or an added compiler pass.

## External workload coverage

Median microseconds per call for the ordinary build on two logical CPUs
of one EPYC 9V74. Different generator seeds change the randomized inputs.
The final column is median backend ms from three builds. The input and
output arrays are separate, initialized 2 MiB buffers. No file I/O or
fixture creation is timed. The graph uses four u16 neighbors per vertex.
The expression grammar is newline-terminated sums of unsigned products.
CSV uses LF records and unquotes fields into a flat byte stream. LZ4
encoding uses a limited distance-one match search. The decoder accepts
general raw blocks from liblz4. No compression-quality claim follows.

| Application | CPU 1 | CPU 3 | Backend ms |
|---|---:|---:|---:|
| CSV quotes and escapes | 925 | 628 | 29.6 |
| UTF-8 validation | 418 | 280 | 20.0 |
| UTF-8 to UTF-16LE including validation | 998 | 560 | 32.2 |
| Base64 padded encode | 2111 | 1914 | 27.3 |
| Base64 complete quartets decode | 250 | 217 | 25.1 |
| Binary u16 to LEB128 framing | 28 | 26 | 22.4 |
| LZ4 decode | 404 | 276 | 43.7 |
| LZ4 encode | 1656 | 1097 | 58.0 |
| Join length-prefixed strings | 44 | 37 | 17.3 |
| Stable counting sort of variable records | 90 | 99 | 26.9 |
| Graph BFS | 1166 | 877 | 43.5 |
| Expression lexer and evaluator | 714 | 516 | 33.6 |
| Filter and grouped sum | 153 | 111 | 27.9 |

Inputs are generated outside the measured code. The [study](study.py)
uses Python reference outputs and liblz4 interoperability, with checks
before and after each batch. JSON uses the existing byte and offset
oracle. [Additional tests](check.py) cover rejection, boundary lengths,
overlap, every separator position through 64, and four weakened proofs.
They do not prove full format conformance.

## Reproduction

Use the [streams setup](../README.md) with liblz4.so.1, LLVM 23, the
release driver, Python with assertions enabled and available CPU IDs.
Run from the repository root with a fresh output path. The probe builds
a temporary backend copy with checked executable lowering and exposes
only the validated process ABI. The main study shuffles 21 rounds per
input. Rows use median paired time ratios. JSON corpus times sum per-call
times within a round, exclude malformed input and take the ratio of medians.
The runtime samples include call overhead. Timings on this VM can vary.

```sh
a=perf/runtime/streams/apps
out=/tmp/proverb-apps
driver=compiler/target/release/proverb
cache=/tmp/corpora
taskset -c 1 python3 "$a/study.py" --out "$out" --driver "$driver"
taskset -c 3 python3 "$a/study.py" --out "$out" --seed 921
taskset -c 2 python3 "$a/search.py" --out "$out" --cache "$cache" --driver "$driver" --builds 5
taskset -c 3 python3 "$a/search.py" --out "$out" --cache "$cache" --seed 921
python3 "$a/check.py" --out "$out" --driver "$driver"
python3 "$a/report.py" "$out"
python3 "$a/report.py"
```

The last command reads the [recorded samples](../../records/) with the
apps- prefix. In the recorded run the main build trials were unpinned,
the temporary probe reused the release build's Cargo artifact list,
and an existing cache supplied the JSON files.
