# Checking costs and optimizer scope

The [previous comparison](README.md) measured different programs on
one compiler. Its frontend figure includes two command invocations,
Core JSON round trips and Python conversion. Both commands check Core.
[elab](../../../../compiler/crates/driver/src/core_io.rs) calls
check_chapter13 and erase calls Checked13::verifying_parallel on its
input. The optimizer does no proof search.

## Where the extra time goes

[Single-driver measurements](../../records/prune-check.csv), median ms
of four rotating orders on logical CPU 2 of a shared EPYC 9V74. These
are release check times, including preparation, excluding LLVM code
generation. Columns are independent medians. The host was shared and
individual wall times varied considerably. These are standalone source
changes, with no claim about incremental edit latency.

| Application | Source | Core bytes | Total | Chapter 13 frontend | Core check | Erase |
|---|---|---:|---:|---:|---:|---:|
| CSV | Original | 419762 | 343 | 2.9 | 142 | 5.4 |
| CSV | Search with dynamic caller guards | 794495 | 637 | 3.6 | 447 | 4.8 |
| CSV | Search with result contract | 839040 | 1379 | 3.9 | 1179 | 9.7 |
| CSV | Same contract, compact load | 571035 | 899 | 4.0 | 502 | 7.5 |
| JSON | Original | 1681947 | 1025 | 10.2 | 837 | 8.1 |
| JSON | Search with dynamic caller guards | 2248501 | 1182 | 9.8 | 1014 | 7.5 |
| JSON | Search with result contract | 2309794 | 1702 | 12.6 | 1459 | 8.6 |
| JSON | Same contract, compact load | 2042122 | 1450 | 12.4 | 1257 | 8.5 |

The guarded comparison keeps wide search but uses dynamic checks in
place of the search result bounds and associated loop witnesses. Both
adding code and changing proof obligations matter. Core byte count alone
does not explain checker time.

In the original CSV expansion the serialized word body accounted for
327372 bytes. JSON already had that body. Its new append and transfer
bodies added 107198 and 131505 bytes and decoded_string grew from
244107 to 519506 bytes. The [compact helper](../word.prvb) checks one
fixed eight-iteration loop instead of separately spelling out eight
indexed expressions. The existing bound on i and j < 8 justify the
access. This preserves little-endian order, the out-of-range zero and
the search result contract.

LLVM 23 produced identical native objects for the two load spellings in
checked CSV, decoded JSON and DEFLATE encoding. The bounded decoder
changed. Across 15 paired rounds of all 11 Canterbury files, old time
divided by compact time was 0.997 for raw inflate and 0.993 for zlib
[with exact output checks](../../records/prune-inflate.csv).

## Compiler cleanup

Removed the closed byte count and first-match recognizer and its
AVX-512 lowering, arithmetic-progression binary-search replacement and
compile-time interpretation of guarded recursive functions. These
required whole algorithms to match. Retained the separate call-free
byte classifier with evidence from [three distinct applications](../CLASSIFY.md).
It still evaluates the 256 possible byte values. It cannot recursively
interpret calls. The plan cache only needs direct callee invalidation.

With identical erased inputs, [five paired recompilations](../../records/prune-objects.csv)
produced byte-identical objects before and after pruning for 13 app
inputs, four earlier stream programs and four parser variants. The digit
control changed. These runs used the checked-entry probe from 17965453e
and its updated equivalent. Backend timings overlapped other builds and
are too noisy to infer a compile speedup from pruning.

The [isolated controls](../../records/prune-scans.csv) show the tradeoff.
On 2 MiB of external data, median paired time after/before was 1.92
for non-ASCII counts, 2.86 for Base64 alphabet counts, 3.04 for CSV
delimiter counts and 3.28 for JSON punctuation counts. First mismatch,
zero search and digit validation were within 2%. Short calls include
Python overhead. The deleted table and rank shortcuts also invalidate
old benchmark claims for recursive wrappers and binary search. The
release driver tests exercise the ordinary algorithms at boundary values.

## Reproduce

Use the [application prerequisites](README.md). From the repository root
with a release driver, run the following after the cleanup.

```sh
a=perf/runtime/streams/apps
git show 17965453e:perf/runtime/streams/word.prvb > /tmp/unrolled.prvb
taskset -c 2 python3 "$a/profile_cost.py" compiler/target/release/proverb \
  /tmp/check-cost /tmp/unrolled.prvb > /tmp/check-cost.csv
```

For the isolated controls build apps/probe.py at 17965453e and at this
revision into separate directories. Supply the same Full.json erased
fixtures from the [historical scan study](../SCANS.md), including
digits.Full.json alongside the lane files. Run
`python3 perf/runtime/streams/apps/scan_cost.py OLD/probe NEW/probe INPUTS OUT`.
