# What limits Proverb's DEFLATE speed?

[Per-file data](../records/codecs-summary.csv) · [Raw trials](../records/codecs.csv) · [Reproduce](#reproduce)

**The larger decode gap comes from the decoder design.** On the same
algorithm the original Proverb zlib decoder took within 3% of the Rust
port's time on both CPUs. Switching from that Rust code to zlib-rs more
than doubled throughput on the primary run. Changing how Proverb handles
back-references closed much of the gap to miniz_oxide.

The following rates are MiB/s on Canterbury in one 21-round run on CPU 2.
The original sources were recompiled alongside the changes. Compare
peers within a row. CPU contention and frequency varied enough between
test phases that these numbers cannot isolate checksum cost.

| Task | Original Proverb | Rust port of original | New Proverb | miniz_oxide | zlib-rs | libdeflate |
|---|---:|---:|---:|---:|---:|---:|
| Raw decode | 316.0 | 259.9 | 365.2 | 417.3 | 671.2 | 675.5 |
| zlib decode | 332.3 | 330.1 | 433.3 | 450.8 | 744.4 | 848.8 |
| Raw encode | 144.3 | 157.3 | 190.6 | 106.4 | 181.5 | 160.3 |
| zlib encode | 193.1 | 214.9 | 274.7 | 140.4 | 227.4 | 196.3 |

**Encoding involves both code generation and compression quality.** The
Rust port took 12–15% less zlib encoding time than the original implementation
in paired rounds. The new table-driven Proverb encoder more than recovered
that difference. The three produce identical bytes. At 1,259,473 bytes
for the complete zlib corpus, Proverb produced 9.4% more than zlib-rs,
27.3% more than miniz_oxide and 59.3% more than libdeflate. The throughput
lead alone cannot establish a better compressor.

### Do the results repeat?

We timed the same binaries for another 21 rounds on CPU 1
([raw repeat](../records/codecs-repeat.csv)). Each cell is the median of
the within-round time ratios. A value above 1 favors the new Proverb code.

| Time divided by new Proverb time | CPU 2 | CPU 1 |
|---|---:|---:|
| Original Proverb zlib decode | 1.248× | 1.308× |
| Current decode with wide match copies disabled | 1.265× | 1.269× |
| Current decode with up to three literals per load | 0.982× | 1.052× |
| miniz_oxide zlib decode | 0.928× | 0.965× |
| zlib-rs zlib decode | 0.572× | 0.585× |
| libdeflate zlib decode | 0.515× | 0.506× |
| Original Proverb zlib encode | 1.401× | 1.403× |
| zlib-rs zlib encode | 1.169× | 1.115× |

Disabling the wide match copy accounts for roughly the full zlib decode
improvement. Multiple dependent literal lookups changed sign between runs
and stay in the experimental harness. On the extra files, zlib decoding
improved 1.25× on Twitter, 1.29× on the catalog prefix, 1.43× on random
bytes and 1.53× on periodic data. Five-byte overlapping matches were almost
flat and encoding that case slowed by about 7%. On individual files the
spread was larger. Raw decoding of kennedy.xls fell from 524 to 408 MiB/s
on CPU 2 by separate median rates, while its median paired slowdown was
only 3%. The [per-file data](../records/codecs-summary.csv) include losses.

## Isolate the algorithm

The original comparison changed languages, decoder design and library
tuning together. The [Rust control](matched.rs) ports the original Proverb
algorithm. Both use two flat 32,768-entry tables, one 64-bit lookahead per
symbol, the same length and distance representation, forward byte copying
with a separate distance-one fill, and the same weighted checksum. Both
encoders choose the latest hash candidate and greedily emit fixed codes
with a stored-block fallback. **The comparison with this port is the
language and implementation check.** Comparing two libraries in Rust gives
a separate indication of the value of changing the design.

Matching the algorithm still leaves differences in source, types, inlining,
bounds checks and library operations. Rust uses usize for positions, slices
and standard bit operations. Proverb commonly uses u32 positions, checked
array indexing, explicit shifts and wrapping arithmetic. The Rust encoder
generated lzcnt and byte swaps. The original Proverb encoder computed a
bounded integer logarithm with comparisons and shifts. The test cannot
assign an exact percentage to the compiler.

## What changed

* The original [decoder](inflate.prvb) checked each match, then copied
  forward one byte at a time for distances above one. LLVM generated a
  loop with multiple paths for sizes and possible overlap. The new
  [copy routine](copy.prvb) reads 16 bytes into a temporary before
  storing them. When distance is at least 16 the source of **each group**
  is already available. Even a 258-byte match at distance 16 works because
  the next group may use the one just written. At distance 15 the first
  load would read one byte before producing it.
* A fast copy can use up to 15 bytes **past the logical match within the
  caller's output capacity**. The returned length alone describes the
  valid output. Slack is scratch and callers cannot rely on its contents.
  Tight outputs, short distances and positions near the array end retain
  the exact forward copy. The 258-byte maximum and 15 bytes of slack
  bound the indices before the loop. LLVM 23 collapsed both small loops
  and the temporary to an unaligned 128-bit load and store (vmovdqu).
  The source contains no platform intrinsics. The execution evidence is
  specific to this x86-64 host.
* Distance decoding now shifts the existing word directly by the length
  code and its extra bits. For stored blocks the 65,535-byte maximum lets
  the common path check bounds once. The checked byte loop still handles
  the tail near the buffer limit.
* The [encoder](deflate.prvb) prepares fixed literal, length and distance
  tables once per call. For distance minus one above 255, dropping the low
  seven bits preserves the leading two bits and therefore the code. The
  original value supplies the extra bits. Encode a match in one operation
  using at most 13 length bits, 18 distance bits and 7 leading bits from
  the preceding byte. Five bytes suffice. This moves work out of the loop
  without changing the match search or compressed representation.

## What to try next

1. **Catch zlib-rs on decode.** The two tables alone clear 256 KiB per call.
   Try a small first-level table with secondary entries for long codes,
   and compare build time and decoding time separately on many small blocks.
   The zlib-rs hot path reuses a bit buffer, handles runs of literals and
   uses wide copies where capacity and overlap permit. Its assembly here
   included variable shifts, bit extraction and 256-bit moves. Isolate
   each change, including the cost of short-distance overlap. Require
   no regression on exact output capacities.
2. **Compare encoders at equal output size.** Add bounded multi-candidate
   search, lazy matching and dynamic Huffman costs. Measure a curve of
   throughput against bytes produced. For incompressible input test
   selecting stored blocks early. Include small inputs where table setup
   is expensive.
3. **Approach Rattle.** Its [faster decoder](https://github.com/anthropics/rattle/tree/main/rattle/examples/zlib)
   combines two literals or an entire match in a table entry and applies
   either without a branch on the kind. That changes the dependency chain.
   Simply trying several dependent lookups per load did little here.
   Start by checking every expanded table entry against a scalar stepper
   for bits consumed, bytes emitted, invalid entries and end markers.
   Keep a checked fallback for partial input, insufficient output space and
   incomplete codes. For compression Rattle also plans backwards over 4 KiB
   regions at higher levels.
4. **Measure before reaching for assembly.** In Rattle's [published study](https://github.com/anthropics/rattle/tree/main/rattle/examples/zlib/benchmark)
   the faster variant reached 1.51× libdeflate on warm held-out decoding
   and the assembly variant 1.56×. The gap between those variants is
   much smaller than the gap from the reference algorithm. Rattle itself
   was not run here. Its geometric means, profiles, CPU, file mix, library
   versions and process reuse differ. Use a common harness and fresh
   held-out corpus before claiming parity.

## Correctness

The driver elaborates, checks Core and erases the assembled programs.
The same [private adapter](adapter.rs) exposes one existing entry. No
compiler or trust-model change is involved. This checks local obligations.
The implementations lack Rattle's end-to-end proof against a specification.

The study checks the current and previous decoders, matched Rust, two
experiments and the scalar control. A constructed fixed-code block after
a stored history covers 13 distances by 11 lengths, six output limits
and every byte truncation of the final block. A sentinel detects writes
past the supplied limit. Near-capacity tests reach the full 2 MiB output.
Poisoning the whole buffer before each test matters. Without it, leftover
output hid a deliberately incorrect distance threshold. With it, allowing
15 instead of 16 failed at distance 15, length 16, slack 15.

For both current Proverb and matched Rust, 1,000 generated round trips
and 4,000 single-bit changes compare against system zlib. Another 1,000
generated inputs and all 16 timed inputs check bit-for-bit encoder identity
across previous Proverb, current Proverb and matched Rust, in both formats.
The output check for independent library encoders is successful decoding
to the original bytes. Every timed zlib decoder must reject a bad checksum.

## Reproduce

Use the [stream prerequisites](README.md#reproduce) and a checkout containing
commit f85c9a3ce3ef3a934b21f678949850eb45fac6fc. The [runner](codec_study.py)
reads its sources with git show and rebuilds them under the same compiler.
From the root with LLVM 23 selected, adjust the driver path if using a
custom Cargo target directory. Select an available CPU.

```sh
(cd compiler && cargo build --locked --release -p proverb-driver)
python3 perf/runtime/streams/codec_study.py --driver compiler/target/release/proverb \
  --cpu 2 --rounds 21 --trials 1000 > /tmp/codecs.csv
python3 perf/runtime/streams/summarize.py < /tmp/codecs.csv
```

For the Canterbury repeat add `--canterbury-only` and use `--cpu 1`.
The recorded repeat reused the primary binaries.

Same EPYC 9V74 host, LLVM 23.1.5, rustc 1.100.1, miniz_oxide 0.9.1,
zlib-rs 0.6.10, system libdeflate 1.23 and zlib 1.3.2 as the first
study. All decoders get identical level-6 zlib-generated streams. Peer
encoders use level 1. Each trial includes codec setup. Inputs and buffers
stay warm. CPU time includes the foreign call. The runner shuffles peers
within each round and checks results outside the clock.

For each round, divide batch CPU time by calls, then sum across the 11
Canterbury files. Rates use 2,810,784 uncompressed bytes divided by the
median summed time. Relative speeds use the median paired peer time
divided by Proverb time, so rates and ratios can differ slightly. Extra
inputs are excluded from this sum. They cover Twitter JSON, the first
MiB of CITM, pseudo-random bytes, a five-byte period and a 256-byte period.
These were added after the initial trials. The random input also motivated
the stored-block improvement, so these are diagnostic cases. A separate validation set is still needed. Small differences can change sign on this VM.
