# Integer ranges, impossible branches and enum dispatch

## What got faster

**LLVM 23 spent 26.9% less time on a weighted histogram and 34.9% less
on a proved unwrap loop.** These compare the same Proverb source before
and after the compiler changes. The sieve and Collatz rows compare source
variants built with the same final compiler.

| Native LLVM 23 | Control | Median before | Median after | Paired time change | Faster rounds |
|---|---|---:|---:|---:|---:|
| Weighted histogram | Previous compiler | 415.16 ns | 290.53 ns | −26.9% | 13/15 |
| Proved unwrap | Previous compiler | 392.53 ns | 257.49 ns | −34.9% | 15/15 |
| Sieve, inner index widened | Odd sieve | 12.81 µs | 12.21 µs | −4.8% | 12/15 |
| Sieve, pointer-width throughout | Odd sieve | 12.81 µs | 9.54 µs | −27.0% | 14/15 |
| Collatz, bounded prefix | Optimized Collatz | 670.14 µs | 610.64 µs | −14.3% | 11/15 |

[Primary samples](records/ranges23.csv) were collected after the other
test jobs finished. An [earlier run](records/ranges23-loaded.csv) overlapped
the differential test and gave −21.9% and −30.2% on the first two loops.
The partial sieve widening regressed 10.8% in that run. Keep it as a probe.
The Collatz prefix saved 15.3% there. Treat the magnitude as provisional
until it repeats on dedicated hardware. [LLVM 19 controls](records/ranges19.csv)
gave −19.2% and −34.2% on the same two compiler probes. Each comparison
holds the LLVM version fixed.

All 25 existing Proverb kernels produced identical release `.text` on both native and portable targets
against 90387e43b with LLVM 23 held fixed. The two focused loops expose
information the suite rarely needs. Treat them as regression probes. There
is no new suite-wide speedup or Rust/C ranking here.

* [Weighted histogram](proofs/bins.prvb) reads a bin, narrows the index
  to an 8-bit label and adds that label to the weight. The loop proves
  `slot <= i` across both updates. The read proves `slot < 256` on that
  path. LLVM 23 removes eight byte extractions from the unrolled code.
  Native `.text` falls from 721 to 635 bytes.
* [Proved unwrap](proofs/option.prvb) calls a fallible encoder. Its
  postcondition guarantees `Some` for this loop's bounded index. The
  original loop retained four branches to a failure path per unrolled
  body. Keeping `unreachable` alone left a branch to the invalid-tag
  handler. Checking validity independently lets LLVM prove that both
  failure paths disappear after inlining. There is a size cost from
  further unrolling, 292 to 412 bytes of native `.text`.
* [Sieve](proofs/mark.prvb) widens just the inner marking index. After
  every advance Core proves `j < 2^32` from `len <= 16384` and
  `step <= 181`. The existing [whole pointer-width loop](sieve/usize.prvb)
  remains preferable. A compiler transform must also preserve wrap
  behavior at the last increment and any observations after the loop.
* [Collatz](proofs/prefix.prvb) proves a bounded prefix for starts 2 through
  100000. For an odd start the first fused step lands above the start, so
  it cannot hit the cache. Two fused steps take `4k+1` to `3k+1` in three
  individual steps or `4k+3` to `9k+8` in four. The elaborator checks a
  bound of 225008 after each branch. Later trajectory values, step counts
  and totals still use overflow checks and the original sentinel.
  This is a source experiment. The proof covers the prefix only.

## Twelve opportunities, in priority order

The [follow-up evaluation](OPPORTUNITIES.md) records a decision for each
row, including dynamic slices and proved signed conversions added later.

The [inlining and loop unrolling milestone](INLINING.md) tracks how these
facts change the work inside hot loops compared with Rust.

[Raw sites](records/range-sites.csv) count static patterns in unoptimized
LLVM IR for the 25 suite entry points. [The script](proofs/census.py)
follows direct calls from `bench`, counting each function once per kernel.
Counts overlap. A comparison may have no usable proof and a cold path can
have many sites. Dynamic frequency, proof availability and performance
each require separate checks. The suite has little enum coverage, so the
enum row uses a separate lexical count including comments and definitions.

| Rank | Fact and evidence | Candidate sites / kernels | Status and expected use |
|---:|---|---:|---|
| 1 | Fixed-array index below length, ordered slice endpoints | 118 / 16 | Emitted on the actual index load. Remove masks and redundant tests. |
| 2 | Impossible control flow, including a contradictory match arm | 473 occurrences of `match` across 21 of 36 std files, 6 of `unreachable(` across 4 | Preserve Core `absurd` and split binary tag checks. Covers proved unwraps. A match alone supplies no proof. |
| 3 | Byte offset fits the signed object size | 110 / 14 | Emit no-wrap multiplication for fixed layouts. Count only constant strides above one. Helps address arithmetic. |
| 4 | Shift count below value width | 27 / 16 | Emit literal shifts directly where permitted. Keeps large-count handling and checked left-shift overflow. No release win observed on the suite. |
| 5 | Constant upper bound from a contract or branch | 75 / 25 | Next, carry a checked interval on an immutable scalar use. Start with the mask and comparison patterns above. Excludes generated array tests. |
| 6 | Index below a dynamic length | 31 / 13 | Pair the index with the same length value, including slice metadata. Discard evidence on mutation. Enables test elimination in slices. |
| 7 | Monotone induction and a bounded last step | 65 / 19 | Use the final increment proof for trip counts and vectorization. Counts unsigned no-wrap unit steps. |
| 8 | Narrow loop variable feeds a wider index | 12 / 6 | Check all uses and exits before widening. Plain 32-to-64 extensions are a proxy. Compare the two sieve shapes above. |
| 9 | A conditional overflow result is always false on one edge | 7 / 6 | Specialize the proved edge and keep the other result and flag. Target Collatz after the prefix. |
| 10 | Narrowing preserves the sign or the zero high bits | 8 / 5 | Already used for proved conversions. Extend to wrapping conversions only with independent range evidence. Counts all truncations. |
| 11 | Valid alignment and byte extent | 85 / 16 | Start with local allocations of at least 100 bytes. Propagate actual alignment through constant offsets to aid vector loads. |
| 12 | Disjoint copies and read-only borrows | 61 moves / 22, 29 calls / 10 | Start with the IR's explicit nonoverlap guarantee for CopyBytes. Separate overlapping moves. Pointer-first calls need independent write and escape summaries before adding attributes. |

## Correctness boundary

* [The lowering policy](../../compiler/crates/backend_llvm/src/facts.rs)
  uses the fixed layout and Core's projection checks. Element bounds are
  strict. Endpoints may equal the length, including an empty tail. The
  bound applies to the SSA value used for that projection. Type lookup
  never evaluates a destination index before a potentially effectful RHS.
  No facts are cached by variable name or across calls.
* Zero stride, empty arrays and dynamic slices receive no array assumption.
  The object-size check bounds integer offsets and differences. It gives
  no `inbounds`, dereferenceability or alias promise. Unsupported shifts
  retain their original checked or wrapping semantics.
* Only a checked proof of False makes a branch impossible. Rust and Lean
  erasure both preserve the distinction from an explicit abort. For a
  concrete two-variant match the verified arms cover tags 0 and 1 exactly.
  Test `tag < 2` before dispatch, even if one arm is impossible. Other
  arities retain a switch. There is no unconditional tag metadata on
  memory, no recognition by method name and no inference from panic paths.
* [Driver tests](../../compiler/crates/driver/tests/build_commands.rs)
  inspect LLVM IR and run dev and release. They include one-past slicing,
  a rejected one-past read, a shift by the type width, an unproved unwrap,
  a two-way match, a proved impossible arm and a real abort. Removing the
  extra endpoint value or allowing a direct shift by the width each breaks
  the corresponding policy test.

## Reproduce

Use Linux x86-64 and [select LLVM 23](../../README.md#llvm-setup). Build
release drivers at 90387e43b and d0b07d6e8 in separate directories.
Run from the repository root. An isolated invocation without `--before`
checks answers only, as in the runtime workflow.

```sh
python3 perf/runtime/proofs/census.py "$AFTER" > sites.csv
python3 perf/runtime/proofs/ranges.py "$AFTER" --exhaustive
python3 perf/runtime/proofs/ranges.py "$AFTER" --before "$BEFORE" --cpu 0 > timings.csv
python3 perf/runtime/run.py --proverb "$AFTER" --target-cpu native --validate-only
```

For the LLVM 19 control set `PROVERB_LLVM_LIBRARY` to the LLVM 19.1.7
shared library for both drivers and rerun the timing command.

The [runner](proofs/ranges.py) rebuilds each binary and checks all four
timed inputs plus boundary cases before timing. For bins the independent
oracle sums weights and labels directly, with no array. For option it
sums the cursor without constructing an enum. The other probes use the
suite answers plus out-of-domain inputs. The optional exhaustive pass
checked every sieve input from 0 through 32768 using trial division and
every Collatz input from 0 through 100000 using Python integers and
individual steps without caching. Each process checks its timed
checksum. One warmup round precedes 15 seeded, shuffled rounds pinned to
one CPU on a shared AMD EPYC 9V74 VM, Rust 1.100.1's LLVM 23.1.5, native
target. Ratios use the median of per-round ratios to the first row in
each group. Separate medians can give a different ratio. Keep timing
thresholds out of CI.
