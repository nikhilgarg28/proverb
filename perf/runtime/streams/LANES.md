# Which facts unlock the handwritten loop?

Two different answers came out of these ten kernels. For early exits,
LLVM 23 already has the loop transformation. It needs permission to read
ahead. For mixed-width indexing, the shared planner can preserve a
mathematical relationship LLVM misses. Both changes leave instruction
selection and vector width to LLVM.

## Results

Median ns per call, rounded for longer workloads. Speedup is the
median paired old/new time. Gap is the median paired new/assembly
time, where 1 means parity. These differ from ratios of medians.

| Kernel | Old | New | Rust | GCC | Assembly | Speedup | Gap |
|---|---:|---:|---:|---:|---:|---:|---:|
| Candidate match | 32.22 | 4.31 | 4.20 | 29.75 | 3.86 | 8.10× | 1.08× |
| Empty slot | 30.36 | 3.92 | 4.03 | 30.50 | 3.47 | 7.53× | 1.18× |
| Candidate, short | 9.50 | 8.47 | 8.69 | 9.53 | 3.21 | 1.14× | 2.50× |
| Empty slot, short | 9.67 | 8.97 | 9.59 | 9.87 | 3.05 | 1.15× | 3.02× |
| Mixed-width ring | 1436174 | 21637 | 1553857 | 1528617 | 13658 | 67.56× | 1.50× |
| JSON punctuation | 71027 | 65322 | 144843 | 3304949 | 30607 | same | 2.24× |
| Eight-digit records | 44964 | 46688 | 43104 | 273350 | 13039 | same | 3.39× |
| CSV delimiters | 44622 | 42307 | 89428 | 1354847 | 17722 | same | 2.40× |
| Non-ASCII bytes | 32367 | 38988 | 52251 | 57941 | 20413 | same | 1.94× |
| Base64 membership | 49038 | 47339 | 258330 | 48410 | 23377 | same | 1.90× |
| Image row | 837 | 870 | 934 | 16351 | 521 | same | 1.68× |
| Byte dot product | 19426 | 19636 | 21356 | 22750 | 20637 | same | 0.98× |

“Same” means byte-identical old and new objects. Timing differences there
illustrate noise on the shared host. The large C differences reflect
these specific scalar sources and GCC 14.2, especially its branchy
classifiers. They are not upper bounds for C. Rust 1.100.1 and Proverb
use LLVM 23. All peers ran on the same AMD EPYC 9V74 host.

[Raw measurements](../records/lanes-runtime.csv) use 21 shuffled rounds
after warmup with a pinned thread and [native batches](lanes/batch.c).
Every implementation must match a Python oracle before timing, including
length zero and vector boundaries. Search batches mix 12 hit positions
including no hit at logical lengths 258 and 256. The short controls vary
length from 1 to 63, usually with no hit. Other batches mix six lengths
from 1024 to 2 MiB (64 KiB for image), rounding digit lengths down to
whole records. The ring capacity is at least the input length. External
arrays are initialized and disjoint. The checksum includes every call.

### Does the synthetic mix predict real inputs?

The [replay](lanes_replay.py) reconstructs candidate pairs using the
encoder's three-byte hash, one recent position per bucket, 32 KiB
window and greedy advance. Two copies of each file let all peers read
the two suffixes without aliasing. A mismatch at k returns k. Each call
has a full 2 MiB initialized extent from both starting addresses. Across
11 Canterbury files, 367,299 of 462,705 candidates matched fewer than
eight bytes and 460,556 matched fewer than 64. The available lookahead
is usually much larger than the match. This is why a short *match*
behaves differently from a short *buffer*.

| Corpus kernel | Old ns | New ns | Rust ns | GCC ns | Assembly ns | Gap |
|---|---:|---:|---:|---:|---:|---:|
| Candidate match | 11.26 | 3.87 | 4.49 | 10.86 | 3.01 | 1.29× |
| JSON punctuation | 79452 | 74355 | 170852 | 791094 | 30631 | 2.48× |
| Non-ASCII count | 22048 | 22400 | 45793 | 40422 | 12187 | 1.88× |

[Replay samples](../records/lanes-replay.csv) weight files by their
candidate counts within each round, or equally for six JSON fixtures.
Match speedup was **3.06×** overall and 1.54–3.89× across files. This
isolates comparison from byte zero. The full encoder also has an existing
word prefix, hash updates, same-buffer offsets and code emission.
The replay cannot establish an end-to-end DEFLATE gain. JSON fixtures
include two real documents, three generated documents and a truncated
one. Both JSON scans kept identical machine code across the change.

## What the assembly taught us

### Stop on the first difference or empty slot

The [DEFLATE candidate](lanes/lz.prvb) returns the first unequal byte
or the input length. The [probe](lanes/probe.prvb) finds a zero control
byte. Rust's iterator version loads 64 bytes, tests a mask and resolves
the first hit. Proverb had two loads, a byte compare and two branches
per iteration. A valid scalar execution can exit after byte zero. From
plain pointer arguments LLVM cannot infer that byte 63 is safe to load.

In a temporary adapter I tried three signatures on the same bodies.
Aliasing and capture attributes alone left both loops scalar. Readable
extent alone produced wide loads, as did the combination. The
[production change](../../../compiler/crates/backend_llvm/src/abi.rs)
exports `dereferenceable(N)` on eligible internal release definitions.
It uses the checked borrow of a live, nonempty fixed array of unsigned
bytes. N comes from the type. The permission is independent of the
number of bytes the scalar algorithm would inspect. A shared borrow
can overlap another shared read. No new alignment is promised.

The export is confined to the existing sealed executable path and its
plain leaf signature checks. No raw pointers, arbitrary serialized IR,
C exports, slices, nested representations or empty arrays qualify.
Tests cover shared and mutable parameters, a missing seal, a non-leaf,
a different element type and a zero-sized argument. This is a backend
attribute. No new speculative load operation was needed in shared IR.

With that change the native match loop loads two ZMM registers, uses
`vpcmpneqd` and `kortestw` to skip an equal block, and recomputes a byte
mask on a mismatch. The probe uses `vptestnmb`. Like Rust, LLVM reduces
a vector of positions on the hit path and uses a scalar tail. The
[handwritten loop](lanes/kernels.S) instead uses the byte mask directly,
`kmovq` and `tzcnt`, with masked tail loads. This distinction matters
on short searches. Baseline x86-64 also changed from scalar to
`pcmpeqb` and `pmovmskb` on both loops.

### Keep exact orders through conversions

In [ring](lanes/ring.prvb), the loop supplies `i < n` and the contract
supplies `n <= capacity`. Both operands of the remainder are converted
to usize. The previous planner lost the order at those conversions.
The [shared rule](../../../compiler/crates/erase/src/chapter13/body/plan.rs)
copies facts only for unsigned conversions that preserve the value.
Widening is exact. Narrowing needs checked exactness or an existing
strict bound below 2 raised to the destination width. This uses the
resolved target width. A potentially lossy truncation blocks the rule.

The existing normalized-coordinate rule can then replace the remainder
by the index. Native code went from nine static divide instructions
in the unrolled loop and tail to none. LLVM widens bytes with
`vpmovzxbd` and adds them with `vpaddd`. The handwritten sum uses
`vpsadbw` against zero to perform groups of eight byte sums. Baseline
x86-64 also lost the divides. Rust and C keep the modulo operation in
their sources. A programmer who knows the contract could also use
direct indexing in either language. This extends the earlier
[direct indexing experiment](../PLANNING.md) across casts.

For [image](lanes/image.prvb), `i < n <= 65536` means that `i >> 16`
is zero and `i & 65535` is i. The planner can fold both instructions.
The original LLVM pipeline reached the same object on this example.
There is no measured speedup for this rule. The negative controls
allow 256 through an eight-bit mask or use a mask with a missing bit.
[Lean](../../../lean/PlanningBounds.lean) checks the arithmetic under
explicit hypotheses. The checker establishes preconditions before
planning. The planner creates no new proofs. Connecting the Rust
implementation and the LLVM memory contract to a formal semantics
remains open.

### Where further facts would and would not help

* **JSON and CSV.** These count structural candidates including those
  inside strings. They do not establish quoting or syntax. Proverb
  already vectorizes, but turns comparison masks into integer lane
  counts and reduces them. Assembly folds square and curly brackets
  with bit five, compares two bracket values, comma and colon, then uses
  mask OR and scalar popcount. CSV counts comma, newline and quote.
  The remaining opportunity is comparison-mask reduction. The integer
  sum is bounded by length. No checked JSON grammar fact is required.
* **Eight-digit conversion.** LLVM deinterleaves bytes with
  `vpermt2b`, widens and multiplies in 32-bit lanes. The handwritten
  version subtracts ASCII zero, uses `vpmaddubsw` with [10,1],
  `vpmaddwd` with [100,1], narrows four-digit groups, then uses
  [10000,1]. True digits give intermediate maxima 99 and 9999,
  making saturation and narrowing exact. The benchmark generates valid
  groups of eight. The Proverb signature does not establish that every
  byte is a digit. An optimizer cannot use this harness promise. A
  useful future fact would bind the digit range to every element of
  an unchanged validated region. Any intervening write would need to
  invalidate it. A single successful byte comparison is insufficient.
* **Base64 and ASCII.** Counting alphabet members or bytes with a high
  bit set is only a component of decoding or UTF-8 validation. Assembly
  uses two unsigned interval tests and two equalities for Base64,
  or `vpmovb2m` for non-ASCII, then popcount. These are also examples
  of the mask reduction opportunity. The available proof concerns the
  number of results, with no guarantee about input byte values.
* **Matrix inner product.** Both the native Proverb loop and assembly
  zero-extend bytes to words before `vpmaddwd`. A signed saturating
  byte multiply-add would be incorrect for arbitrary inputs. The
  accumulation wraps at 32 bits. This permits reassociation. A proof
  of no overflow for one evaluation order of exact arithmetic would
  require more care.

## Costs and controls

| Stage | Old | New |
|---|---:|---:|
| Erase and link ten kernels | 458 µs | 402 µs |
| LLVM for ten kernels | 250.28 ms | 256.06 ms |
| LLVM match | 16.23 ms | 20.67 ms |
| LLVM empty slot | 16.60 ms | 19.37 ms |
| LLVM ring | 25.46 ms | 25.47 ms |
| LLVM image | 20.77 ms | 20.43 ms |

[Erasure records](../records/lanes-erase.csv) use 25 rounds per program
after checking and indexing. The planner skips operand lookups for
arithmetic with no applicable rule. In separate processes, the 52 earlier
roots took 11.81 and 8.68 ms, while most individual small kernel medians
differed by under 1 µs. These runs were sequential with varying host
load. They do not establish a planner speedup. The medium reference
benchmark recorded in perf/log.jsonl went from 66.83 to 64.37 ms for
one-thread erasure and 43.65 to 32.21 ms for parallel erasure.

[Backend records](../records/lanes-cost.csv) cover 11 shuffled rounds.
Sum lowering, verification, optimization and object emission, counting
packing once inside lowering. Take the median of round totals. The
observed increase was 2.3% by ratio of medians. Vectorized search has
a compile cost. Timings also moved for unchanged objects. This is not
an end-to-end build estimate.

Re-emitting the [prior planning set](../PLANNING.md) gave identical
Full IR and native objects on all 52 inputs, including 43 external
kernels, four applications and the prior five probes. Those adapters
use raw entries. The ten new comparisons explicitly test the private
borrow ABI. The cross-width test failed on the previous compiler.
Removing the bound, using lossy truncation or allowing 257 through the
upper bound keeps the relevant computation. No new proof search or
benchmark-specific compiler pattern is involved.

## Reproduction

Use Linux x86-64 with AVX-512F/BW, AVX2, BMI2, TZCNT and POPCNT,
LLVM 23, a recent Rust toolchain and GCC. Build the planning example
at a244a2deb and at this revision in separate target directories.
Set OLD and NEW to the two absolute paths. The adapters build against
the current tree. Use an allowed CPU and a fresh output directory.

```sh
(cd compiler && cargo build --locked --release -p proverb-testkit --example planning)
python3 perf/runtime/streams/lanes.py --old "$OLD" --new "$NEW" --cpu 2 --out /tmp/lanes
taskset -c 2 python3 perf/runtime/streams/lanes_replay.py --out /tmp/lanes --cache /tmp/corpora
python3 perf/runtime/streams/lanes_summary.py /tmp/lanes
(cd lean && lean PlanningBounds.lean)
```

The [runner](lanes.py) uses the [measurement example](../../../compiler/crates/testkit/examples/planning.rs)
and [stream adapter](adapter.rs). Its test-only external wrapper owns
two complete disjoint initialized buffers. It applies the compiler's
private parameter attributes and strips just the new extent for the old
control. This is an explicit test ABI. Ordinary raw entry points retain
their conservative behavior. Disassemble the .o files and the three
peer libraries with `objdump -d -Mintel`. The harness saves optimized
LLVM IR and disassembly for each Proverb kernel.
