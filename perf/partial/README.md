# Checking staged record initialization

The programs isolate the cost of checking slot writes inside a derived
product. Both finish and reopen the record before reading it. In
[packet](packet.prvb) the two array elements are written in reverse
order. In [combo](combo.prvb) two tuple writes precede two array writes.
These programs stress the terms that describe field updates. They do
not measure execution of the generated program.

The original comparison used two development drivers built on the same Linux VM
with the following command from `compiler/`.

```sh
cargo build --locked -p proverb-driver \
    --config 'profile.dev.package.proverb-elab.opt-level=0' \
    --config 'profile.dev.package.proverb-driver.opt-level=0'
```

The current harness also collects [release stage timings](#what-costs-time-during-checking).
Save each driver in a different directory alongside its own sysroot.
An absent sysroot is built during warmup. Run from the repository root.

```sh
python3 perf/partial/compare.py --before /tmp/before/proverb \
    --after /tmp/after/proverb --output /tmp/checks.json
```

The script warms both sysroots and then runs each program with the new,
old, old and new drivers, checking the exit code on every invocation.
The [raw samples](checks.json) include the executable hashes, elapsed
time and child CPU time. They compare the checked array-field driver
built before the snapshot refresh in bd39d6d3 with the interning changes
in 385ec388. Each sample includes process startup and loading the library.
Concurrent builds and tests affected elapsed times.

The checker used to expand the old snapshot at every
unchanged field. A case on that field could duplicate the expanded tree
again. The new lowering uses the same pair constructors and projections
but shares already interned terms within the current scope. A lambda
body gets a separate cache. A test compares the exact kernel term with
tree lowering and checks that an ill-typed update is still rejected even
after its field is overwritten.

## Measurements

The runs use the same AMD EPYC 9V74 VM. The [second set of
samples](checks-repeat.json) was collected concurrently using the same
drivers, order and byte-identical input files at a different path. These
are two small batches under shared load. The table pools four warm checks
per driver and reports the median process CPU time in seconds.

| Program | Before | After | Time ratio, before / after |
|---|---:|---:|---:|
| Packet with array | 2.89 | 1.65 | 1.75× |
| Tuple and array | 45.99 | 16.45 | 2.80× |

The small example still costs seconds. These probes measure development
builds of the checker with unoptimized elaboration. Neither the absolute
times nor the ratios predict release runtime speed. As an independent
correctness check the release builds of the two programs returned 4 and
7 respectively on C, Cranelift and LLVM.

## Checking constant subscripts

For an access at a literal index the compiler can solve the closed bound
before expanding any previous writes. It still builds a proof for the
kernel to check. The tag and the value stored at the index remain separate
obligations. Bounds alone cannot justify a read or a conversion.

The [additional samples](checks-aggregates.json) compare 6e2109fd
with the literal-bound and array-update proof changes. The runs used
the same VM and development driver settings as above, with the standard
library already built. Each figure is the median of two child CPU times.
Other builds were running. These samples predate the separate change
for locally declared opaque record elements, which neither program uses.

| Program | Before | After | CPU time reduction |
|---|---:|---:|---:|
| Packet with array | 1.888 s | 1.593 s | 16% |
| Tuple and array | 14.352 s | 9.540 s | 34% |

For a payload equality the checker rewrites the array read inside the
original comparison of logical models. This works for a scalar, where
the comparison can project the underlying number, and for a slot,
where it must also preserve the tag. The driver tests require both
the updated value and the unchanged value at the other index. Changing
either equation fails the check.

## Filling a pair

[The builder](filling.prvb) uses two slots, a length, and a separate
checked step at each index. The code is generic over copyable payloads.
The second step preserves the exact snapshot of the first. The final
step gets the two payloads in order through the ordinary checked
`finish` call. The example returns 27 on inputs 2 and 7. The driver
tests change the order, repeat a write, finish too early, and falsify
each field's postcondition.

The two explicit steps allow each claim to mention one literal index.
Generalizing this example to an arbitrary length needs const parameters
in the Chapter 13 pipeline and a proof of the prefix and suffix across a
dynamic write. The Lean model proves the prefix invariant for all lengths.

## What costs time during checking

A warm check of [combo](combo.prvb) with an optimized compiler at
f86b4eeb spent 5.80 of 6.46 seconds in `chapter13-check`. This includes
elaboration of proofs and checking them. The front end of Chapter 13 took
3 ms and ordinary type checking took 87 ms. The driver did not emit
machine code.

A separate breakdown of that invocation comes from native stack samples
taken every 5 ms of process CPU time on Linux. Of 1,255 samples, 1,084
had a proof search frame. Within those, 947 were constructing or
interning kernel terms, lowering models or checking context entries.
Another 65 were elsewhere in the kernel, 14 in other term operations
and 58 in the rest of search. These are stack classifications, so
compiler inlining and the sampling interval limit the precision.
The 58 include work other than selecting proofs. This profile does
not measure a change in the number of candidate proofs over time.

A field write preserves the old values of the other fields. Rebuilding a
tree for each of those fields duplicates the previous writes. The cost
compounds when a slot tag or a payload equation refers to that tree
again. The checker now uses the shared term directly both when adding a
definition to the proof context and when computing the model of a union.
Each binder gets a fresh table because a variable can have a different
index inside a binder. The kernel still checks every domain and every
represented definition, including ones the current goal does not use.

Build both compilers with `cargo build --release --locked -p proverb-driver`
from `compiler/`, keeping the executables in separate directories. From
the repository root, run

```sh
python3 perf/partial/compare.py --before /tmp/before/proverb \
    --after /tmp/after/proverb --batches 2 --output /tmp/release-checks.json
```

The script now requests the release profile and LLVM on the `check`
command. Each invocation reports its own stage timings. No application
is linked or run. A [tiny control](control.prvb) that returns a constant
includes process startup and loading the standard library. The earlier
development samples above used the default dev profile. Each batch uses
the same order as those measurements.

[Release samples](checks-release.json) on the same EPYC VM compare
f86b4eeb with 3c9b1b0d. Each column reports the median of four warm
checks per driver. Other builds and tests were running. CPU time sums
user and system time across workers. The stage column measures elapsed
time, so subtracting it from process CPU time would be misleading.

| Program | Process CPU before → after | Elapsed before → after | Chapter 13 elapsed before → after |
|---|---:|---:|---:|
| Constant | 0.415 → 0.430 s | 0.292 → 0.322 s | 4.3 → 4.7 ms |
| Packet | 1.052 → 0.639 s | 0.943 → 0.546 s | 660 → 247 ms |
| Tuple and array | 6.721 → 1.247 s | 6.621 → 1.137 s | 6,229 → 812 ms |
| Two-step builder | 0.683 → 0.623 s | 1.376 → 1.067 s | 532 → 422 ms |

On the combined example the same profiling method found 46 of 215
samples in lowering or context work under search after the change.
The largest improvement is on the program that repeatedly updates
nested aggregates. Even the control uses about 0.4 CPU seconds while
the Chapter 13 stage itself takes under 5 ms. Improving that fixed cost
calls for measuring the driver's cache and library loading paths.

The `package` control in [the compile-time log](../log.jsonl) measures
a different workload. It repeats the litmus corpus 200 times, including
rejected inputs, for 99,600 files and 995,800 source lines. Its
`elab` stage invokes `proverb_elab::elaborate`. Sampling a one-worker
`xtask bench-one target/bench/package elab 1 once` on the same optimized
compiler gave 10,287 samples inside elaboration. Of those, 27.6% included
logical method lookup and 24.0% included receiver matching. These
overlap. None contained the Chapter 13 search frames counted above.
`Traits::bound_traits` scans implementations and constructs candidate
receiver patterns. An index by receiver type would still have to include
generic implementations and preserve ambiguity diagnostics.

## In-place construction

[The mutable version](in_place.prvb) exposes one `push(&mut self, x)`.
It branches on the current length and delegates to a checked step for
each literal index. The contract records the new length, which slots
are full, the value just written and the preservation of the previous
value. The caller can push twice and finish. The driver tests reject
a third push, an early finish, a wrong step and false length and
payload equations.

For `final!(self).data[0]`, taking the model of the whole record first
would give the prover a list and lose the array's fixed bound. The
compiler projects an in-bounds literal element from the final snapshot
before computing its model. It can also project scalar fields such as
`len` without modeling unrelated arrays. A user-defined model can
change the interpretation of a field, so the optimization applies only
to structural paths. The root still needs an exclusive borrow.

This proves each method's contract. The checker cannot yet derive an
additional caller contract that simply states both concrete output
values after two pushes and a finish. The example checks the final
tags and computes the result at runtime. The [release code comparison](../runtime/SLOTS.md#two-in-place-pushes)
also tests the calculation with variable inputs.

## Conversion instructions

On Linux x86-64, run the following with GNU binutils on the path.

```sh
python3 perf/partial/forward.py compiler/target/release/proverb
```

The script checks 23 structural controls and [a separate linear
receipt](steps.prvb) on each backend. The receipt is created, borrowed,
transferred and consumed around a wrapping addition. In the x86-64
release objects both versions of the addition occupied 9 bytes on
LLVM. On Cranelift each had a 25-byte entry point and a 27-byte body.
All 48 comparisons matched, including the relocation checks. This
example measures the cost of erased steps in a runtime function.
It exercises no heap access.

[The source](forward.prvb) compares scalar, two-field and two-element
round trips with direct code. It also compares opening a single slot
with constructing its full variant and passing both to the same consumer,
and finishing a full slot with returning the input. There are also isolated record conversions. The consumers
perform arithmetic so the identity analysis cannot remove them. The
generic test instantiates a type parameter at `u32` in a release build.
The three rows cases exercise a two-element array of `Generic<u32>`
through type aliases. The opening control constructs the slots directly
and calls the same consumer. The finishing and round-trip controls
construct the two whole records and use the same subtraction.
The three associated type cases pass an opaque pair through generic
functions constrained by `T: Partible<Partial = Slot<T>>`. Each side
passes its result by value to the same consumer.
The three symbolic cases check the conversion at `T: ?Discard` and
`const N: usize` before specializing the caller to two `u32` values.
Opening and finishing use separate functions. A third function checks
the round trip without an intermediate function contract.

The script compares the exact bytes within each ELF symbol, excluding
alignment between functions. For Cranelift it follows the export wrapper
and checks the implementation as well. The single consumer relocation
must agree in both opening bodies. The 32-element array occupies
128 bytes. Cranelift copies it once even in the direct control. For this
case the script permits a single `memmove` relocation and compares its
exact offset, kind and target. Each associated type case also checks
the identical consumer relocation. Other round trips and isolated finishes
must be free of relocations. Running this probe with the
earlier driver from `661675bc` catches a remaining call in the Cranelift
leaf case.

| Case | Cranelift wrapper + body, bytes | LLVM, bytes |
| --- | ---: | ---: |
| Single slot round trip | 25 + 23 | 8 |
| Two-field record round trip | 32 + 80 | 9 |
| Two-element array round trip | 32 + 71 | 9 |
| Open and pass to consumer | 25 + 36 | 9 |
| Finish | 25 + 23 | 8 |
| Generic record round trip | 32 + 80 | 9 |
| Empty array round trip | 25 + 23 | 8 |
| Eight-element array round trip | 32 + 140 | 9 |
| 32-element array round trip | 32 + 313 | 9 |
| Finish after filling in a loop | 25 + 138 | 12 |
| Finish after indexed wrapping addition | 25 + 153 | 15 |
| Open record and pass to consumer | 32 + 79 | 9 |
| Finish record | 32 + 80 | 9 |
| Generic record array round trip | 32 + 162 | 10 |
| Open generic record array and pass to consumer | 32 + 158 | 10 |
| Finish generic record array | 32 + 162 | 10 |
| Associated type round trip | 32 + 79 | 10 |
| Open through an associated type | 32 + 79 | 10 |
| Finish through an associated type | 32 + 79 | 10 |
| Symbolic length round trip | 32 + 71 | 9 |
| Open at symbolic length | 32 + 72 | 9 |
| Finish at symbolic length | 25 + 64 | 9 |

At `e98af114` the Cranelift finish and round trip each used 89 bytes
in the body against 79 in the direct version. The nested call allocated
its result local before its input. Sharing storage for immutable
single-definition locals in either order removes the extra stores.
An address taken or a second write still prevents sharing. These
examples exercise specialized code, with the associated type fixed.
They do not measure a shared generic body.

The three generic record array pairs had identical release instructions, including the
consumer call on Cranelift. To time them on an available CPU, run

```sh
python3 perf/runtime/compare_rows.py compiler/target/debug/proverb --cpu 2 --output /tmp/rows.json
```

The adapter supplies two inputs and checks wrapping subtraction at five
edge cases. The runtime harness checks the four rotating inputs and the
checksum on every sample. The table shows medians of nine randomized
samples per executable, pinned to one CPU on Linux x86-64. Each cell
gives conversion and direct control times in ns per call. These numbers
include the adapter, ABI and arithmetic. The driver was a development
build producing release objects.

| Generic record array | LLVM conversion / direct | Cranelift conversion / direct |
| --- | ---: | ---: |
| Open and pass to consumer | 1.61 / 1.75 | 19.76 / 20.98 |
| Finish | 1.92 / 1.75 | 15.77 / 17.51 |
| Round trip | 1.71 / 1.61 | 17.68 / 16.71 |

The [first run](rows-concurrent.json) overlapped compiler builds and
model checks. The [repeat](rows-release.json) used the same executables
after those jobs finished. The variation within identical instruction
pairs makes the machine code the more useful measure of conversion
overhead. Cranelift still does more work for the direct aggregate
itself. The comparison covers concrete specializations of the generic
record at `u32`.

Both loop comparisons finish the array in one function and finish just
the two scalar slots the caller reads in the control. The first writes the
same input into four slots. The second adds the index to that input.
LLVM folds the constant-payload loop and Cranelift keeps the indexed
store. Before `91a92383` the array conversion also copied two eight-byte
words on loop exit. The new path shares the array slot only for a verified
identity assigned once outside branches and loops, with no subsequent
source write or escaping address. The driver tests overwrite each side
of a copied array in turn. The result must be 102 (99 + 3). Sharing storage
in those cases would give 198.

The direct record control binds the same by-value argument to a local.
Inlining its constructor into the call gave the same instructions on
Cranelift with the offsets of two stack slots exchanged. The byte
comparison caught the difference. The check does no normalization of
stack references.

Each row matches its own direct control in release. These probes do not
measure the full builder, dev mode, shared generic bodies or arbitrary
surrounding code. In particular, the Cranelift storage optimization
conservatively declines aliases when a reference may escape or control
flow would require a liveness analysis.

## Quantified construction

[The four-slot example](quantified.prvb) verifies a single indexed
write using a length, full prefix and empty suffix. The constructor
proves every in-range read of the repeated value is empty. An index in
the initial prefix would have to be less than zero. After an update,
the proof splits on equality with the written index and transports
the tag through the corresponding list lemma. All of this logic is
checked at compile time. The program still uses a literal capacity.

To repeat the [two-push compile-time probe](checks-push2.json) with a
warm release compiler, run from the repository root. The final read
forces a concrete instantiation. This probe measures checking only.

```sh
sed -e 's/4usize/2usize/g' -e 's/; 4]/; 2]/g' -e 's/j < 4/j < 2/g' \
    perf/partial/quantified.prvb > /tmp/push2.prvb
cat >> /tmp/push2.prvb <<'PRVB'
fn main() -> u32 {
    let mut b: Filling<u32> = Filling::new();
    b.push(1);
    b.push(2);
    let ys = b.complete();
    ys[0]
}
PRVB
compiler/target/release/proverb check /tmp/push2.prvb --chapter13 \
    --profile release --backend llvm --timings-json /tmp/push2.json
```

Before the search changes, one warm check took 21.20 s, including 20.91 s in Chapter 13.
Skipping unrelated tag predicates before proving their numeric bounds
reduced the measured CPU cost from 49.39 s to 21.24 s in two development
snapshots with release optimizations. Load differed between those runs.
This was the baseline for the repeated call measurements below.
The small two-step builder in the ordinary compile-time comparison
uses separate proofs for each index. It does not exercise this problem.

## Repeated calls on quantified prefixes

The checker first introduces the index and the bound of a quantified
tag test. It specializes the preceding postcondition at that index.
Where the length has changed names, a checked equality transports the
bound. To compare a cursor with a constant, the checker follows one
chain of increments back to its initial value and tries the ordinary
closed comparison. The proof uses the same equality eliminator as
other rewrites. Missing evidence falls back to ordinary search.
No arithmetic or kernel limit was raised.

In a sampling profile of the previous release compiler, 3,497 of
3,688 samples included recursive rewriting. Most came from proving
call requirements. Rewriting the whole proposition repeatedly before
introducing its index explored many copies of the previous snapshots.

Use separate directories for the two release drivers so that each can
reuse its own standard library. The programs vary the literal capacity
and the number of calls in the caller. The zero-length program finishes
without a read. The other programs read the first element.

```sh
python3 perf/partial/prefix.py /tmp/before/proverb --lengths 1 2 \
    --output /tmp/prefix-before.json
python3 perf/partial/prefix.py /tmp/after/proverb --lengths 0 1 2 4 8 \
    --output /tmp/prefix-after.json
```

The [before](prefix-before.json) and [after](prefix-after.json) files
identify the optimized compilers and each source by SHA-256. Matching
capacities used identical source. Each row reports the median process
CPU seconds of three warm checks, including startup and loading the
library. Other jobs ran on this shared machine. The difference between
two and four calls is within the variation of the runs. The
[sixteen-call run](prefix-sixteen.json) used the same flags and compiler
as the other new measurements.

| Capacity and calls | Before | After |
|---:|---:|---:|
| 0 | Rejected during erasure | 0.994 |
| 1 | 2.761 | 1.000 |
| 2 | 26.351 | 1.428 |
| 4 | Unmeasured | 1.328 |
| 8 | Unmeasured | 1.995 |
| 16 | Unmeasured | 5.515 |

The two-call example used 94.6% less CPU time. Sixteen calls still
cost seconds. The driver tests also reject completion with a short
prefix and a write past the end. The [runtime comparison](../runtime/SLOTS.md#quantified-pushes)
uses the same builder with two external inputs.

## Compile-time controls for owned arrays

The previous release driver matches the SHA-256 recorded in
[filling-release.json](../runtime/records/filling-release.json). The
new driver includes the compiler changes through `5ad66bb7`. Both
drivers used their own warm standard library on the same four-core
allocation of an AMD EPYC 9V74 VM. Values are median process CPU seconds.
The [default run](checks-owned.json) used three batches, or six checks
per driver per program. A [second run](checks-owned-pinned.json) used
`taskset -c 2` and four batches, or eight checks each.

| Program | Default before → after | CPU 2 before → after |
|---|---:|---:|
| Constant | 0.433 → 0.403 | 0.653 → 0.369 |
| Packet | 0.976 → 0.626 | 0.581 → 0.623 |
| Tuple and array | 1.262 → 0.876 | 1.013 → 1.062 |
| Two-step builder | 0.519 → 0.577 | 0.479 → 0.475 |

The direction changes across runs for three programs. Even the
constant program has large outliers. On CPU 2, Chapter 13 elapsed
times for packet, tuple and array, and two-step builder rose from
249 to 262 ms, 580 to 610 ms and 154 to 160 ms. Keep watching this
cost. These timings give no reliable evidence of a general speedup.

The [compile-time log](../log.jsonl) records the 750,031-statement
interned checker at 240.30 → 267.74 ms with one worker and 70.97 →
82.67 ms with automatic workers. In a separate [alternating
comparison](large-owned.json) of an earlier saved release xtask and
the new xtask on the identical input, the medians of four
`bench-one target/bench/large.json interned` invocations per tool
were 209.63 → 212.56 ms with one worker and 64.82 → 69.28 ms with
automatic workers. The artifact identifies both tools by hash. These
wall times do not measure the instruction-count gate.

## Controls for the prefix search

The [alternating run](checks-prefix.json) compares the compiler at
`dde058f6` with `89015078`. Each entry is median process CPU seconds
over four checks of the same source, with separate warm libraries.

| Program | Before | After |
|---|---:|---:|
| Constant | 0.466 | 0.413 |
| Packet | 0.701 | 0.634 |
| Tuple and array | 1.351 | 1.308 |
| Fixed two-step builder | 0.648 | 0.667 |

The fixed builder rose 2.9%. Its median elapsed time inside Chapter 13
fell from 201 to 184 ms. This small shared-machine sample cannot
establish a change in general compiler performance.

The [large checker log](../log.jsonl) records 211.09 ms with one worker
and 71.29 ms with automatic workers before the change. With the type
tests running the next measurement took 378.86 and 142.08 ms. After
they finished, a repeat took 218.70 and 66.98 ms. This check measures
the interned checker on 750,031 statements. It does not run the source
proof search or measure the instruction-count gate.

## Separating capacity from the number of calls

The [builder](quantified.prvb) already grows a contiguous prefix. The
`push` mode checks only construction and one generic push implementation.
The `methods` mode adds the conversion of the full array. The `calls`
mode also checks a caller with one written call per element. All three
use the same source template. Lengths are literals substituted in the
source, so these measurements say nothing about support for const generics.

Run from the repository root using an optimized compiler.

```sh
python3 perf/partial/prefix.py /tmp/before/proverb --modes push \
    --lengths 4 16 1024 --output /tmp/new-push.json
python3 perf/partial/prefix.py /tmp/before/proverb --modes methods calls \
    --lengths 4 16 32 --output /tmp/methods-calls.json
```

The [push](prefix-push.json) and [completion and caller](prefix-stages.json)
measurements used the release compiler at `1b7fe777`. Each cell reports
the median elapsed milliseconds in `chapter13-check` of three warm checks
on a shared Linux VM. Other builds ran on the machine. A dash means that
combination was not measured.

| Capacity | New and push | With complete | With unrolled caller |
| ---: | ---: | ---: | ---: |
| 4 | 325 | 422 | 738 |
| 16 | 350 | 886 | 4,254 |
| 32 | — | 2,223 | 16,249 |
| 1,024 | 346 | — | — |

The quantified push checks one index and preserves the two ranges.
Completion still expands a function with a tag precondition and a
payload postcondition for every slot. The caller also proves both ranges
at every call in a growing context of previous snapshots. In a separate
16-call CPU profile, 439 of 610 samples included proof search and 456
included processing logical call arguments. These counts overlap and
include work done by the kernel. Erasure and backend preparation took
about 4 ms together in that check. The harness runs `check`, so these
times exclude native compilation, linking and program execution.

## Checking one loop body

[The checked loop](prefix-loop.prvb) starts with empty slots. At a loop
header, every index below the cursor is full, the cursor is at most the
capacity and each remaining slot is empty. The compiler fills index
proofs under the quantifiers using the current loop parameters. It
checks the initial state, the update and the exit. It can therefore
check a loop with one written push regardless of its trip count.

The `fill` mode builds a loop around the [generic push](quantified.prvb)
and omits completion. The `loop` mode also completes and reads the
array. The `calls` mode writes out each call with a different constant.
The loop always pushes 7. These are compiler workloads with the same
number of pushes. Neither the return values nor runtime timings are
compared between these programs.

```sh
taskset -c 2 python3 perf/partial/prefix.py /tmp/before/proverb \
    --modes calls --lengths 4 16 32 --output /tmp/original.json
taskset -c 2 python3 perf/partial/prefix.py /tmp/after/proverb \
    --modes fill --lengths 0 4 16 1024 --output /tmp/fill.json
taskset -c 2 python3 perf/partial/prefix.py /tmp/after/proverb \
    --modes loop calls --lengths 4 16 32 --output /tmp/loops.json
```

The [earlier driver](prefix-original.json) at `1b7fe777` and the
[updated driver](prefix-loops.json) at `51931f32` checked the same
written-out calls. Only the latter can check the loop. Each entry is the
median elapsed time in `chapter13-check` over three warm checks pinned
to CPU 2 on the shared EPYC VM. All three columns include completion.

| Capacity | Calls before (ms) | Calls after (ms) | Loop after (ms) |
| ---: | ---: | ---: | ---: |
| 4 | 548 | 474 | 599 |
| 16 | 3,066 | 2,717 | 1,004 |
| 32 | 13,650 | 12,085 | 2,014 |

Checking the initial invariant and the step costs more than four direct
calls in this sample. At 32 elements one loop costs about a sixth of
the time for 32 calls. The checker can reuse the context of earlier
counter comparisons and skip irrelevant hypotheses when looking for
a bound. It still checks the proof in the kernel.

[Without completion](prefix-fill.json), medians were 403, 556, 1,302
and 634 ms at capacities 0, 4, 16 and 1,024. The 16-element samples
ranged from 529 to 1,374 ms. Treat small differences cautiously. The
1,024-element result covers the loop alone. The generated conversion
still expands individual elements and has an expansion budget.

## How much does an empty suffix cost?

[The Copy builder](copy-prefix.prvb) has a weaker contract. All slots
below `len` are full. A caller knows nothing about a slot at or above
`len`. A push assigns `Slot::Full(x)` at the current cursor and then
increments it. The checker can allow replacement because the payload is
Copy. A call to `Slot::write` with that same contract fails because
`write` requires evidence of emptiness. Replacing a value that has
linear or destruction obligations must still account for the old value.

[The comparison](suffix.py) rotates three versions of the same local
loop. The first calls `write` with both proofs. The second uses
assignment with both proofs. The third uses the identical assignment
and proves only the full prefix and length bound. Compare the last
two to isolate the cost of carrying the suffix. The smaller case
includes completion and a checksum. The large case stops at loop exit.

```sh
taskset -c 2 python3 perf/partial/suffix.py /tmp/after/proverb \
    --output /tmp/suffix.json
```

[Six samples per case](prefix-suffix.json) with the same compiler and CPU
affinity give these medians for `chapter13-check`.

| Workload | Write, both proofs | Assign, both proofs | Assign, prefix only |
| --- | ---: | ---: | ---: |
| 4 with completion | 554 ms | 548 ms | 225 ms |
| 1,024 without completion | 522 ms | 461 ms | 177 ms |

Dropping just the suffix proof reduced the median by 59% and 62%.
Changing the spelling of the store alone gave much smaller differences.
The weak contract works because no read is allowed past the prefix and
overwriting an old `u32` has no cleanup cost. A builder for values with
linear obligations needs evidence about the remaining storage as well.

## Whole release builds

The [build timings](prefix-builds.json) use the same optimized driver
and CPU affinity. Run the command below three times for each of
`control` and `copy-prefix`, with each of `llvm` and `cranelift`, changing
the output paths between runs. The programs returned 7 and 31
respectively on every run. Parsing can reuse the warm cache.

```sh
taskset -c 2 /tmp/after/proverb build perf/partial/copy-prefix.prvb \
    --chapter13 --profile release --backend llvm \
    --timings-json /tmp/copy-llvm.json -o /tmp/copy-llvm
```

Each entry is a median in elapsed milliseconds. Backend time sums
code generation and object emission, including LLVM verification and
optimization where applicable. Total also includes the rest of the
front end, erasure, linking and other stages. Medians need not add up.

| Program | Backend | Type check | Std load | Chapter 13 check | Backend time | Total |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Control | LLVM | 144 | 68 | 3 | 50 | 348 |
| Control | Cranelift | 142 | 67 | 3 | 20 | 316 |
| Copy builder | LLVM | 148 | 63 | 387 | 76 | 840 |
| Copy builder | Cranelift | 141 | 65 | 388 | 19 | 729 |

The tiny control spends over 200 ms in ordinary type checking and
loading the standard library. The builder adds about 385 ms in
Chapter 13 on either backend. The [large checker control](../log.jsonl)
for 750,031 statements went from 254 to 203 ms with one worker and 80
to 73 ms with automatic workers. It exercises the interned checker
separately and cannot measure the cost of finding a prefix proof.

## Arithmetic in the loop body

A wrapping addition gives a fact about the sum modulo a power of two.
Before the fix, even a discarded call to `wrapping_add` before a store
could prevent the checker from accepting the full prefix. During proof
search the compiler rewrites the power with a lemma from the prelude.
The resulting proof failed kernel checking when it bound the rewritten
hypothesis around the proof of the prefix. That hypothesis was unused.
The checker now leaves such bindings out of the term. It still produces
each binding the proof mentions and checks the resulting term.

The driver test starts at the maximum `u32`, stores the four consecutive
values with wrapping addition and checks a positional checksum. Removing
the write must fail at the prefix proof. The `arithmetic_prefix` code
comparison also keeps the input variable across the function boundary.

To check for compile-time regressions on programs that both drivers
can check, use the same release builds and CPU affinity as above.

```sh
taskset -c 2 python3 perf/partial/compare.py \
    --before /tmp/before/proverb --after /tmp/after/proverb \
    --programs control.prvb prefix-loop.prvb copy-prefix.prvb quantified.prvb \
    --batches 2 --output /tmp/compare.json
```

The optimized drivers are from `51931f32` and `478db9e3`. In the
[first run](prefix-rewrite-concurrent.json) a separate process was
rebuilding a standard library. The [second run](prefix-rewrite-repeat.json)
used three batches. In that run, elapsed time rose from 1,033 to 1,316 ms
on the loop and from 797 to 1,040 ms on the Copy builder. The medians
inside Chapter 13 rose by 9 and 13 ms. Individual samples varied widely.
For example, ordinary type checking on the same Copy builder and earlier
driver took between 139 and 699 ms.

The [larger run](prefix-rewrite-focused.json) used the same CPU affinity
and `--programs prefix-loop.prvb copy-prefix.prvb --batches 8`. Each cell
is the median of 16 warm checks per compiler in milliseconds.

| Program | Process CPU before → after | Elapsed before → after | Chapter 13 before → after |
| --- | ---: | ---: | ---: |
| Loop | 949 → 962 | 969 → 998 | 588 → 587 |
| Copy builder | 837 → 820 | 871 → 868 | 449 → 467 |

The larger run did not reproduce the roughly 30% increase in elapsed
time. It also does not establish a speedup. The benefit is that the
compiler can now check the arithmetic example. The [large checker
control](../log.jsonl) took 200.31 ms with one worker and 69.57 ms
with automatic workers after this change.

## The first check after rebuilding the compiler

An empty [standard-library directory](../../compiler/crates/sysroot/src/lib.rs)
changes the meaning of `std-load`. The driver resolves, type checks,
elaborates and checks the standard library, then writes its checked image.
A subsequent invocation can use that image directly. The
[compiler stamp](../../compiler/crates/sysroot/build.rs) covers standard
library sources and the compiler components that produce the image.
An elaborator edit can force a rebuild. Changing only downstream machine
code generation leaves the stamp intact.

The [four checks](prefix-sysroot.json) used the optimized driver from
`478db9e3` on CPU 1 of the same shared VM. Only the checked library
directory started empty. Parsing could reuse the cache. Other checks ran
on the machine. The fresh result is one sample. The warm wall times
ranged from 0.416 to 1.424 seconds.

| Constant control | Wall time | Std load | Chapter 13 check |
| --- | ---: | ---: | ---: |
| Fresh library directory | 76.743 s | 76.378 s | 6.8 ms |
| Median of the next three | 0.469 s | 0.112 s | 3.6 ms |

To reproduce, use the same directory for all four invocations.

```sh
root=$(mktemp -d)
for run in 0 1 2 3
do
    PROVERB_SYSROOT="$root" taskset -c 1 /tmp/after/proverb check \
        perf/partial/control.prvb --chapter13 --profile release --backend llvm \
        --timings-json "$root/$run.json"
done
```

A separate check with the default CPU affinity used the same executable
and the previously installed, stale image. The driver reported 63.093 s
total, of which 62.937 s was `std-load`. The immediate repeat took
198 ms including 69 ms in `std-load`. Both fresh library directories and
the refreshed one contained byte-identical `std-64.core` files. The
raw driver reports and image hash are in the same file. Each of these
last two numbers comes from a single check.

A toolchain build can run `proverb std build` once and include the
matching `proverb-sysroot` directory beside the executable. This moves
work out of the first invocation. The stamp still has to match. Improving
prefix proofs affects a different part of compilation.

## Storing a prefix on the builder

In [stored-prefix.prvb](stored-prefix.prvb) the record holds the array,
its length and the proof that each earlier slot is full. The caller
tracks only the bound on the length. Compare the caller with
[copy-prefix.prvb](copy-prefix.prvb), where it also maintains a
quantified invariant.

The builder copies the array of Copy slots into a local, replaces one
element, then rebuilds the value with a fresh proof. This is a whole
assignment to the receiver. It makes no claim about whether a backend
can reuse the array storage during the push. The postcondition about
the last element and the proof that all earlier elements are full are
separate obligations.

```sh
for backend in llvm cranelift; do
    compiler/target/release/proverb build perf/partial/stored-prefix.prvb \
        --chapter13 --profile release --backend "$backend" -o "/tmp/stored-$backend" || exit 1
    result=0
    "/tmp/stored-$backend" || result=$?
    test "$result" = 31 || exit 1
done
```

Both native release builds returned 31 for the four pushes. The driver
test also checks a skipped store without the postcondition on the last
element and a call to complete an empty builder. Both must fail with
P0312. The capacity in the source is a literal.

[stored-invariants.prvb](stored-invariants.prvb) moves the bound into
the record too. It adds the proof that every slot at or after the cursor
is empty and calls `write`, which requires that proof at the cursor.
A loop can now be written without keeping any proof bindings in the caller.

```proverb
let mut b: Filling<u32> = Filling::new();
while b.len < 4usize gives(@(b.len === 4usize)) {
    let value = b.len as u32;
    b.push(value);
}
let ys = b.complete();
```

Use the same commands above with `stored-invariants.prvb`. This program
also returns 31 on LLVM and Cranelift. The driver checks a zero-length
variant of construction and completion and rejects a nonempty suffix at
construction. These are functional tests. They do not establish that
rebuilding the receiver is free.

## Building with linear payloads

[linear-pair.prvb](linear-pair.prvb) stores a length bound, a full prefix
and an empty suffix in a two-element builder. The generic constructor
and push accept `T: ?Discard`. The caller passes two linear tickets.
The example finishes the array, reopens it and consumes both tickets
in order. LLVM and Cranelift both returned 31 in release mode.

Push moves the old builder out of the receiver before extracting its
array. Whole replacement supplies the proofs at the updated data and
cursor. The length is still a literal. This tests ownership and proof
checking. The example does not establish a zero-cost whole replacement.

```sh
for backend in llvm cranelift; do
    compiler/target/release/proverb build perf/partial/linear-pair.prvb \
        --chapter13 --profile release --backend "$backend" \
        -o "/tmp/linear-$backend" || exit 1
    result=0
    "/tmp/linear-$backend" || result=$?
    test "$result" = 31 || exit 1
done
```

The driver test `partial_values_quantified_push_moves_linear_payloads_once`
also exercises the in-place version with the quantified contract from
[quantified.prvb](quantified.prvb). An empty non-Copy slot is constructed
separately at each position. A list of equal snapshots lets proof search
apply `List.get_replicate` after the kernel checks conversion. This
does not make a slot copyable. A nonempty second slot, early completion
and an unconsumed ticket are all rejected.

[linear-loop.prvb](linear-loop.prvb) builds the tickets directly in a
loop. Its `push` writes through `self.data[i]`. The caller carries the
cursor bound and both quantified facts. The prefix needs only `j < len`.
The suffix still needs `len <= j && j < 2` to stay inside the array.
Both native release builds returned 12, the ordered checksum of 1 and
2. The driver rejects a write at the wrong index, an extra iteration,
an out-of-bounds read and an attempt to take the same ticket twice.

To put the loop invariants on the builder itself, use the declarations
of `Filling` and `Ticket` from [linear-pair.prvb](linear-pair.prvb) with
the following caller. The three proof fields are restored when `push`
replaces the whole receiver. The caller has no local proof bindings.

```proverb
fn main() -> u32 {
    let mut b: Filling<Ticket> = Filling::new();
    while b.len < 2usize gives(@(b.len === 2usize)) {
        let i = b.len as u32;
        b.push(Ticket { x: i.wrapping_add(1) });
    }
    let a = b.complete();
    let mut slots = std::partial::open<[Slot<Ticket>; 2], [Ticket; 2]>(a);
    let Ticket { x: first } = slots[0].take();
    let Ticket { x: second } = slots[1].take();
    first.wrapping_mul(10).wrapping_add(second)
}
```

This caller also returned 12 on LLVM and Cranelift in release mode.


## Repairing proof fields after a write

[The two-ticket builder](repaired-linear.prvb) writes through
`self.data[i]`, advances the cursor and assigns three proof fields.
The caller carries the invariants in the builder and takes the two
tickets in order. The expected exit code is 12.

```sh
for backend in llvm cranelift c
do
    compiler/target/release/proverb build perf/partial/repaired-linear.prvb \
        --chapter13 --profile release --backend "$backend" -o "/tmp/repair-$backend" || exit 1
    code=0
    "/tmp/repair-$backend" || code=$?
    test "$code" = 12 || exit 1
done
```

The source no longer needs to move the whole builder out of the mutable
parameter. Elaboration still reconstructs a checked record and can
introduce a temporary. This example tests correctness at capacity two.
It does not establish constant work per push at arbitrary capacities.


## Cranelift storage for a large builder

The isolated conversion pairs measure the cost of changing the
representation of an existing value. Construction and a push through
a mutable parameter have different costs. A second x86-64 release
probe constructs an empty `Filling<u32, 2048>`, pushes the function's
input, and reads back the first slot. Its caller observes that value.

| Cranelift code in the probe | Before | After |
| --- | ---: | ---: |
| Stack reserved by the export wrapper | 8,224 bytes | 16 bytes |
| Stack reserved by the caller of push | 16,448 bytes | 8,224 bytes |
| Stack reserved by push | 8,240 bytes | 48 bytes |
| Bulk fills and moves to construct the record in the caller | 1 fill, 4 moves | 0 |

The original push already had no bulk copy after proof repair was
erased. Its frame included space for the borrowed array. The caller
now stores a zero at offset 8,192 for the length, leaving the 2,048
empty slots alone. The implementation still reserves space for the
actual buffer. The export wrapper only needs its arguments. The smaller
frame also shortened the wrapper of the 32-element conversion test by
six bytes on both sides of the comparison.

These counts come from the stack adjustments and relocations in
`objdump -dr`, excluding frame-pointer saves. LLVM reduced this
particular probe to returning the input. A single push followed by a
read gives no estimate of end-to-end throughput.

### Public builder

Run these probes from the repository root on x86-64 Linux with GNU
objdump. Set `PROVERB` to the compiler executable.

```sh
python3 perf/partial/grow.py "$PROVERB"
for backend in llvm cranelift c; do
    "$PROVERB" build perf/partial/generic-filling.prvb --chapter13 \
        --profile release --backend "$backend" --timings -o "/tmp/filling-$backend" || exit 1
    code=0
    "/tmp/filling-$backend" || code=$?
    test "$code" = 12 || exit 1
done
```

`grow.py` follows relocations from the export through the public
`Filling<u32, 2048>` constructor, push and checked read. It fails on an
unexpected relocation, a repeated string move or fill, or enough stack
adjustments for two buffers. Cranelift reserved 16 bytes in the wrapper,
8,256 in the caller (including the 8,192-byte buffer), 48 in push, and
32 and 16 in the accessors. The public read accounts for extra code
compared with the earlier direct field probe. LLVM returned its argument
with no stack adjustment. This check does not detect every possible
hand-written copy loop.

`generic-filling.prvb` checks both endpoints of a 2,048-element array,
instantiates the same function at zero and consumes two linear tickets
in order. An exit status of 12 encodes the two ticket values. On the
development compiler with a warm sysroot, checking the smaller `grow`
probe took 2.51 s, including 2.18 s in Chapter 13 checking and 86 ms
loading the standard library. These are compiler timings.

### Consuming a linear array

[consuming-map.prvb](consuming-map.prvb) uses a single cursor for two
buffers. At index `i`, the first `i` source slots have been emptied and
the first `i` destinations have been filled. Taking the next ticket
transfers it to the step. Pushing the result advances the cursor.
Completion consumes the destination and proves the entire source
empty. This also covers zero tickets.

```sh
python3 perf/partial/consuming_map.py "$PROVERB"
```

The script checks for exit code 12 on LLVM, Cranelift and C and for
P0312 at an extra take before advancing the cursor. It is separate
from the quick driver checks because proof checking is expensive.
For example, a warm C release build with a development compiler spent
249.69 of 251.49 seconds in Chapter 13 checking while the other two
backends were building. The function pointer carries only a type.
Execution tests the order of this particular step. A generic proof of
an input-output relation needs a step contract.

### Preserving earlier values

The public push contract gives equality at each earlier index and
states the new payload at the old length. A private helper proves the
indexed write separately from repairing the length and the record's
proof fields. Cranelift can lower a helper consisting solely of this
checked indexed store at its call site. With this optimization disabled
the large probe used 64 bytes for push and called another function
using 16 bytes. With the optimization enabled the push uses 48 bytes
and makes no call. The 8,256-byte caller and the LLVM identity result
are unchanged. The two-push release benchmark still makes two calls to
push and one to complete on Cranelift.

### Saving an input before consumption

The `saved_model` case of [forward.prvb](forward.prvb) reads an element
and proves agreement with a model captured before the read. Its control
omits the logical binding and proof. The two exports matched on x86-64
ELF. LLVM emitted 8 bytes each. Cranelift emitted 32 bytes in each ABI
wrapper and 65 bytes in each implementation, with matching relocations.
These sizes include the array construction and read. The snapshot used
for the proof added no instructions in this example.

The driver tests also open a symbolic array of owned inputs after
saving its model. Each output slot can be related to the corresponding
original value. A second example mutates an element and checks the
previous value against the saved model. Referring to the new element,
another array or an out-of-range index fails.

### Checking a consuming step

[checked-map.prvb](checked-map.prvb) uses the library's
`std::partial::map` with a `MapStep` implementation. It proves both
returned values in the caller and also invokes the empty case.

```sh
python3 perf/partial/consuming_map.py "$PROVERB" --contract
```

The three release executables returned 12. The script also checks
that a different logical result fails the trait contract check with
P0200, and that a wrong implementation and a wrong index at the
caller each fail proof checking with P0312.

On x86-64, LLVM folded the entire example to a constant return.
Cranelift retained a loop with two calls per element for the take
and the step. There was no call to finish the output array. The input
is constant, so this check establishes neither throughput nor a
speedup over a hand-written loop.

| Release backend | Chapter 13 check | Total build |
| --- | ---: | ---: |
| LLVM | 106 ms | 1.48 s |
| Cranelift | 104 ms | 1.55 s |
| C | 390 ms | 1.65 s |

These are single wall-clock observations with a development compiler,
a warm standard library and concurrent tests. The standard library pays
for checking the generic loop when it is built. The earlier function
pointer example checks a different loop in the caller. These numbers
do not isolate the cost of proof search or measure cold builds.

## Shared bodies and live array copies

Run `python3 perf/partial/placement.py /path/to/proverb` on x86-64 Linux
with GNU binutils and a C compiler. It builds sixteen objects and executes
3,200 calls. Each entry must return the wrapping sum of two inputs, including
cases where the inputs differ. Collapsing two live arrays into one would
return the new element twice.

[The generic case](shared.prvb) uses both a scalar and a two-element
array. Development builds share bodies. The script follows each export
through its caller and two distinct adapters to the same body, checking
the direct helper, combined conversion and two separate helpers. This is
a sharing and execution check. Development builds still pay for dispatch.

[The bound case](bound.prvb) takes only `T: ?Discard + Partible` and
proves that the result equals the input. It is instantiated with a
derived pair, a whole record in one opaque slot, and an integer. For each
development backend the script requires three distinct adapters to call
one generic implementation. The corresponding direct adapters must call
a different shared body. Each release instantiation is compared with a
helper that just returns its argument at the same bound.

[The copy case](separate.prvb) changes the original after passing it by
value and reads both versions. The release comparison uses the same
instruction and relocation checks as [the isolated probes](forward.py).
All copy cases must match their direct controls. The overlapping-write
case reads index one both before and after replacing it. Reusing that
element for the first read would return the replacement twice.

| Release case | LLVM bytes | Cranelift body bytes |
| --- | ---: | ---: |
| Two instantiations, direct, combined or split | 9 | 60 |
| Partible bound, integer | 9 | 34 |
| Partible bound, pair or opaque record | 9 | 80 |
| Live copy, direct, combined or split | 9 | 92 |
| Live copy, open and observe one slot | 9 | 92 |
| Live copy, finish and update a slot | 9 | 92 |
| Same element read before and after a write, direct or converted | 9 | 96 |

Cranelift adds an identical 32-byte export adapter. On x86-64 Linux
the split body fell from 102 to 92 bytes when a write to the original
stopped blocking reuse between the two unchanged copies. The separate
open and finish bodies fell from 96 and 108 bytes respectively to 92.
The final four bytes in each were a store to a temporary. After the
last write to the source, a fixed inline projection can supply the
result directly. The frame for all three is now 64 bytes, the same as
the original control. These measurements concern the instructions and
frame layout. They do not establish a change in elapsed execution time.

For a compile-time control, I alternated the old and new debug compilers
on the same expanded `separate.prvb` input. Both used release Cranelift,
`--threads 1`, `--emit obj` and `--timings-json` on CPU 2. After a warmup
per executable, eight samples per version each rebuilt all 218 native
functions. Median Cranelift time was 40.5 ms before and 37.3 ms after.
The respective ranges were 33.7–133.4 and 31.2–39.3 ms. Median total
build time was 1.64 and 1.34 seconds. These noisy samples show no
obvious increase in this case.

## Empty generic companions

The `empty_*` entries in [bound.prvb](bound.prvb) add two calls to
`T::uninit()` to the generic round trip. One empty companion ends
unused. The other receives `open(x)` and is finished. The direct
controls still return the original input. Run the same
`placement.py` command to check the resulting arithmetic and compare
the compiled bodies. In dev mode the three adapters must reach the
same shared body.

On x86-64 the pair, opaque leaf and integer each matched the direct
release control byte for byte on LLVM and Cranelift. LLVM emitted
9 bytes per entry. Cranelift emitted a 32-byte adapter and 80 bytes
for each aggregate implementation, or 34 for the integer. These
measurements cover local construction, replacement and disposal.
They say nothing about passing a partially written value through a
separately compiled interface.

## Generic fullness contracts

The `contract_*` functions in [bound.prvb](bound.prvb) open a value
in one generic function and finish it in another. The opener gives
`T::full(p)` and the closer requires it. On x86-64, all three matched
the same direct controls as the empty construction cases above, including
the adapter on Cranelift. The dev builds shared a separate generic body
for the three calls. Both functions were available to the same compilation.
The experiment does not cover linking a separately compiled dependency.

## Borrowing full storage

[The loan cases](borrowed.prvb) add a shared record read, a record
update, an array update and two nonzero-offset subrange cases to
`placement.py`. Each has a whole-value control with the same borrow scope and arithmetic. The updates read the
original storage after releasing the loan. An implementation that writes
only to a temporary gets the wrong answer.

The table gives release instruction bytes on x86-64 Linux. Both versions
on Cranelift have an additional identical 32-byte entry adapter.

| Operation | LLVM view / direct | Cranelift view / direct |
|---|---:|---:|
| Read a pair | 9 / 9 | 75 / 75 |
| Change a pair field | 9 / 9 | 79 / 79 |
| Change an array element | 9 / 9 | 66 / 66 |
| Read two elements of a slice | 9 / 9 | 122 / 126 |
| Write a slice, then read the parent | 9 / 9 | 134 / 134 |

The script requires a byte match on LLVM and on four Cranelift cases.
The Cranelift slice read reuses a register holding the second argument
where the control reloads that argument from the stack. The test allows
different instruction selection for this read while requiring the same
entry adapter and call targets and no larger body. These measurements
cover initialization, the loan and the result. They measure code size.

In the preceding Cranelift build these pairs were 89 / 84, 122 / 117,
108 / 89, 166 / 136 and 236 / 159. Temporary scalars now stay in registers
when their addresses are hidden. A full slot used only to initialize an
array passes its scalar payload directly to the element store. The empty
variant has no scalar payload. A discarded chain of copies of the old
value can disappear. A live saved value across a write must survive.
The overlapping-write cases in `separate.prvb` check that distinction.

The subrange write reads the updated slot and its untouched left
neighbor through the original array. Before forwarding the borrowed
projection, Cranelift emitted a 302-byte body with two calls to a
24-byte accessor. That accessor stored its argument on the stack
and returned the same address. The new body has no calls. Accessor
forwarding only applies when the entire private accessor returns a
fixed field address and caller and callee are compiled together.
