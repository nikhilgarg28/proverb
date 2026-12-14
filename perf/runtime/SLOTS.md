# Staged construction in release builds

Use [the fixed-source comparisons](RELEASE.md) to evaluate avoiding initial
array fills. These additional experiments measure the cost of expressing
work with slots and structural partial values. They use the same Linux
AMD EPYC 9V74 VM, the existing C harness, CPU 2, a 50 ms calibration target
and nine rounds in shuffled order. Setup is inside each timed call.
Timing on this shared machine varies even for identical code.

## Dot product

[Plain locals](candidates/dot-tiled.prvb), [four slots](candidates/dot-slots.prvb)
and [a derived product](candidates/dot-partial.prvb) draw four inputs at a
time, multiply two pairs and update the same two sums. The product variant
calls `Tile::uninit()`, writes its fields independently and calls
`finish()`. Each version passes the dot-product oracle including the timed
checksums. See the [object hashes and samples](records/slot-dot.json).

| LLVM target | Full arrays, text bytes | Plain tile | Slot tile | Partial tile |
|---|---:|---:|---:|---:|
| x86-64 | 561 | 114 | 114 | 114 |
| native | 1,542 | 355 | 355 | 355 |

All three tiles produced byte-identical objects within each target. The
generated loop has no initialization flags or separate work for `finish`.
Any advantage over [the arrays](dot/optimized.prvb) comes from changing
the algorithm to produce and consume a tile in registers. Identical objects
establish that the checked abstraction is free here. They give no reason
to expect a speedup over hand-written locals.

In the repeat under lighter load the portable medians were 1.681 µs
for arrays, 1.434 for locals, 1.448 for slots and 1.429 for Partial.
Native medians ranged from 1.422 to 1.493 µs across all four. In the
[concurrent build run](records/slot-dot-loaded.json) the relative order
of the native binaries changed. Avoid interpreting timing differences
between the three identical tiles.

## Sparse construction

The [slot probe](candidates/slot-array.prvb) creates 1,024 empty slots,
writes element 73, and takes its value. A [zero-filled array](candidates/zero-array.prvb)
provides the control. Each function returns its input, so the comparison
isolates the initialization and access path. Every binary is checked at 0,
1 and the largest u32 before the timed checksums.

Before recognizing empty repeats, Cranelift allocated two 4,096-byte stack
areas in the probe body and emitted seven memmove calls plus small copies.
The new lowering leaves the destination stack area and eliminates all those
copies. Only a whole-local repeat of an immediately preceding empty,
untagged constructor qualifies. Tagged constructors, payloads and writes
between the statements retain the ordinary repeat semantics.

| Release backend | Zero array before / after, ns | Slot array before / after, ns |
|---|---:|---:|
| Cranelift | 48.55 / 51.07 | 175.09 / 10.77 |
| LLVM | 1.74 / 1.61 | 1.57 / 1.57 |

These are [medians of the repeat](records/slot-array.json) on the same
objects with lighter background load, after checking each hash. The
[concurrent build run](records/slot-array-loaded.json) took 395 and 20 ns
for the Cranelift slot probe. The unchanged zero-array object is a useful
control for scheduling noise. The before build already skips individual
empty assignments. The after build also omits the repeat.

LLVM reduces all four combinations to identical objects. Its optimized
function returns the input directly. This microbenchmark can expose a
Cranelift regression, and offers no prediction about LLVM speedups in
other programs.

## Compilation

[CPU time samples](records/slot-build-cpu.json) compare release-built drivers
before and after the overwrite and initial Slot work. Each pair has a warm
standard-library cache. Omit one warmup per driver, alternate the order of
four measured builds, and sum user and system CPU time for the driver and
its children. These are exploratory runs on a loaded VM. The later change
to lowering repeated empty slots is measured separately above.

| Source and profile | Before median CPU ms | After median CPU ms |
|---|---:|---:|
| Optimized dot product, release LLVM | 2,968 | 2,887 |
| Idiomatic Fibonacci, development Cranelift | 431 | 385 |

These short comparisons show no increase for the selected inputs. They do
not cover a cold standard-library build or bound the cost of finding
initialization proofs in general. In particular, checking an experimental
two-element tile implemented with indexed slot arrays was slow enough to
stop the experiment. The measured slot tile uses four distinct slots.

The [compiler log](../log.jsonl) shows why the wall-time results are
inconclusive. The two entries dated December 13 used the same machine
during other builds. The first used 83eaf8ce. The second entry records the
checkout at the end of the run. Its release executable predates the last
element projection and derive changes.

| Wall time | Before, one worker / automatic | After, one worker / automatic |
|---|---:|---:|
| Package type checking, s | 31.40 / 21.76 | 123.77 / 29.18 |
| Package elaboration, s | 67.45 / 70.94 | 111.47 / 75.12 |
| Large core check, ms | 310.80 / 98.94 | 1,396.43 / 139.00 |

Repeating `xtask bench-run --only large` on the very same second executable
with less contention gave 277.47 / 93.24 ms. The package times deserve
a repeat on an idle host. The instruction gate requires Valgrind, which
was unavailable here.

## Reproduction

Run from the repository root. Supply a driver on each side of the change
to `emitted_block` for the array experiment. The two compilation inputs
use the runtime branch at 83eaf8ce and a release build during the Slot
implementation. Records include SHA-256 hashes of the actual drivers.
Write each run to a new file.

```sh
python3 perf/runtime/compare_slots.py "$AFTER" --cpu 2 --output dot.json
python3 perf/runtime/compare_slot_array.py --before "$BEFORE" --after "$AFTER" --cpu 2 --output array.json
python3 perf/runtime/compare_build_cpu.py --before "$CPU_BASE" --after "$CPU_BUILD" --output build.json
```

## Two-row matrix multiplication

The [staged variant](candidates/matmul-partial.prvb) groups the two
coefficients from A in a derived product containing a fixed array. It
writes index 1 before index 0, then calls the checked free conversion.
The [ordinary version](matmul/pairs.prvb) reads the same two scalars
directly. Both use the same nested loops, wrapping arithmetic and final
hash. The helper is called 512 times per matrix.

The first native release comparison produced byte-identical LLVM objects
with 1,054 bytes of text. Ten independently checked seeds included 0,
123456789 and 4294967295. The construction, index proofs and conversion
added no instructions here. The improvement over the original matrix loop
comes from processing two rows together. See [the matched C, Rust and
Proverb examples](KERNELS.md).

A second build confirmed identical objects for each target. The runner
checked every reference input and all timed checksums. Each [repeat on
the same binaries](records/slot-matmul.json) also checked ten seeds per
binary. The background compiler and test workers were kept off CPU 2
during the last nine shuffled rounds. The VM was still shared.

| LLVM target | Ordinary two rows | Staged pair | Text bytes in either object |
|---|---:|---:|---:|
| Native | 4.024 µs | 3.927 µs | 1,054 |
| Portable x86-64 | 11.945 µs | 12.428 µs | 1,639 |

The [loaded run](records/slot-matmul-loaded.json) and its [first
repeat](records/slot-matmul-repeat.json) varied much more. These are
medians, and timing differences between identical objects are noise.

From the repository root, build a driver with LLVM, then run the paired
measurement on a free CPU. Omitting `--workload` selects the dot experiment.

```sh
python3 perf/runtime/compare_slots.py compiler/target/release/proverb \
    --workload matmul --cpu 2 --output /tmp/slot-matmul.json
```

### Finishing an array directly

[The standalone array version](candidates/matmul-array.prvb) initializes
a two-element `Partial<[u32; 2]>` in reverse order and calls
`finish<Partial<[u32; 2]>, [u32; 2]>`. It has no enclosing record.
[The three-way run](records/slot-matmul-array.json) checks the reference
inputs and timed checksums. All three versions produced identical object
bytes within each target.

| Target | Direct loads | Partial record | Partial array | SHA-256 prefix |
|---|---:|---:|---:|---|
| Native | 1,054 B | 1,054 B | 1,054 B | `2651a7e38e89` |
| x86-64 | 1,639 B | 1,639 B | 1,639 B | `6fb31737a313` |

The sizes are executable text. The digest covers the whole object.
These results show that LLVM eliminated the two writes and the
conversion as separate operations for this particular kernel. They
do not establish that all structural conversions disappear. Other
compiler processes were active during the first run. Its timings vary
even for identical code.

I checked the same object files and timed all six executables again in a
[second loaded run](records/slot-matmul-array-repeat.json) and
[after the workspace builds and tests finished](records/slot-matmul-array-idle.json).
The last run used CPU 2, the same ten seed checks and nine shuffled
rounds. The table gives median microseconds per matrix.

| Target | Direct loads | Partial record | Partial array |
|---|---:|---:|---:|
| Native | 3.031 | 2.866 | 2.928 |
| x86-64 | 7.554 | 7.368 | 7.588 |

The 3.031 to 2.866 spread on native shows the noise floor in this run.
No speedup can be attributed to either form of `Partial` here. Rebuilding
the array variant after the opaque-record conversion fix reproduced both
object hashes.

## Two in-place pushes

[The two-element builder](../partial/in_place.prvb) takes a mutable
borrow on each call. The [probe](compare_filling.py) replaces the two
constants in its entry point with two arguments. It compares the builder
with a direct computation of `first * 10 + second` using wrapping arithmetic.
Both are Proverb functions. An identical C adapter passes `n` and
`n >> 16` from the standard harness. Each binary passes five edge cases
as well as the timed checksum.

| Release backend | Direct | Two pushes and finish |
|---|---:|---:|
| LLVM | 1.51 ns | 1.46 ns |
| Cranelift | 4.57 ns | 34.13 ns |

[Samples with an optimized driver](records/filling-release.json) were
collected on the shared VM with a package benchmark in progress. The
medians include the harness and adapter. An [earlier run](records/filling.json)
with a development driver gave 2.00 / 1.92 ns on LLVM and 4.90 / 45.33 ns
on Cranelift. All four text hashes were unchanged between runs.
For LLVM the two x86-64 text sections are identical,
12 bytes each. The body uses two `lea` instructions to compute five
times the first input, then twice that plus the second input. There is
no branch, initialization store, or call in the body. The small timing
difference is measurement noise.

Cranelift retains calls to construct the builder, push twice and finish.
The push helper still branches on the length and calls a helper for
each case. The caller also stores intermediate aggregates on the stack.
The logical facts erase on both backends. Removing these operations
depends on inlining the small helpers and simplifying the resulting
aggregate accesses. The LLVM result is specific to this example.

Run from the repository root on Linux with GNU binutils, choosing an
available CPU. Both code generators used the release profile.

```sh
python3 perf/runtime/compare_filling.py compiler/target/release/proverb \
    --cpu 2 --output /tmp/filling.json
objdump -d perf/runtime/build/filling/push-llvm.o
objdump -d perf/runtime/build/filling/push-cranelift
```

### After native conversion forwarding

[The rerun](records/filling-owned.json) uses the same two-input program
on CPU 2. Each backend was built with the release profile. The harness
verified both boundary cases and the checksums used during timing.

| Backend | Direct | Two pushes and complete |
|---|---:|---:|
| LLVM | 1.98 ns | 2.00 ns |
| Cranelift | 5.92 ns | 32.47 ns |

Both LLVM text sections are still the same 12 bytes. The Cranelift
builder's entire text section fell from 26,922 to 26,841 bytes. That
size includes code outside the timed path. The direct code did not
change on either backend. Variation in the direct times across runs
makes it unsafe to infer a speedup from the previous builder time.

In the Cranelift object the exported wrapper calls `pv_f559`. For
direct arithmetic this body has no further calls. For the builder
it calls the constructor, the push helper twice and the completion
helper. The two arms of push each retain a call to a write helper.
Completion itself now contains no calls. The
[isolated conversions](../partial/forward.prvb) match their direct
controls. Achieving parity for the entire builder will also require
eliminating the helper calls, branches on the known lengths and
intermediate stack traffic. This benchmark still measures
[in_place.prvb](../partial/in_place.prvb) with its two explicit
cases. It does not time the quantified prefix proof.

## Quantified pushes

[The three-way run](records/filling-quantified.json) uses the same
external inputs, wrapping arithmetic and return convention for each
program. The fixed builder chooses between two explicit cases.
The [quantified builder](../partial/quantified.prvb) uses one indexed
write and a proof of the prefix and suffix. Its capacity here is two.
The runner checks five inputs before timing, then checks each batch
against the expected result. The table reports median nanoseconds
per call over nine shuffled rounds on CPU 2, including the adapter.

| Release backend | Direct | Fixed builder | Quantified builder |
|---|---:|---:|---:|
| LLVM | 1.88 | 1.76 | 1.78 |
| Cranelift | 4.78 | 27.82 | 21.87 |

LLVM produced the same 12 bytes of text for all three. Differences
in their measured times are noise. In the Cranelift object the
quantified push computes the address with a scaled index and calls
the write helper directly. The fixed version first branches on the
length and calls a first- or second-element helper. Both versions
retain the constructor, two pushes, two writes and the call to
complete. The quantified caller reserves 96 bytes of stack. Completion
copies the data through stack temporaries but contains no nested call.
The [conversion tests](../partial/forward.py) separately check open
and finish. No proof, tag test or loop over the prefix runs here.

To reproduce from the repository root, choose an allowed CPU and a
new output path.

```sh
python3 perf/runtime/compare_filling.py compiler/target/release/proverb \
    --cpu 2 --output /tmp/filling-quantified.json
objdump -dr perf/runtime/build/filling/quantified-cranelift.o
```

## Scalar write helpers

The release Cranelift backend recognizes an internal helper whose
entire body packs a scalar into the only payload of an untagged value,
assigns the destination and ends the temporary. It emits a store if
the field has the same layout as the destination. For example, the
quantified push now writes the new element with
`mov %ecx,(%rdi,%rax,4)`. Each push still calls a function to update
the builder. The remaining operations include loading and incrementing
the cursor, construction, completion and stack copies.

The [first](records/filling-write.json) and
[second](records/filling-write-repeat.json) runs compare the compilers
at `7512a0ba` and `f34fe1f8`. Each run shuffles both versions in the
same nine rounds on CPU 2. The table pools all 18 samples per executable.
Times are median nanoseconds per call, including the adapter. Static
call sites count the x86-64 PLT32 relocations reachable from `pair`,
visiting each local function once. The two dynamic writes in the
quantified example use one static site.

| Cranelift release | Before | After | Reachable direct call sites |
|---|---:|---:|---:|
| Direct | 5.19 | 5.01 | 1 → 1 |
| Two fixed pushes | 24.68 | 22.79 | 9 → 7 |
| Two quantified pushes | 20.26 | 16.49 | 6 → 5 |

The quantified builder used 18.6% less time and the fixed version
used 7.7% less. Both improved in each run. The direct control had
identical code and moved by 3.6%. The remaining gap to direct arithmetic
is substantial. LLVM still emitted the same 12 bytes for all six
programs. The SHA-256 hashes in the samples distinguish the generated
code from timing noise.

Each run also rebuilt the quantified Cranelift example four times with
each compiler, alternating the order and checking the text hash on
every build. The median code generation time rose from 7.24 to 7.91 ms
across the eight samples per compiler. That is a 0.67 ms increase, or
9.3% of this stage. These samples alone cannot establish its cause.

In a [separate control](records/filling-write-pinned.json) the compiler
and timed programs both ran on CPU 2. Over eight alternating builds
per compiler, median Cranelift code generation took 22.38 → 22.20 ms
and total build time took 837.90 → 806.78 ms. Several builds took over
1.5 s. These results show no consistent compile-time slowdown. The
quantified runtime median moved from 18.22 to 14.67 ns.

To reproduce the two experiments, keep the build and run CPU choices
distinct. Use two release drivers with warm standard libraries. Give
each output a fresh path.

```sh
python3 perf/runtime/compare_filling.py /tmp/after/proverb \
    --before /tmp/before/proverb --cpu 2 --codegen-rounds 4 \
    --output /tmp/writes.json
taskset -c 2 python3 perf/runtime/compare_filling.py /tmp/after/proverb \
    --before /tmp/before/proverb --cpu 2 --codegen-rounds 8 \
    --output /tmp/writes-pinned.json
```

## Public sequential builder

[The two-push run](records/filling-public.json) exercises
`std::partial::Filling<u32, 2>` with the same register inputs and
weighted sum as the direct arithmetic control. The program checks
five inputs before timing. Both the builds and the nine shuffled
runtime samples per job used CPU 4 on an AMD EPYC 9V74 under x86-64 Linux.

| Release backend | Direct median | Public builder median | Direct / builder Chapter 13 checking |
| --- | ---: | ---: | ---: |
| LLVM | 1.50 ns | 1.48 ns | 5.2 / 842.8 ms |
| Cranelift | 4.69 ns | 13.88 ns | 4.8 / 300.0 ms |

LLVM emitted the same text bytes for both programs. The small difference
in the samples is noise. Cranelift's wrapper calls the implementation in
both programs. Only the builder makes two more calls to push and a call
to complete. The latter moves the record through stack temporaries
before returning the array. Isolated open and finish still match a direct
move in the [object checks](../partial/forward.py). A whole builder
includes cursor updates, calls and argument and result placement.

Each compiler timing is one observation with a warm sysroot and a
development build of the compiler, including unoptimized elaboration
and driver crates. Other checks were running on the same machine.
Chapter 13 checking precedes backend selection for these operations.
The observed spread in checking times does not establish a backend
difference. An earlier run during other builds measured 2.60 / 2.97 ns
on LLVM and 9.05 / 27.52 ns on Cranelift, with the same code hashes.

```sh
taskset -c 4 python3 perf/runtime/compare_filling.py "$PROVERB" \
    --public --cpu 4 --output /tmp/filling-public.json
```

### After generic fullness contracts

A [second public builder run](records/filling-contracts.json) used the
same command and CPU with the empty construction and contract changes.
It had nine shuffled release samples per function. LLVM emitted identical
text and the two medians were both 2.30 ns. Cranelift measured 5.41 ns
direct and 16.44 ns for the builder. The two pushes and the finish
helper are still calls. During this run, other compiler tests shared
the host. The absolute timings varied even for identical code.

To isolate this last change, the Cranelift text for the public builder
was compared with a build after the generic empty constructor, before
adding the fullness predicate. Both hashes began with `e664c6268890`.
The earlier recording above predates other code generation changes.
The [separate contract checks](../partial/README.md#generic-fullness-contracts)
cover the cost of passing initialization evidence through generic calls.

### Borrowed storage and scalar placement

The public two-push Filling check was repeated before and after the
Cranelift local placement changes, with both compilers using the same
standard library. The comparison used the public path of
`compare_filling.py`, CPU 3, x86-64 Linux, release objects and nine
shuffled timed rounds after calibration. Each object was also checked
on five inputs. Entries are median ns per call including the harness
adapter.

| Release object | Before | After |
|---|---:|---:|
| LLVM arithmetic control | 1.66 | 1.71 |
| LLVM Filling | 1.68 | 1.71 |
| Cranelift arithmetic control | 4.99 | 4.85 |
| Cranelift Filling | 15.29 | 14.56 |

The LLVM machine code hashes matched across all four objects. On
Cranelift, two pushes still cost about three times direct arithmetic.
An earlier run overlapping the test suite measured 15.44 and 13.29 ns
for the two Cranelift Filling objects. The repeats support a smaller
gap after the change, with uncertainty about its size. The separate
[borrowed storage tests](../partial/README.md#borrowing-full-storage)
cover a different question, the cost of a full view of existing data.
