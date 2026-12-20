# LLVM backend

The backend receives [packed bodies](../codegen/README.md#packed-bodies-for-ahead-of-time-compilation)
after shared planning. Release builds can specialize a whole-function
reduction for the target. Recursive cost analysis decodes tiny self-callers
for repeated inspection. Ordinary lowering reads indexed instructions. Shared code checks the byte
bound across diffusion passes and the numerator and partial sums for
a requested lane count. LLVM chooses the instruction set, lane count
and size cutoffs. The shared scalar body also works on baseline x86-64.
Its statement IDs cannot reuse fill sites from the original function.
For a [small evaluated domain](../codegen/README.md#scalar-alternatives),
release lowering appends the fallback to a private constant array and
clamps the unsigned argument to that last slot before the load. The
shared planner owns eligibility and evaluation. Search ranks arrive as
ordinary scalar runtime IR and need no target strategy.

See [portable array fusion](../codegen/README.md#portable-array-fusion).

This backend lowers verified runtime IR directly to LLVM IR and emits PIC
ELF objects for Linux x86-64. It does not translate through C. The default is `libLLVM-23.so`. Set
`PROVERB_LLVM_LIBRARY` to the absolute path of an LLVM 23 or 19 shared
library to override it. An unavailable library fails the build. The
[installation instructions](../../../README.md#llvm-setup) show how to use Rust's
LLVM 23 on Linux. Choose the ELF file, since Rust's similarly named
`libLLVM-23-rust-*.so` can be a linker script. The
selected library must export the LLVM C API and the x86 target.
Other backends and `check` do not load LLVM. The version is checked before
initializing the target. Rust builds need neither LLVM development headers
nor `llvm-config`; the small C API boundary is isolated in `src/llvm.rs`.

For release x86-64-v4 and native AVX-512F, a complete counted loop
that fills one or two fixed arrays with shifted words from a wrapping
affine recurrence can use a vector prefix. The [shared matcher](../codegen/src/optimize/affine.rs)
requires distinct local slots and a proved unit increment.
The lowering preserves the original scalar loop for nonzero starts and
the tail. See the [derivation, measurements and costs](../../../perf/runtime/hand/README.md).

In release builds for baseline x86-64, a small loop filling a fixed
array of at least 256 elements from a wrapping multiply and add by
constants can request 16-way unrolling. The matcher requires a single
indexed store and a proved unit step of the same index. A constant right
shift of the generated word is allowed. LLVM still checks legality.
No memory, range or overflow assumptions follow from matching the loop.
See the [measurements and size costs](../../../perf/runtime/STREAMING.md).

`emit` performs shared backend preparation; `emit_prepared` reuses it.
`emit_executable_prepared` additionally requires the sealed entry token from
checked core. Both compilation profiles accept the same concrete runtime IR,
including generic specialization and dictionary callbacks. Supported forms
match Cranelift: fixed integers, bool, unit, structs, tagged enums, arrays,
slices, borrowed arguments, function pointers, immutable statics and the five
explicit model memory bindings. Unknown trusted calls require an explicit
binding. Publication eligibility remains shared backend policy.

Development uses LLVM's `default<O0>` pass pipeline and no machine optimization;
release uses `default<O3>` and aggressive machine optimization. There is no
fast math, LTO, source debug information, unwind
information, incremental LLVM object cache or cross compilation. The x86-64 baseline CPU
makes output independent of the build machine's optional instructions.
Use `--target-cpu x86-64-v2`, `x86-64-v3`, or `x86-64-v4` for a fixed
deployment level. `--target-cpu native` asks LLVM for the build host's CPU
and feature overrides. Those binaries can require instructions unavailable
on other machines. Both the target machine and retained IR use the selection.
Objects retain frame pointers. Core target assumptions must match the host.

### Release tuning

[Cost heuristics](src/tuning.rs) have no power to remove an operation
or assert a new fact. They run in release only. See the
[original measurements](../../../perf/runtime/ASSEMBLY.md) and
[broader comparisons](../../../perf/runtime/BROAD.md).

After verification, binding and foreign ABI checks, release builds lower
the closure of the executable entry and every named export. Shared
`Prepared::for_roots` traversal follows direct calls, function addresses,
statics, dictionary methods and drop glue. IDs stay stable. Development
builds keep all bodies for inspection.

* For small private functions taking up to three integers, look for two
  self calls in one block with distinct proved decrements in the same
  argument and unchanged values in the remaining slots. Emit one
  private copy. Direct self calls in the original go to the copy, whose
  calls go back to the original. Ordinary function addresses are unchanged.
  LLVM can inline the copy and reuse a common result if it proves that
  legal. No purity, termination or absence of overflow is assumed.
* For a two-argument recurrence called with a small u32 literal (1–3),
  consider separate bodies for levels zero through that literal. One
  self call must preserve the argument and one or two must decrement it
  by one. Expand the same-level edge once at positive levels if a
  descending call also changes the other argument. Limit this to four
  families per module and seven extra bodies per family. Every clone
  takes the full arguments. Indirect calls, dynamic callers and a
  decrement from level zero use the generic function. LLVM must
  establish any actual constant or redundancy itself.
* On native AVX-512F or fixed x86-64-v4, discourage vectorization of
  simple nested word-marking loops with a variable step. Vector trip
  count setup can require several integer divisions. Require a separate
  enclosing backedge and leave standalone loops alone. The hint changes
  LLVM's cost decision without changing iteration or dependence semantics.
  The wrapping arithmetic recognizer in proverb-codegen is shared with
  Cranelift and checks the wrapper body independently of its name.

### Verified byte maps

The [shared plan](../codegen/src/optimize/byte_map.rs) separates a
complete, independent byte map from calls inside early-exit loops.
A scalar lookup widens the unsigned index before GEP. If the entire
low half is constant, a branch avoids a dependent load on that path.
The original helper remains available at other call sites.

Only native builds with AVX-512BW and VBMI can select the
[64-byte prefix](src/lower/byte_map.rs). Fixed x86-64-v4 lacks that
guarantee. Two register lookups use seven index bits and a select uses
the high bit. A constant half needs no lookup. The generated code checks
address order and distance before entering the prefix. The last 1–63
bytes use masked reads and writes. A possible forward dependence
selects an ordered loop using just lane zero of the same mapping.
It loads and stores exactly one byte per iteration, so a later input can
observe an earlier store. Neither path falls through to a second copy
of the original classifier. No alias, alignment or extra readability
promise follows from this check. See the
[comparison with hand assembly](../../../perf/runtime/streams/CLASSIFY.md).

### Closed reductions

The [post-verification invariant](../codegen/README.md) applies here.
No search, new proof terms or new assumptions are permitted. The
[shared planning stage](../codegen/README.md#planning-optimizations-on-verified-runtime-ir)
matches a bounded statement tree in [reduce.rs](../codegen/src/optimize/reduce.rs).
It checks the entire function, including the return, loop exits, index
updates, uses of temporaries and both branches of absolute difference.
It recognizes pure wrapping wrappers by body. The matcher ignores only
runtime no-ops. Any extra operation, unmatched use or unsupported shape
keeps ordinary lowering. No source names or benchmark constants select a rule.

* AVX-512F permits direct accumulation of products from two affine streams.
  The entire producer and consumer must start at zero, cover the same
  multiple of 64 and have no observable result except the wrapping sum.
  The scalar tail of a standalone fill remains mandatory in other cases.
* With AVX-512BW, two unsigned byte streams can feed a sum of products
  through signed 16-bit lanes. Each input fits exactly, each pair sum
  is at most 130,050 and the final sum wraps in 32 bits. The length
  must be at least 256 and divisible by 128. Native AVX-512 VNNI can
  instead compute dot(x, y − 128) − dot(x, −128) using the unsigned
  times signed byte instruction. Both partial sums wrap modulo 2³².
  Fixed x86-64-v4 makes no VNNI assumption.
* Byte absolute differences can use a byte reduction under the same
  CPU requirements. Inputs are shared byte arrays, unsigned words
  masked to at most 255 or logically shifted right by 24–31. Keep
  both operands in the same layout. The other bytes in a projected
  word are zero. Accumulate in 64 bits and truncate once. The input
  count must be at least 256 and divisible by 64.
* For neighboring samples the private array may disappear when only
  the reduction uses it. Carry the last sample into the next block.
  Duplicating the first sample contributes zero. For a wrapping
  index-times-stride source, advance by adding one vector's stride
  modulo 2³². A right shift by at least eight followed by XOR with
  the original word cannot affect the high byte.

* [Threshold reductions](../codegen/src/optimize/reduce/threshold.rs)
  accept either a shared array of unsigned words or one complete private
  affine fill. Every use of the stream must be accounted for. Only the
  modular sum can escape. A comparison of a shifted word with `t` can
  compare the original word with `t << k` when the shifted threshold
  fits in a word. This uses the original wrapping arithmetic and introduces
  no no-wrap flags.
  * For a chain of up to eight ordered constant cutoffs, the common
    number of trailing zeros determines the required high bits. If one
    through four bits suffice, every possible input in a slot gets the
    same weight. The [selector](src/tuning.rs) expands repeated weights
    into a 16-entry table. [Lowering](src/lower/threshold.rs) requests
    a register permutation and accumulates four independent wrapping sums.
  * For neighboring comparisons against the same cutoff, complementing
    both predicates preserves inequality. On little-endian x86 the first
    lane becomes the low bit. A funnel shift inserts the preceding block's
    last predicate. Seed it with the first predicate itself to suppress
    a false leading transition. XOR and population count then count each
    adjacent change exactly once. The last word is never paired with a
    fictitious successor.
  * Both paths require whole blocks of 64 words and AVX-512F, with a minimum
    of 256 words for shared arrays and 1,024 for generated streams. Only
    the permutation is target-specific. LLVM selects the instructions for
    comparison, funnel shift and population count on the chosen CPU.
    Unsupported shapes retain the original consumer and may still use
    an independent affine prefix.

* [Sliding windows](src/lower/window.rs) require AVX2 or AVX-512F
  and at least 1,024 byte-valued samples. The vector body consumes
  64 samples. A final partial block carries the previous samples and
  rise bit. Generated streams may advance extra lanes with wrapping
  arithmetic. Shared inputs load exactly the remaining elements, then
  pad the register and suppress any output past the end.
  * For shared bytes, form one load per nonzero tap at its own offset.
    The trip count is the number of complete windows, or the number of
    real edges for peak counting. The latest load therefore ends at the
    last sample. For generated or projected words, use the current and
    preceding blocks to form the overlapping windows.
  * A peak ends a run of strict rises. Mark lane `j` when sample `j`
    exceeds its predecessor. Generated and projected inputs use an initial
    unsigned maximum to suppress
    a fictitious rise. Shift that bit mask left with the previous block's
    high bit as carry and count bits set in the shifted mask and clear in
    the original. This counts the first point of a flat top exactly once.
    No successor is appended to the last sample. For direct byte peaks
    on AVX-512BW, request eight-way unrolling when the number of full
    blocks is divisible by eight. Keep the separate partial block.
    See [unrolling measurements](../../../perf/runtime/PIPELINE.md).
  * For a filter of length `k` (2–7), lane `j` ends a window. Mask the
    first `k-1` lanes of block zero for generated or projected streams.
    Mask only the lower half as all the upper lanes are valid. Group equal
    weights. If weights `x`, `y` and `x+y` are present, distribute the
    last group's samples into both smaller groups in descending order.
    This preserves each numerator modulo 2³². Shift each result before
    accumulation. With AVX2 or AVX-512BW the selector may use 16-bit
    lanes. Given maximum
    numerator `M = 255 * sum(weights)`, this needs `M <= 65535`,
    `shift < 16` and `(M >> shift) * ceil(count / 64) <= 65535`. The
    nonnegative coefficients bound all partial sums. Widen the lanes
    before horizontal reduction. If a bound fails, keep 32-bit arithmetic.
    For a high-byte projection with shift `s` in 24–31, little-endian
    halfword `2*j+1` contains bits 16–31 of word `j`. Shifting that
    halfword by `s-16` gives exactly the original unsigned result.
    LLVM can then use a two-source word permutation to pack the samples.

* [Multipass diffusion](src/lower/diffusion.rs) uses the same size
  threshold and requires AVX2 or AVX-512BW. The selector checks the
  sum of weights `S` is positive, `255*S <= 65535`, `shift < 16` and
  `S <= 2^shift`. These bounds preserve the byte maximum inductively
  through every rounded update. Two private 16-bit rows alternate roles.
  The endpoints stay zero and the final pass feeds a 32-bit wrapping
  reduction directly. For a short last block, repeat a complete in-bounds
  block ending at the last interior element. Repeated stores agree since
  the source is immutable throughout the pass. Mask repeated contributions
  in the final sum.

See [arbitrary lengths, diffusion and AVX2](../../../perf/runtime/STENCILS.md),
[window measurements](../../../perf/runtime/WINDOWS.md),
[threshold measurements](../../../perf/runtime/THRESHOLDS.md) and
[external input tests and assembly](../../../perf/runtime/external/README.md).

### Proofs and integer lowering

Core's `prim_bound` checks the obligation on a primitive. Chapter 13 erasure
carries its mode to the same operation in runtime IR. [facts.rs](src/facts.rs)
maps that operation's proof to a local LLVM instruction. The backend relies
on the existing Core contract. The runtime IR verifier checks structure and
types and cannot reconstruct an erased proof. Producers supplying runtime IR
directly must uphold every `Proved` mode and `ReturnBelow` postcondition.

A checked internal `u32` return with a literal exclusive upper bound
can carry [evidence from the signature](../erase/src/chapter13/body/postcondition.rs).
Only when every return carries a bound do we emit LLVM's `range` return
attribute, taking the largest limit across exits. This communicates the
bound to callers even before inlining. A plain return disables the attribute.
For a proved unsigned subtraction between two reads, the difference has
`nuw`. We also emit `llvm.assume(lhs >= rhs)` on those exact SSA operands
so other uses can exploit the relation even if the difference dies.

| Proved operation | Consequence for LLVM |
|---|---|
| Add, subtract, multiply, signed negation | `nuw` for unsigned arithmetic or `nsw` for signed arithmetic |
| Narrow to unsigned | `trunc nuw` because all discarded bits are zero |
| Narrow signed to signed | `trunc nsw` because the discarded bits repeat the retained sign bit |
| Narrow unsigned to signed | `trunc nuw nsw` because the retained sign bit and discarded bits are zero |
| Same-width change of signedness | `llvm.assume` that this input's sign bit is clear. Core checks nonnegativity or the signed maximum |
| Signed to wider unsigned | `zext nneg` since a negative input cannot fit |
| Signed division or remainder | Direct `sdiv` or `srem` because Core excludes zero and MIN with −1. The result may have a remainder |

Checked, wrapping and overflow-flag operations gain no assumptions. Signed
division and remainder protect LLVM from MIN with −1 outside proved mode.
A nonnegative literal count below the value width permits a direct right
shift, or a proved or wrapping left shift. Checked and flag-producing left
shifts still check for lost bits. Other counts retain large-count handling.
A checked Core proof of False becomes an LLVM `unreachable` terminator.
This includes the impossible arm of a proved unwrap. For two variants the
verifier guarantees distinct tags covering 0 and 1. Lowering first tests
`tag < 2`, then compares the tag with the first arm's variant. This lets LLVM
simplify dispatch independently of validation. Other arities use a switch.
An invalid tag still reports a runtime error. Assertions, explicit aborts and
allocation failures still call libc `abort` at O3. New facts must identify
the exact Core obligation, preserve it through erasure, test the corresponding
LLVM condition and its negative controls, and measure optimized code.

### Memory

Core checks fixed-array element indices strictly below the length and range
endpoints at most the length, in order. For a nonempty array with positive
stride and at most 2³¹−1 bytes, the backend emits `llvm.assume` on the
specific index just loaded. A 32-bit index then permits `zext nneg`.
Scaling by stride, subtracting ordered endpoints and narrowing the difference
to 32 bits all preserve both signed and unsigned values. Only these integer
calculations receive both no-wrap flags. A slice element with storage instead
uses the length loaded from that same descriptor and an unsigned index
comparison. For a subslice with storage, assume the upper endpoint is
at most the same descriptor's zero-extended length. Its length subtract
preserves both signed and unsigned 64-bit values. Narrowing to 32 bits
only preserves the unsigned value. For dynamic ranges of either represented
kind we can express the order as `lo < hi + 1` in 64 bits because the
endpoint fits in 32. This also exposes remainder by the endpoint count.
See [the paired measurements](../../../perf/runtime/TRANSFER.md).
Direct producers of runtime IR must uphold the same index, range and
unreachable obligations as erasure.

When a [fused producer](../codegen/README.md#portable-array-fusion) has
already visited `x[i]` for every `i` in `0..n` on a shared u32 array,
its original checked reads require the first `4*n` bytes to be readable.
The selected scalar replacement preserves this via a `dereferenceable`
operand bundle on `llvm.assume` at entry. The original producer was
unconditional, pure and total, with no intervening lifetime change.
LLVM may now vectorize a consumer with an early exit. This conveys no
extra alignment or exclusivity. See the [positive and negative IR checks](../../../perf/runtime/external/prefix_checks.py).

Release executables with an [entry token](../codegen/src/entry.rs)
for the exact program can use [borrow attributes](src/abi.rs) on internal
definitions. The whole signature must consist of plain scalars and
borrows of scalars or flat fixed scalar arrays, returning a scalar or
unit. Under `values.exclusive` and `values.exclusive.extent`, mutable
borrows carry `noalias` and shared borrows carry `noalias readonly`.
Shared reads may coincide. The restriction concerns locations changed
during this call. It gives no extra pointer alignment, lifetime or
speculative read permissions. Library builds, raw IR, foreign signatures
and pointer-bearing representations retain the conservative ABI. See the
[measurements and limitations](../../../perf/runtime/GUARDS.md).

For these definitions, a leaf without calls, address formation, shared
case bindings or slice formation also gets `nocapture` on the borrows.
For a nonempty borrowed fixed array of u8 in such a leaf, the checked
place also supplies a readable extent. Its N bytes are live at entry
even when a search exits at the first element. The definition receives
`dereferenceable(N)` with no extra alignment. This allows LLVM to compare
several bytes at once. Other element types, empty arrays, raw IR and
foreign entries get no such definition attribute. See the
[assembly comparisons](../../../perf/runtime/streams/LANES.md).

Independently, direct calls borrowing a whole, nonempty private stack
slot can pass `noundef nonnull align 8 dereferenceable(N)`. The alloca
establishes the alignment and N is the layout size. Projected fields and
forwarded borrows do not inherit those attributes. A mutable argument can
still be read, so its mode alone cannot justify `writeonly`.

A packed `Order` over parameter slots and literals becomes an unsigned
comparison and `llvm.assume` at its original program point. Relations on
other locals remain available to shared folding only. Exporting every
loop invariant disabled a packed store in the resizing map. The verifier checks widths and the form of the
operands. As for proved arithmetic, the truth of the assertion comes
from the producer. See [the comparison with Rust](../../../perf/runtime/ORDERS.md).

Object accesses do not add `inbounds`. Aggregate
assignments and MoveBytes use `memmove` because storage can overlap.
CopyBytes has an explicit disjointness contract and uses `llvm.memcpy`.
Both intrinsics permit null pointers when the length is zero. Repeating
an 8-bit integer or a literal integer whose stored bytes are all equal
uses one `memset`. Other repeats store the first element and copy disjoint
prefixes, each at most as large as the initialized region. Temporaries are allocated
in the function entry, so loops do not accumulate stack allocations.
Zero-sized values consume no storage or ABI payload; effects still execute.

Native layouts are shared with Cranelift in `proverb-codegen::native_layout`.
Private aggregate calls use addresses with callee copies and an explicit result
destination. Function pointers use this internal convention. Extern adapters
implement the Linux x86-64 System V integer-class C ABI: aggregate eightbytes,
whole-argument register exhaustion, stack arguments, and memory results.
Eightbyte marshaling uses padded storage rather than out-of-bounds loads.
Only named exports have external linkage; ordinary functions and private
extern adapters are internal. The C backend renders the common public header.
Internal representations make no public ABI stability promise.

Text lowering runs in parallel per function with deterministic assembly order.
A single LLVM module permits optimization across private functions. Each
emission owns a separate context and target machine; only API pointers and
once-only target registration are shared. LLVM verifies the input module,
each optimization pass and the resulting module before object generation.
`Output` reports lowering, LLVM setup/verification, optimization and machine
code/object emission separately. `--emit llvm-ir` retains the verified module
after the selected optimization pipeline; like `--emit clif`, this still runs
object generation. C compilation is zero for this backend; executable linking
uses `CC` and is timed separately by the driver.

`cargo xtask diff-run --fuzz 200` compares sanitized optimized C, both Cranelift
profiles and LLVM O0/O3 with Lean. `--backend llvm` runs just the LLVM pair.
The testkit also executes the accepted Lean fixtures, rejects invalid inputs,
compares generic source in both compilation strategies, checks separate C
callers and shared-library symbols, exercises C aggregate register/stack
boundaries, and checks deterministic output across worker counts. Native
objects are not sanitizer-instrumented. These are differential regression
tests, not a proof of backend equivalence.

The same lowering handles 128-bit internal scalars using LLVM `i128`,
including the signed and unsigned overflow intrinsics. Linking may need
the system compiler runtime for wide division and remainder.

### Mask reductions and first matches

For checked release executables on x86-64-v4 or a native target with
AVX-512F and BW, [scan lowering](src/lower/scan.rs) consumes a
[closed scan](../codegen/README.md#checked-byte-prefix-scans). Only
read-only iterations over live fixed byte arrays qualify. The checked
borrow supplies the storage for looking ahead on a first match. No
alignment stronger than one is used and overlapping reads are legal.

The low bit of a comparison mask corresponds to the earliest byte on
little-endian x86. Population count implements a count and trailing zero
count finds the first match. A masked load covers the last 0 to 63 bytes.
Mask the comparison again so zero-filled inactive lanes cannot match.
For search the bit immediately after the active lanes serves as the
end sentinel. Full blocks only use nonzero trailing zero count after a
hit. Other targets and unsealed entries keep ordinary lowering. See
[measurements](../../../perf/runtime/streams/SCANS.md).
