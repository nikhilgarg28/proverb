# Backend preparation

## Invariant after Core verification

**No proof search or proof generation after Core verification.** This
covers erasure, specialization, preparation, optimization and every
backend in both profiles. No calls back into elaboration, synthesis of
proof terms, new proof obligations or solver queries. See
[D16](../../../design/decisions/elaboration-searches-checker-only-checks.md)
and the [compile-time policy](../../../design/performance.md).

Consume checked facts at the operation they justify. Fixed, deterministic
consequences of those facts, types, control flow and construction invariants
are allowed. For example, erasure can mark a generated increment safe inside
a loop guarded by i < n. Document why each such rule is valid once, test
its boundary and retain ordinary lowering if any premise is missing.
A successful pattern match alone grants no arithmetic or alias promises.
LLVM's own analyses and structural IR verification remain enabled.

CI checks the production Cargo dependency graph for a path back to the
elaborator. Review new rules for locally implemented search as well.

## Packed bodies for ahead-of-time compilation

The [shared handoff](src/packed.rs) has three steps.

1. `Prepared::plan_body` looks at the linked, verified program. This is
   where we can see helper bodies, inspect call chains and record all
   dependencies. The policy allows the original body, portable scalar
   rewrites, or full planning including summaries for target selection.
2. `Planned::pack` freezes the selected body. All three AOT emitters
   consume its counted PVIR instruction stream. They use the same
   encoder as [packed Jitter units](#packed-ir). AOT keeps module IDs
   and borrows the matching declaration, local types and entry statement.
   A Jitter record instead renumbers references locally and includes a
   versioned header, with signatures for imports and only one definition.
   Its persistent format and validation rules are unchanged.
3. The backend reads instructions by statement ID. The offset index,
   control-flow and call summaries, and result bound come from that
   exact body. LLVM can also select a complete implementation using
   the attached plan. Original site IDs never index a rewritten body.
   No proof search takes place at this boundary.

This is an in-process representation. The verifier and planner retain
their arenas. Module declarations, layouts and helper recognition still
use the linked program. Repacking an already validated, decoded Jitter
unit is unnecessary. A live image caches original streams by function,
dropping changed items on patch. Replacement streams live on the
corresponding plan and follow its full dependency invalidation rules.
Cranelift declines rewrites that would inspect a helper outside the
current cacheable object.

## Folding guards on the shared release path

[Guard selection](src/optimize/guards.rs) uses the ordinary scalar plan
before packing. The verified arena has single-parent nonempty statements.
Keep a call and its effects, replace a decided comparison with its boolean
value, select its reachable arm and empty the discarded subtree. A later
short-circuit operand runs exactly when the source would evaluate it.
The pass can look through a single-test loop wrapper only when every
path exits and no continue targets it. An arm consisting solely of
Core's `Unreachable` can also be discarded. An explicit abort or effects
before an unreachable instruction rule out that shortcut.

A proved unsigned subtraction implies the minuend is at least the
subtrahend. A proved unsigned sum is at least either summand. A constant
operand can also bound a u32 result. Use these facts only on adjacent,
unchanged locals. A direct call returning below a literal on every exit
supplies an interval starting at zero. A plain return cancels the bound.
The normal direct-callee invalidation covers that dependency. A checked
runtime operation, wrapping operation or guessed precondition supplies
no such evidence. The pass declines other bodies with an existing
specialized plan and uses the planner's size limits. It creates no new
proofs. See the [measurements](../../../perf/runtime/GUARDS.md).

## Planning optimizations on verified runtime IR

[Prepared::optimization](src/optimize/mod.rs) analyzes one selected function
before lowering. The immutable plan uses original IDs for fills and
reductions. A scalar alternative owns a separate statement arena. Planning
never changes the verified arena. A backend can
decline every candidate and still lower the original body.

1. [Shared facts](src/optimize/facts.rs) describe an unsigned 64-bit counter,
   a constant exclusive limit, the exact exit and backedge, and an increment
   carrying the existing `Overflow::Proved` marker. The starting index and
   effects of the body remain separate obligations. Only `End` is ignored.
   A mask or defined logical shift supplies a conservative unsigned upper
   bound. The byte projection requires an upper bound of 255.
2. [Affine fills](src/optimize/affine.rs) match every producer operation,
   require distinct private slots and record the recurrence and outputs.
   A fill has no fixed vector width. A direct wrapping helper is accepted
   only after inspecting its complete body.
3. [Closed reductions](src/optimize/reduce.rs) check the entire use chain,
   including initialization, aliasing, control flow and return. A fused dot
   refers to the original producer by statement ID. Both candidates survive
   so a backend can still accelerate the fill if it declines fusion.
   [Threshold recognition](src/optimize/reduce/threshold.rs) accepts
   a shared stream or a single affine producer. It checks ordered decision
   arms, their exact exits and the reduction update. Concrete table size,
   mask width and CPU requirements belong to the backend.
   [Window recognition](src/optimize/reduce/window.rs) requires a complete
   producer of byte-valued samples, a private buffer, a reset index and
   a reduction returning only the sum. The last possible read must end
   exactly at the last produced sample. The recognizer tracks index
   offsets separately from linear combinations of sample values. It
   accepts proved constant offsets, wrapping adds and constant wrapping
   multipliers, with one right shift per output. It declines coefficient
   overflow and any unaccounted use or effect. A second shape checks the
   exact branches of a strict rise followed by a non-rise. Both reuse
   existing erasure facts without creating new proof obligations.
   A separate diffusion plan checks a zero-initialized second row,
   both endpoint stores, both directions of a three-tap update and
   the final wrapping sum. Each interior assignment must write exactly
   the center position and read exclusively from the other row. The
   two steps must have the same coefficients, bounds and right shift.
4. [Portable array fusion](src/optimize/fuse.rs) builds ordinary runtime
   IR for the C, Cranelift and LLVM release paths. It consumes a complete
   map and a guarded consumer returning a scalar result. See
   [the checks below](#portable-array-fusion).
5. [LLVM selection](../backend_llvm/src/tuning.rs) checks target features,
   profitable sizes and exact coverage for paths without a scalar remainder.
   [Emission](../backend_llvm/src/lower.rs) consumes the selected strategy.
   Optimized LLVM consumes the plans on x86-64-v4 and native AVX-512F.
   Fixed x86-64-v3 and native AVX2 additionally support window and diffusion
   plans. The other plan families retain their existing feature checks.
   Metadata-only unroll hints and recursive cost heuristics remain separate.

Functions above 512 statements or 128 parameters skip planning.
Loop-free functions need a small scalar guard to qualify. The scan allows 16 loop nodes, including control-flow
loops introduced by erasure. Each block flattening follows at most 96
child edges, even with shared subtrees. Closed reductions additionally
require at most three parameters and 128 statements, except for the
five-loop diffusion shape which allows 192 statements. A budget miss
preserves ordinary lowering.

A live `VerifiedProgram` owns a sparse per-function cache, including
negative results. Each entry is initialized once outside the directory
lock. A verified patch with stable types, imports and publication names
can retain completed entries. Drop edits, in-flight entries and every
direct caller of an edited function, even on a body-only change.
An unchanged wrapper signature says nothing about its arithmetic.
Bounded evaluation also records every transitive function it inspects,
including on failed attempts. A change to any of them evicts the plan.
Any new cross-function rule must extend dependency tracking. There is
no persistent cache across CLI processes.

LLVM reports two worker-time counters in `--timings-json`.
`runtime-ir-optimize.work_ms` covers planning and target selection on
eligible paths. `runtime-ir-pack.work_ms` covers packing or cache lookup.
Both are included in `codegen-llvm`. Decoding is part of lowering.
C and Cranelift include these costs in emission and lowering.
See the [measurements and next candidates](../../../perf/runtime/OPTIMIZATION.md).

### Scalar alternatives

[Bounded evaluation](src/optimize/bounded.rs) accepts a one-argument
u32 wrapper with an unsigned upper guard, a literal fallback and a call
to a directly recursive helper. Evaluate the erased low branch for **every**
input through the limit (at most 256 entries). All calls must be internal
and by value. The interpreter supports u32 arithmetic and comparisons,
booleans, overflow pairs and local control flow. It distinguishes wrapping,
overflow flags and operations that must fit. Any unsupported operation on
an executed path, overflow on a checked or proved operation, or exhausted
budget discards the entire table. Limits include 48,000 interpreter steps,
64 calls deep, eight callees and 4,096 memo entries per plan. The shared
summary includes the fallback. LLVM can emit it in release mode.

[Byte classifiers](src/optimize/bounded.rs) use the same evaluator over
all 256 values of a verified by-value u8. Keep bytes distinct from words
until the actual widening operation. Require an internal, call-free helper
returning u32. Every path taken must terminate in the budget and return a
byte-sized result. A single outlier, unsupported effect or possible trap
discards the candidate. No input distribution or user-supplied contract
licenses omitting an entry.

There are two consumers. Both are tied to original statement IDs and
disabled when a different scalar body is selected.

* Inside a loop containing a backedge and a return, group direct calls by
  callee. Offer at most four tables with a shared 48,000-step budget.
  The loop shape and cost filter (five conditionals, at least one proved
  arithmetic operation, up to 48 locals and 192 statements per helper)
  concern profitability only. A separate 2,048-step walk bounds the
  search for call sites. Other calls keep their original semantics.
* For a [complete byte map](src/optimize/byte_map.rs), require the guarded
  dynamic length, exact array capacities, same-index read and write,
  pure narrowing, a zero start, the proved unit increment and no other
  live state. A backend may process whole blocks if it preserves memory
  dependencies. Each byte observes previous stores in forward order.
  Only the unchanged count is live at the exit. An ordered fallback
  can reuse the same complete table in place of the original calls.

Both forms depend only on the caller and its direct callees. The existing
patch invalidation covers the narrowing wrapper and classifier, even on
a failed match. See the [workloads](../../../perf/runtime/streams/CLASSIFY.md).

[Progression search](src/optimize/progression.rs) requires a complete
private fill with value `i * d`, a positive bounded stride, and a matched
lower or upper bound search. Check that the length times the largest
stride fits u32, that the midpoint cannot wrap and that the array and
stride stay unchanged. Replace the search with the rank, leaving the
query generation, both final bounds and the rest of the loop intact.
For lower bound use `bias = d - 1`, for upper bound use `bias = d`.
Compute `(min(key, length * d - bias) + bias) / d` so even the largest
key cannot overflow. Use a fixed-point reciprocal only when multiplication
fits and the worst rounding error is strictly less than one divisor unit
(`1/d`). Otherwise keep checked division. Both alternatives consume
existing verified runtime IR. Neither invokes Core or produces proofs.

### Portable array fusion

The release driver opts into scalar fusion on the prepared image. It
preserves the policy when LLVM selects roots. [Plan::rewrite](src/optimize/mod.rs)
selects a portable scalar implementation before target selection.
A replacement hides the original statement-indexed fills. It retains
the whole-function reduction summary, including references to its own
producers. A backend can specialize this summary without recovering
the pattern from transformed code. LLVM consumes the shared body when
the target declines that specialization. Cranelift skips fusion across
object boundaries when the caller could depend on another object's
helper body. Development builds retain ordinary lowering.

* [A pipeline](src/optimize/pipeline.rs) contains one to three maps.
  Each private array has the same extent of at least 64 u32 elements.
  A later stage can use any earlier output at exactly the current index,
  even more than once. Require a complete fill from index zero
  through its full extent. The body has fresh scalar temporaries and a
  single indexed store that discards the previous element. No loop-carried
  producer state is allowed. The same counter is explicitly reset.
* Each element is a total expression of the index, constants, by-value
  scalar parameters and shared inputs at that index or a fixed index. Check the
  source length before forwarding. Allow wrapping arithmetic, bitwise
  operations, counts, copies, wrapping or proved conversions and proved
  addition, subtraction and multiplication. Each moved operation retains
  its overflow mode and gets precisely the original operands for that
  element. Division, checked arithmetic that can abort and opaque
  calls prevent fusion. A direct wrapping helper needs the existing
  whole-body check.
* Replace an immutable local struct or array of one to four u32 values
  by its fields when every use projects a constant field or index.
  Capture only constants, unchanged local values and immutable input
  reads. A dynamic projection or whole-value use prevents replacement.
* Partition each producer in order. A total step depending only on
  constants, by-value arguments, fixed shared reads and prior invariant
  steps can run once before the consumer. The producers were nonempty.
  No call can mutate the inputs or observe the private storage.
* A shared u32 input read at the induction variable on every iteration
  of a complete producer supplies a readable prefix. Its extent is the
  producer length even when the input is larger. A literal subscript cannot
  establish a prefix. The fact belongs only to that selected replacement.
* The consumer may return early. Its guard establishes no trip count.
  Moving a total map to a read site can skip unused work without losing
  effects. Permit up to eight stable initial values and sixteen trailing
  scalar assignments. Check their reads and destinations too. Reject
  nested backedges so the cost estimate still counts all uses per iteration
  and a binary search remains eligible for the rank rewrite. Rolling reuse
  and factor extraction still need a counted loop.
* The consumer can branch, compare, wrap, accumulate or perform checked
  scalar operations. It cannot change parameters, store through an address,
  expose the array or reuse producer temporaries. Each original read
  supplies its own checked index of the same type as the producer index.
  Thus a read at j computes exactly the expression the producer stored
  at j. Cloning the steps just before that read preserves short-circuit
  control flow. Separate temporaries keep two reads of one instruction
  distinct. The original counter bounds and overflow modes stay in force.
  Preserve reads of other shared arrays in place, including reads used
  to compute a gather index.
* A closed wrapping sum of a map ending in a wrapping multiplication
  by a constant can sum the unscaled values from zero, then multiply
  once and add the original seed. This is distributivity modulo 2^32.
  Save an immutable u32 parameter or fixed shared element once, before
  the loop. For a guarded gather, keep the branch and require the index
  and guard to depend only on fresh values, inputs and the counter.
  A partial sum that feeds the next index forbids factoring.
  Demand the exact accumulator update and return. Never move a proved
  or checked multiplication across a reduction.
* When there is no other candidate, a leading private repeat followed
  by one complete counted overwrite can omit the repeat even if the
  array survives. Preserve the displaced element as the original literal.
  No other access to the array is permitted before the loop finishes.
  The store expression stays in place. The verifier already checks
  that each nonempty statement has a unique parent. As a cost guard,
  restrict this standalone change to functions with top-level loops
  only. A nested search slowed down after the frame layout changed.
* [Rolling reuse](src/optimize/rolling.rs) additionally requires a
  straight-line consumer with reads at offsets zero and d, where d is
  the largest offset. Each nonzero offset must be a dominating, unchanged
  proved addition to the counter. Reject counter changes before the
  canonical increment. Require a nonempty loop and limit + d at most
  the producer extent. There is exactly one backedge.
* Seed d scalar locals with map(0) through map(d−1). On entry to
  iteration i, local j holds map(i+j). The first read at offset d
  computes map(i+d) once, using the existing proved index. Copying
  from low to high before continuing restores the invariant for i+1.
  No element beyond the final window is evaluated. All computations are
  total and independent of the consumer state, including the initial seed.
* Work is limited to 192 input statements, 96 locals and eight steps per
  producer. Direct substitution permits sixteen steps. Rolling candidates
  have at most five seed values and at most 48 replicated steps
  across the seed and loop. Select
  a single read site, two sites for a one-step map, or two sites for a
  longer map with a distance of one or two. Other candidates remain
  measurable. Read counts describe source sites.

[Pipeline measurements and assembly comparisons](../../../perf/runtime/PIPELINE.md).

[Rolling measurements and LLVM parity checks](../../../perf/runtime/ROLLING.md).

[Cross-backend measurements and negative results](../../../perf/runtime/PORTABLE.md).

## Runtime IR verification

`verify` checks the structural and runtime typing invariants of erased IR.
`Prepared::new` additionally validates foreign publication and the signatures
of directly called or addressed trusted bindings. Its immutable borrow lets a
driver time preparation separately and reuse the result for backend emission. Header generation uses
`Trait::new` (also exposed as `verify_interface`), which needs no
implementations of trusted declarations. Its immutable borrow lets header
rendering reuse verification.
Functions are verified independently in parallel, with deterministic errors.

`Prepared::for_roots` checks every supplied binding in the selected closure
before reporting a missing one. Corpus tests count `MissingBinding` separately
for programs with proof-only declarations. An invalid root or incompatible
binding always fails the check. Both cases prevent execution.

This is a compiler invariant check, not a replacement for core checking. Erased
IR has lost the evidence needed to check ownership, initialization, permissions,
proofs and valid pointers. Only `Checked13` core may enter erasure. Verifier errors
are compiler bugs; they identify the function and statement arena entry to help
reproduce them. The verifier adds no assumptions to checked source programs.

Types are uniquely interned. Pointees, array/slice elements and function-pointer
signature types precede their container; nominal aggregate references may point
forward. Integer constants retain their signedness, width and checked range.
Static initializers are closed scalar constants (or arrays of them), and direct
static writes and mutable arguments are rejected. Array/range shapes and indirect
call signatures are checked. The current runtime length representation is u32;
arrays longer than that representation are unsupported. The verifier checks
initializer lengths before expanding any element checks. A verified local
patch preserves unchanged initializers only when function signatures match,
since a table may hold any function address. By-value aggregate cycles
have no finite layout.
Statement children precede parents in each function's arena. Empty blocks may
be shared; other statements form a tree rooted at the body. Nonempty orphan
statements, invalid IDs, duplicate or out-of-scope loop labels, mismatched call
modes/types, bad projections and nonexhaustive cases are rejected. The check
covers all definitions, even ones unused by the selected entry point.

Runtime body verification uses the fixed-size worker loop in
`proverb-work`. Only failures need publication. Workers claim indices
in ascending order, stop dispatch on failure and finish earlier jobs.
The lowest failing index determines the diagnostic. The same loop
collects ordered outputs for parallel backend emission. Serial emission
writes the result vector directly.

Foreign publication and the five model memory bindings are shared backend
policy. C spelling and header rendering stay in `proverb-backend-c`. No wrapper
synthesizes proofs or performs automatic runtime contract checks.

Names used by the runtime and bulk-copy libcalls (`memcpy`, `memmove`,
`memset`) are reserved at publication. An exported definition must not
interpose on a helper that generated code relies upon.

Executable emission takes an `Entry` token. `EntrySource13::new` selects it
from `Checked13` before any obligations can disappear. Erasure
returns an `Executable` owning immutable runtime IR and the selected index;
its token cannot be constructed independently or reused with a clone of the
IR. All backends check this association before generating a launcher.
The original signature must be an ordinary definition returning unit or
u32 without arguments, logical parameters or permission results. The launcher
grants only the requested root permissions, each once and by value, to main or a test entry. Both
use `validate_entry_roots` before erasure. Ordinary calls must still supply
the evidence. Pure postconditions remain checked. Library emission needs no entry.

`native_layout` computes the shared Linux x86-64 layout for Cranelift and LLVM.
It is only used after verification; it does not establish source soundness.
Extern layouts obey C field order/padding. Other layouts remain private.

## Packed IR

[UnitRequest::selected](src/unit.rs) checks the selected closure against
the supported instruction and ABI subset before launch. It uses the AOT
layout algorithm and shares computed layouts across that closure. AOT
indexes a complete unit densely. Focused selection stores only the types
it visits, keyed by their verified type IDs. Each
request pins the verified revision. Only first demand builds a local
`UnitPlan` with root signature, locals, imported signatures, types and
relocations. Instructions remain in the original arena until requested.

The verified revision owns a sparse table of these plans. The first
request for a function registers a slot and releases the table lock
before localization. Concurrent requests share the slot. A plan owns
only the immutable arena and its local information, so retaining the
plan cannot retain the table. A fresh verified program has its own
table even if its function numbers or bytes match an earlier program.
A verified local link patch can transfer the previously demanded recipes.
Each recipe holds the localized header, relocations and fingerprint.
`UnitRequest::fingerprint` can read an existing digest directly even
before the request has a bound plan. On a native miss,
`UnitRequest::unpack` checks a packed record against the retained header
and fingerprint. It releases the plan table lock before decoding.
Only a missing or rejected record requires binding the recipe to the
current statements to repack them. A cold lookup uses ordinary
localization to compute the digest. The compiler moves
the index in the single-owner case, visits the preceding image's requested
slots and removes every edited function. Concurrent readers keep their
old arena and index. In-flight localization never blocks publication.
Every new selection checks its own closure, data, bindings and entry ABI.
The revision also remembers successful instruction and type checks for
each selected body, including bodies that never ran. Under the same
verified patch conditions it retains two flags for unchanged bodies.
One records slot-stack usage. The other indicates whether operands can
introduce types. Only in the latter case does first localization walk
operands again to collect callback signatures, machine words and integer
types in first-use order. A changed body must qualify again before launch.
A changed import discards both tables. The driver reports this separately
as `jitter-qualification`. A hit here does not create a plan or emit code.

[UnitCatalog::select](src/unit.rs) checks the same eligibility conditions
for Jitter. It retains one symbol directory per exact selection. A verified
patch preserving that selection marks edited members for requalification.
The next selection checks them before exposing any request, including
bodies on untaken paths. A changed root list or changed reachable edges
require a fresh directory. A duplicate symbol prevents launch through
Jitter. The directory stores indices and names only. Each catalog pins its
own revision so a delayed request still sees the corresponding body.
The directory also keeps the selected static symbols and their layouts.
An edit to any selected initializer drops the directory. The backend
can reuse its checks only for the same data plan and static slot. Its
weak key retains neither the old layouts nor the program. Export roles
are checked for each image.

A packed unit retains integer widths through 128 bits, including types
used only by literals. For example, a comparison of two `i16` constants
can return a Boolean without any `i16` local, argument or result.
Bit counts, character conversion, overflow flags and primitive arithmetic
use the same lowering as AOT, including division and signed shift checks.
A conversion flag also checks and relocates the target type, even when
only the Boolean is live. Assertions, explicit aborts and arithmetic failures
call the isolated image's non-returning `jitter_abort` with an index into
the backend's diagnostic table. The child reports the index before
aborting. The driver reconstructs the same stderr message as AOT.

A fixed-size array qualifies when its element qualifies and the shared
native layout can represent its full size. The packed type records its
length and the local ID of its element. Array literals and repetitions use
the same operand and relocation checks as other constructors. A slice
localizes its element type and uses the AOT address and length layout.
Range bounds are literals or local indices. Only the source place can
introduce a global reference in a range or length expression.

A unit can read or borrow immutable scalar data, arrays and records. The closure
checks each selected initializer once. A header includes only the data
its own function references, in first-use order,
with local type IDs. The reader depends on the symbol and layout. Only
the image owns the initializer. Whole-program verification still checks
every definition. Unit verification requires declaration-only imports.
The same walk of instruction references drives reachability, erasure
linking and the two directions of relocation. A single call can refer to
a callee and several statics.

An internal function address imports the name and signature of the
callee, including the passing modes. The unit uses the same symbol as
a direct call. A field read copies only the selected field at runtime.
All fields must qualify before launch. Jitter binds function addresses
at first import, except for tables requiring alignment above a page,
which it binds at image setup. Editing a
callee body preserves both the reader and the dispatcher. Indirect calls
use the same size and type checks as direct calls, including records
that contain their own callback. The backend can use the image’s memory
helpers for larger transfers.

For a shared generic call, the image owns the slot stack and its top.
The selected closure requests these two regions if any unit marks,
allocates or releases slots. The Cranelift backend uses one layout for
both AOT definitions and Jitter imports. An independently emitted unit
loads the image addresses through relocations. The packed form stores
the operations and their operands. It contains no process address or
initial copy of the stack. Calls within one test see the same allocations,
including a caller's still-live values across a nested call.

A witness record may refer to a type solely for its size and alignment.
The image computes these words from the selected layouts. Neither
the measured type nor a callback used solely in the initializer enters
the reader's header. Changing the table's own type changes the key.

For each selected nonempty static the image defines a single aligned
region. Source symbols use the declaration path. Witness symbols use the
receiver and complete bound, including any unprinted logical indices.
The Cranelift byte writer is shared with AOT. Each function entry becomes
a relocation to a lazy gate in the image. Editing only the initializer
rebuilds the image data without recompiling readers.

Each packed record starts with the bytes `PVIR` and version byte `4`.
The localized header carries the generated symbols for its own body and
imports. Ordinary declarations use their qualified path. Specializations,
adapters, glue and thunks use a separate digest of their structured key.
Cranelift obtains its symbol map directly from this header. Display labels
remain available for diagnostics.
Postcard encodes the header, instruction count and instruction sequence.
Indices are local. Signed and unsigned integer constants have distinct tags.
The schema is private to one compiler build. Changing enum order or layout
requires a new compiler identity. The record omits callee bodies and the
compiler's proof state.

An IR hit supplies the actual instructions used by Cranelift. The decoder
rejects trailing bytes, a different header or a different instruction
fingerprint. The compiler and target are part of the surrounding artifact
keys. A record cannot substitute for checking a program. Native cache hits
skip this decoder. The current Cranelift adapter reconstructs one owned
arena per object job, leaving unrelated records untouched.

A live consumer can pass the previous `VerifiedProgram` to
`VerifiedProgram::for_revision`. To export test bridges, pass their
function and struct names to `publish_revision`. It changes only linkage
and keeps a weak reference to the original arena. An exact patch
preserves the complete type namespace, generated symbols and data
declarations. Reuse the checked reverse type index and layout cycle
check only for this patch or the same image. A full link checks all
types even if the numbering agrees. A caller plan
can survive a change to a callee body or scalar initializer. A change to
the export map, a function name, linkage, body presence, result type or
parameter modes or types discards all prior recipes. Each launch checks
its own bindings and entry ABI.

The live driver hands the previous publication back to the compiler.
With identical exports and an exact link patch, the compiler can reuse
its storage. It drops cached unit plans before trying to take ownership.
If any reader still owns the arena, publication copies the current linked
program and leaves the old one intact. Otherwise it copies just the
relocated functions and updated scalar statics. Both paths reapply the
exports. Reuse foreign validation only when the publication mapping
and every changed function's import signature, linkage, name and body
presence match. A fresh export mapping must pass the full check even if
the underlying IR is unchanged. The `published-function` counter
reports function copies for publication only. A target without exports
shares the linked program directly. Its `DirectPublication` retains the
type index and a weak reference to the last successful link. Without a reader, the linker
can update the same function array while changing its allocation identity.
The patch carries the displaced functions for signature comparison. If a
runtime signature edit forces a full link, the revision can lend the
exact prior input to the verifier for the full comparison below. A skipped
predecessor or a missing image requires fresh checks. Native plans live
only as long as the returned image and its readers.

When the linker identifies the exact predecessor, check the local indices
and signatures of the relocated functions. If the modes and types of their
actual parameter locals and result types match, check only those bodies.
Otherwise check all initializers and recheck relocated functions plus
any other body that calls or takes the address of a function whose
signature changed. No caller supplies the change list.

A full link, an unrelated predecessor or a plain `publish` request
checks all local indices and initializers. The target and existing type
slots must agree, including struct fields and enum definitions. Appending
unique types preserves every successful lookup. If any callable signature
or static type changed or disappeared, walk references in identical
functions at unchanged slots. Recheck each one that uses a changed slot,
including calls, function addresses and static places. Check all new or
edited bodies. Parallel checks report errors in program order.
The driver reports retained checks as `verified-ir-body`.

### Scoped unsigned comparisons

[Order propagation](src/optimize/orders.rs) uses the structured body during
shared release planning, before packing. It folds unsigned comparisons and
selects a known branch while retaining preceding effects. For example,
`x < y` and `y <= 100` make `x >= 100` false, even through a local copy
of x. A direct branch contributes its true and false inequalities to the
corresponding arms. The analysis keeps at most 24 facts per path, descends
at most 32 blocks and permits one transitive step. It generates no proof
obligations. It kills overwritten locals and drops the environment at
calls, indirect writes, joins and backedges. A loop may supply fresh
checked facts on arrival. Residual annotations travel in packed bodies.
See [the paired measurements](../../../perf/runtime/ORDERS.md).

The [checked Core planner](../erase/README.md#planning-before-erasure)
now decides eligible branches and normalized coordinates upstream.
The runtime order pass remains a fallback for independently supplied IR,
reference erasure and residual annotations. Both consume the same bounded
order rules. Packing, shared fusion and target selection still operate
on the resulting runtime body.

### Checked byte-prefix scans

The [shared scan analysis](src/optimize/scan.rs) summarizes one entire
read-only loop over a fixed byte array. It requires a checked entry order
bounding a u32 length by the storage extent, an index starting at zero,
a strict test on the original length, a proved unit step and an exact
return of the count, hit index or exhausted length. The optional counter
starts at zero and adds at most one per iteration. Thus its value cannot
exceed the prefix length. The summary only applies to the original body.

For a byte comparison against k the answer stays constant up to the next
boundary at k or k+1. Follow that interval through the actual short-circuit
branches and one-shot joins. Start again at the first unclassified byte.
Only index and count are carried into an iteration. Reads from unknown
slots cannot decide branches. A two-array comparison checks both equality
outcomes separately. Both inputs must have enough storage. A projected
write, unsupported call, different return or exhausted analysis budget
leaves the original body. Only a recognized wrapping addition helper is
allowed. The plan cache already tracks direct callees.

This analysis caps the body at 192 statements, the scratch space at 64
locals and the traversal at 2048 statement visits across all intervals.
It emits up to eight inclusive intervals, never a table per input length.
Two intervals that map to the same interval by setting one differing bit
can share a test. The summary describes which bytes match independently
of vector width or machine operations. The consumer must also establish
that reading ahead is legal. Serialized IR by itself supplies no such
permission.
