# Backend preparation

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
call signatures are checked. Lengths are a `usize`, so a target with 32-bit
pointers rejects longer arrays. The verifier checks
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

Executable emission takes an `Entry` token. `CheckedMain::new` selects the
function from `Checked13` before any obligations can disappear, and
`CheckedMain::of` finds it in the verified program that this was erased to. The
token holds that very program, so it is of no use with a clone of the IR. All
backends check this association before generating a launcher.
The original signature must be an ordinary definition returning unit or
u32 without arguments, logical parameters or permission results. The launcher
grants only the requested root permissions, each once and by value, to main or a test entry. Both
use `validate_entry_roots` before erasure. Ordinary calls must still supply
the evidence. Pure postconditions remain checked. Library emission needs no entry.

`native_layout` computes the shared 64-bit layout for Cranelift and LLVM, and
`c_call` how C passes values on Linux (x86-64 and ARM) and macOS (ARM).
It is only used after verification; it does not establish source soundness.
Extern layouts obey C field order/padding. Other layouts remain private.

## Units

A unit is one function in arenas of its own, with the signatures, types and
data that it refers to. Jitter compiles units.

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
before the request has a bound plan. Only compiling the unit requires
binding the recipe to the
current statements. A cold lookup uses ordinary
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

A unit retains integer widths through 128 bits, including types
used only by literals. For example, a comparison of two `i16` constants
can return a Boolean without any `i16` local, argument or result.
Bit counts, character conversion, overflow flags and primitive arithmetic
use the same lowering as AOT, including division and signed shift checks.
A conversion flag also checks and relocates the target type, even when
only the Boolean is live. Assertions, explicit aborts and arithmetic failures
call the isolated image's non-returning `jitter_abort` with an index into
the backend's diagnostic table. The child reports the index before
aborting. The driver reconstructs the same stderr message as AOT.

A selected function that the program has no body of is a unit too, which
holds its binding: it calls the allocator, or the function of the C library
that an import names. The binding is part of its fingerprint, and its callers
do not depend on it. A test image offers only the allocator, so there a
function of the C library selects AOT, as does a function that C can call.

A fixed-size array qualifies when its element qualifies and the shared
native layout can represent its full size. The local type records its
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
loads the image addresses through relocations. Calls within one test see the same allocations,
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

The localized header carries the generated symbols for its own body and
imports. Ordinary declarations use their qualified path. Specializations,
adapters, glue and thunks use a separate digest of their structured key.
Cranelift obtains its symbol map directly from this header. Display labels
remain available for diagnostics.
The fingerprint covers the header and the instructions with their local
indices. It is private to one compiler build. The compiler and target are
part of the surrounding artifact keys. `UnitPlan::unit` copies the
instructions into the unit that Cranelift compiles.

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

## Comparing aggregate layouts

`cargo test -p proverb-codegen --test layout_abi` compares the Rust kernel's
closed layouts and field offsets with the layout used by the backends. A
fixed seed generates 10,000 nested types per target. Each batch starts at
the four unsigned integer widths, a pointer and an empty array. Later types
can refer to earlier declarations. Cases include generic records, logical
fields, raised alignments, enums around spare values with up to four
variants, and sparse three-way tags with signed, unsigned and pointer-sized
types. Equal layouts have the same spare values and the same number for each
variant, and not only the same size.

The rule itself is in `proverb-target` (`layout.rs`). Its test
`tests/rustc.rs` compares 15,000 random enums and structs with `rustc`, also
where each number lies and the bytes of each variant.

The model job in CI also checks the same layouts against Lean and C11
static assertions. To run it locally, use Clang with the x86, Arm and SystemZ targets
enabled. Set `CLANG` to the compiler path if it is not named `clang`.
From the repository root run

```sh
(cd lean && lake build Proverb.CoreSpec.Layout)
export LEAN_PATH="$PWD/lean/.lake/build/lib/lean"
cd compiler
PROVERB_LAYOUT_ORACLES=1 cargo test -p proverb-codegen --test layout_abi
```

No target headers, cross-linker or emulator are needed. The C assertions
check the storage width and position of a tag. The driver tests also run
programs that construct and match values with sparse and signed tags.
