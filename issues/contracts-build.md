# Build RFC 0003: contracts, fungibility and capabilities

- **Kind:** task
- **Status:** open
- **Blocks:** acceptance of RFC 0003, which the owner means to decide once the implementation is trusted
- **Rules:** `perm.fungible`, `perm.fungible.builtin`, `fn.contract.fungible`, `fn.contract.determined`, `fn.contract.determined.gives`, `fn.contract.find`, `fn.contract.find.choice`, `perm.root`, `fn.entry.roots`, `ops.abort.authority`, `ops.no-test`, `ops.as.value`, `ops.assurance`, `mem.alloc.heap`, `static.mut.globals`, `trust.import.roots`

## Goal

The Lean model, the core checker, the type checker, elaboration and the
standard library implement the rules of
[RFC 0003](../design/rfcs/0003-fungible-contracts.md), in slices that each
leave every suite passing.

The RFC is `draft`. The owner asked for the build to start before it is
accepted, in pull requests that are merged after it. Until then every pull
request under this task says that it implements rules that do not yet
bind.

## Baseline

This build depends on the [reconciled design](https://github.com/nikhilgarg28/proverb/pull/46)
and the [primitive token foundation](https://github.com/nikhilgarg28/proverb/pull/106).
Generic Core, the two generic compilation profiles, fixed-width integer
lowering and the `linear` proof procedure are available. Typed primitive
tokens already carry exact resource witnesses, locations and contributions
through ordinary calls, erased resource steps, named and unnamed
contract outputs and control-flow edges. Scope lookup on the foundation
requires one matching primitive permission.

User-written `Fungible` evidence, associated permission entries, sparse
contract arguments and bindings, and precise mutable contract places
remain build work. A concrete law probe currently needs elaboration
support for a `Logical` supertrait, shared logical formals and permission
snapshots. Roots, generic scope dispatch and arithmetic migration depend
on this general contract path.

## Slices

1. Use the approved candidate order for exact primitive token contracts.
   Reserve explicitly used places first. Make omitted choices in
   declaration order and let each choice constrain the following ones.
   Retain source ownership and check the explicit result in Core.
2. Add checked `Fungible` evidence and general permission entries, with
   snapshot equality for concrete and abstract uses. Check associated
   bounds and keep nonfungible values on the ordinary argument and
   result paths. Implement complete positional and sparse named
   contract lists, written-argument type determination, actual unit
   slots and borrowing an actual mutable tuple place.
3. Connect the runtime and erased paths to the lifetime lifecycle and
   coordinate the generic scope build. Scope hooks use the same
   contract rules. Pinned scope tokens remain separate from authority
   borrowed for a hook call.
4. Grant the executable's listed `Abort`, `Heap` and `Globals` roots.
   Check the existing C entry boundary, the authority for abort and
   global acquisition, and allocator needs. Defer `Host` and designated
   foreign entries.
5. Complete F23 and the arithmetic evidence migration. Check an
   assurance call in both generic profiles before moving bare
   arithmetic and casts to the proved path. Record changes to decided
   examples for the owner before changing them.

## Validation

Each slice needs an accepted source client, rejected variants and an
independent Lean check of the relevant behavior. Validate execution in
the affected backends and profiles, mutate a check so its rejection can
fail, and report any omitted cases. Compare affected measured stages
against the preceding implementation on the same machine. The build
branch is checked against the design dependency while the RFC remains
separate.

The December 2 experiment below predates the generic compiler and
`linear` and measures only the earlier checked-arithmetic transition.

| Suite | Before | With the bound needed |
|---|---|---|
| `litmus-core`, accepted fixtures | 81 accepted | 16 rejected |
| `litmus/` through the front end, programs that reach the core | 42 accepted by the core | 8 rejected |

## Log

### 2026-12-02, opened

Opened at the owner's request to start the build in a pull request
separate from the RFC's. The state of the compiler and the measurement
above were taken first, since they decide the order. The Lean toolchain
could not be installed in the session that opened this: the host that
`elan` downloads from was refused by that session's network policy, so no
Lean was run there. Continuous integration runs it.

### 2026-12-07, current compiler baseline

The build now starts from the reconciled RFC and the primitive token
implementation. The old entry-grant prototype and search prerequisite
are superseded. F23 remains open.

### 2026-12-07, ordered primitive contract lookup

Primitive arguments and returns on the RFC build branch now select the
newest eligible unnamed token, or the newest eligible named token if
there is no unnamed match. Written ordinary arguments are reserved
before omitted entries are chosen. The search respects input modes and
previous choices and does not retry. Types are instantiated by the
existing checked primitive signatures before selection.

The source regression consumes the latest named token, prefers an older
unnamed token to a later named one, and preserves a token passed
explicitly by shared borrow. A shared choice may make a later owned
requirement fail. A fully explicit permission list can resolve that
case. The independent Lean reference checks these ordering and
reservation cases. Removing its unnamed preference falsifies a case.

The source checks at both target widths. Lean checks and executes the
actual emitted Core at both widths. C, Cranelift and LLVM dev and release
return 42 on the 64-bit host. The focused Rust contract tests, Clippy,
the Lean reference and repository checks passed. Seven matched
elaboration workloads changed by at most 0.018% in instructions
against `9e188754`. The new passing fixture uses 1.08 billion
instructions. The baseline reports two diagnostics for that source.

### 2026-12-07, sparse named primitive contracts

The parser now accepts both brace forms, and Rust and Lean resolve an
output's local binder independently of its public contract label.
Primitive Token calls reserve all written named arguments before
selecting the omitted entries. An output bound by label retains its
declared slot. Other outputs enter scope unnamed. The compiler rejects
an unknown or duplicate label. A written positional list still uses the
full declaration order.

The source regression passes a later named argument so the earlier
shared slot finds a still-eligible permission. It binds only the second
of two outputs and shows that the first remains available unnamed.
Four RFC package sources lost their pending-parser markers. Their
proposed source and expected verdicts are preserved. General `Alive`,
mutable tuple and proof entries still need the wider contract machinery.

Both widths check from source and independently admit and execute the
emitted Core in Lean. C, Cranelift and LLVM return 42 in both profiles on
the 64-bit host. The focused parser and Rust source suites and Clippy
passed. The independent frontend agrees on 314 resolved names and 34
types per width. It skips two functions' generic call requirements.
The Lean reference detects a mutation that removes duplicate-label
rejection.

Matched instruction counts changed by +0.105% in parsing and -0.019%
in resolution. Eight matched elaboration workloads were within 0.012%
of the base. The new sparse-name fixture uses 1.07 billion elaboration
instructions. The previous compiler reports diagnostics for that source.

### 2026-12-07, unit snapshots of borrowed primitive tokens

An erased resource helper can read the unit snapshot of a shared
primitive token parameter. The logical type and value `()` translate
to the kernel's unit type and inhabitant. A proof of snapshot equality
can return from the helper and satisfy another checked resource call.
The ledger still checks both shared arguments. A moved token cannot
supply a snapshot, and a false disequality fails proof checking.

Lean independently checks the unit proof and rejects the model call
that borrows a consumed token. Removing the model's split consumption
admits that case. The source checks and its emitted Core runs in Lean
at both widths. The six native backend and profile combinations return
42 on the 64-bit host. This covers shared primitive formals of erased
helpers. General record snapshots and the `Fungible` witness remain
open.

Lean passed 1,274 fixed cases and 20,000 generated programs. The Core
comparison found zero disagreements. Four matched elaboration workloads
were within 0.003% in instruction count against `9ffcb27b`. The new
fixture uses 1.30 billion instructions. The base reports two
unsupported-snapshot diagnostics before checking those contracts.

### 2026-12-07, shared borrows of pure logical values

A pure logical helper can take a shared borrow of a logical value whose
type is known Copy. Its snapshot is the logical value. A written
argument must use `&` and name a place. Elaboration checks that mode
before passing the value to the proof kernel. A false equality still
requires evidence. Primitive token borrows continue to use the ledger.

The source regression checks an abstract Copy logical type and a
concrete logical enum. It rejects a missing equality witness, missing
`&`, a mutable borrow, and a borrow of a computed value. The independent
Lean case admits a function which uses the supplied equality witness
and rejects returning one of its inputs as a proof.

Lean checked 1,276 fixed cases and 20,000 generated programs. The Core
comparison found zero disagreements. Both widths check from source and
the emitted Core runs in Lean. C, Cranelift and LLVM return 42 in both
profiles on the 64-bit host. Clippy and the 17 snapshot regressions
passed. Five matched elaboration workloads were within 0.021% in
instruction count against `0fa384e6`. The new source uses 202 million
instructions. The base reports two diagnostics for it. This enables
pure snapshot comparisons and leaves checked `Fungible` evidence and
resource-step dispatch open.

### 2026-12-07, direct indices from written token arguments

Written primitive token arguments now supply missing logical generics
when a declared location or contribution is that argument directly.
This works for ordinary token arguments and for positional or sparse
named contract arguments. When written tokens supply conflicting
indices, the call fails. Omitted contract entries are looked up only
after the logical arguments are fixed. The compiler rejects an
undetermined index even if one matching token is in scope. Composite
patterns and general permission declarations still need their own
type-determination support.

The source regression infers a location for a sparse call, then infers
a location and a contribution for an erased helper. It rejects a
missing argument and two distinct locations passed to one index.
An independent Lean reference checks the inference inputs and rejects a
mutation that accepts conflicting evidence. Lean independently checks
the actual emitted Core and evaluates it to 42 at both widths. All six
native backend and profile configurations return 42 on the 64-bit host.

The Core comparison found zero disagreements on 1,276 fixed programs
and all generated families. The focused Rust tests and Clippy passed.
Six matched elaboration workloads were within 0.016% in instruction
count against `586a440f`. The new source uses 1.07 billion instructions.
The base reports a missing logical argument diagnostic.

### 2026-12-07, explicit primitive token snapshot types

`Snap<Token<R>(loc, value)>` is a logical unit value. Elaboration first
checks the selected Resource witness and the location and contribution
types. The helper can return a snapshot alongside a proof about it,
then pass both to another erased helper while the caller keeps the
token. The source rejects a natural-number location and an invalid
snapshot result. The independent Lean Core model checks the typed
unit result and rejects a natural number in that result slot.

Both widths check from source and execute from the emitted Core in
Lean. The six native configurations return 42 on the 64-bit host.
Clif and LLVM IR match the empty client in both profiles. C emits an
unused type declaration for the source's resource carrier and the
same executable function bodies. Lean passed 1,278 fixed cases and
20,000 generated programs, and the Core comparison found no
disagreements. Seven matched elaboration workloads were within
0.001% in instruction count against `7a6168cc`. The new fixture uses
1.20 billion instructions. The base rejects both snapshot annotations.

### 2026-12-07, shared permission-record arguments to erased helpers

A logic helper which borrows a logical record containing a primitive token
is checked as a resource step. An erased helper can reborrow the record
for another checked step. The checker uses the existing record ports,
ledger loans and logical index evidence. The caller retains its record.
The source test rejects an incorrect borrowed location, a by-value call
to a shared formal and using the step as a pure term. The independent
Lean model rejects trying to transfer the shared field as owned.

The source checks and the emitted Core runs in Lean at 32 and 64 bits.
C, Cranelift and LLVM dev and release return 42 on the 64-bit host.
Lean passed 1,280 fixed cases and 20,000 generated programs. Core
differential checks found zero disagreements. Clippy, the focused Rust
tests and the seven existing token-record regressions passed.

Against `c308e0ec`, matched type checking instruction counts rose by
0.019% to 0.342%. Eight matched elaboration workloads were within 0.006%.
The new passing source uses 1.52 billion elaboration instructions. The
base leaves the resource function unelaborated. Owned transfers,
structural snapshots and arbitrary nested record fields remain open.

### 2026-12-07, owned permission records across erased calls

Erased resource helpers can consume, unpack and return a logical
permission record. A tail call can forward an owned record together
with a proof. The caller receives the exact declared indices and cannot
reuse the transferred input. A returned record with a different abstract
location still fails when the particular caller passes equal locations.

The independent Lean model checks both the returned logical telescope
and the token ledger, including rejection of reusing the moved token.
The source checks at 32 and 64 bits and the emitted Core runs in Lean
at both widths. C, Cranelift and LLVM return 42 in dev and release on
the 64-bit host. The 1,282 fixed cases, 20,000 generated programs, Core
comparison, Clippy and existing token-record tests passed.

Type checking instruction counts were within 0.005% and nine matched
elaboration workloads were within 0.018% of `997ef791`. The new passing
source uses 1.99 billion elaboration instructions. The base rejects it
with four diagnostics. This covers whole records in ordinary erased
arguments and results.

### 2026-12-07, construction inside an erased resource helper

An erased generic helper can create a token, construct an indexed
logical record and return the record together with its new location.
Construction uses the checked record schema and the selected Resource
witness. Both source and the independent Lean model reject packing a
token from another location. The caller can consume the record through
an ordinary erased argument.

Source and emitted Core check at both widths. Lean executes both
versions and passes 1,284 fixed cases and 20,000 generated programs.
The Core comparison found zero disagreements. C, Cranelift and LLVM
return 42 in both profiles on the 64-bit host. Clippy and the three
focused erased-record tests passed.

Three matched elaboration workloads were within 0.023% in instructions
of `997a6db4`. The new factory program uses 1.44 billion instructions.
The base rejects its construction statement.

### 2026-12-07, proof requirements alongside erased token contracts

Erased resource helpers accept typed proof entries in `needs` beside
primitive tokens. A written proof can occupy its positional slot or
named slot. An omitted proof must follow from the caller's visible
logical facts. In the body a named proof requirement is a checked
hypothesis. Token lookup and permission accounting still use the
exact instantiated types. The source rejects both a wrong written
proof and an unprovable omitted entry.

Lean independently checks the proof's instantiated proposition in
the same call that checks the borrowed token. Both target widths check
from source and run in Lean from the emitted Core. C, Cranelift and
LLVM return 42 in both profiles on the 64-bit host. Lean passed
1,286 fixed cases and 20,000 generated programs. Core comparison,
Clippy and Rust regressions passed.

Four matched elaboration workloads stayed within 0.023% in
instructions against `0cdb8c1e`. The new passing source uses 1.03
billion instructions. The base rejects its proof requirement.

### 2026-12-07, proved outputs from erased resource contracts

Erased resource helpers can discharge proof entries in `gives` beside
primitive token outputs. A caller can bind those proofs by name or
position, use them through `prove ... by`, or let them become facts in
the current block. The facts end with that block. The returned proof
entries stay in the checked logical result telescope when a call also
returns a record. Tests reject a false output contract and using a
proof after its lexical scope ends.

The independent Lean model checks replay of the typed proof result and
rejects using an ordinary value as the proof. Source and emitted Core
check at 32 and 64 bits and Lean executes both. C, Cranelift and LLVM
return 42 in both profiles on the 64-bit host. Lean passed 1,288 fixed
cases and 20,000 generated programs. Core comparison, Clippy and the
focused Rust regressions passed.

Five matched elaboration workloads were within 0.320% in instructions
against `4216669b`. The new passing fixture uses 1.18 billion
instructions. The base rejects its proof result contract.

### 2026-12-07, logical state in borrowed permission records

An erased helper can borrow an indexed permission record with logical
state and proof fields. It can read visible fields in its body and in
proof contracts. The call checks those proofs against the state
actually supplied with the borrowed token. Source tests reject a
different returned state and a caller requirement for the wrong
state. The independent Lean model checks the dependent proof input
and result while retaining the original ledger loan.

Source and emitted Core check at both widths and run in Lean. C,
Cranelift and LLVM return 42 in both profiles on the 64-bit host.
Lean passed 1,290 fixed cases and 20,000 generated programs. Core
comparison, Clippy and the six erased-resource Rust regressions
passed. Matched elaboration instruction counts changed by -0.242%
to +0.003% across six controls against `a6304e3f`. The passing
stateful fixture uses 1.47 billion instructions. The base reports four
diagnostics for that fixture.

### 2026-12-07, checked Fungible evidence for pure logical data

The library declares `Fungible::same` with two shared inputs and a
proof of equality of their snapshots. For Copy logical data the usual
checked logical witness handles both concrete calls and explicitly
pure generic calls. The source rejects the wrong borrow mode and
rejects an implementation that claims distinct enum values equal.
An abstract bound without purity evidence cannot supply a pure proof.
Stateful permission implementations and general contract admission
still need the erased resource witness path.

Lean checks independently written unit and distinct-Boolean witnesses.
Source and exact emitted Core check at both widths and run in Lean.
C, Cranelift and LLVM return 42 in both profiles on the 64-bit host.
Lean passed 1,292 fixed cases and 20,000 generated programs. Core
comparison, Clippy and targeted Rust regressions passed.

Eight matched resolution, typing and elaboration workloads changed
by -0.296% to +0.262% in instructions against `f4e3185f`.
The new fixture elaborates in 226.7 million instructions. The base
reports an unresolved `Fungible` import.

### 2026-12-07, snapshots of borrowed permission records

An erased helper can compare whole `snap!` values of shared logical
token-record formals. The snapshot keeps logical fields, including
proofs that depend on earlier fields, and describes primitive tokens
with unit. Its type retains the declaration, carrier models and
logical indices. Source tests reject equality of unchecked record
states and comparisons across two different abstract location
indices. Taking a snapshot leaves the original token in the ledger.

Lean checks an independently constructed dependent snapshot and
rejects a proof that replaces its logical state. Source and emitted
Core check at both target widths and run in Lean. Native runs return
42 on C, Cranelift and LLVM in both profiles on the 64-bit host.
Lean passed 1,294 fixed cases and 20,000 generated programs. Core
comparison, Clippy and the targeted Rust checks passed.

Six matched elaboration workloads changed by -0.262% to +0.004%
in instructions against `e9b492fd`. The new source uses 1.387 billion
instructions, 3.0% more than checking only the scalar state in the
same function on the new compiler. The base rejects the snapshot.

### 2026-12-07, logical bindings inside erased resource bodies

An erased resource helper can bind snapshots, models, proofs and the
results of pure logical calls. It can check explicit proof statements
and rewrites in the same body as resource actions. Core checks the
type of each expression even when its value is unused, without adding
a premise to the ledger. The source regression captures a record
snapshot, validates the borrowed token and proves the capture is
unchanged. It also rejects an unused false proof.

Lean independently rejects a forged type for an unused logical
binding. Source and emitted Core check at both widths and run in
Lean. The 64-bit native fixture returns 42 with C, Cranelift and LLVM
in both profiles. The C text, Cranelift IR and LLVM IR of the same
fixture without the new erased statements are byte-identical in
both profiles.

Lean passed 1,296 fixed cases and 20,000 generated programs. Core
comparison, Clippy and the focused Rust checks passed. Six matched
elaboration controls were within 0.021% in instructions against
`87e5e772`. The new fixture uses 1.425 billion instructions. The
base rejects the named snapshot in the erased resource body.

### 2026-12-07, checked standard unit evidence

The standard library supplies a checked `Fungible` implementation for
`()`. A qualified call and a pure generic instantiation both select
this implementation. The proof kernel checks equality of two borrowed
unit snapshots. Source rejects an argument in the wrong borrow mode.
Unit contract slots and synthesis of omitted unit places remain open.

The independent unit witness and invalid Boolean witness in the Lean
suite still agree with Rust. Source and emitted Core pass at both
widths and run in Lean. C, Cranelift and LLVM return 42 in dev and
release on the 64-bit host. Core comparison, Clippy and the focused
Rust checks passed.

Seven matched resolution, type and elaboration controls changed by
-0.011% to +0.874% in instructions against `11290b55`. The positive
pure-witness Core control costs +1.055% to check with the additional
standard witness. The new unit fixture elaborates in 11.15 million
instructions. The base rejects its unit-qualified call.

### 2026-12-07, checked inherent resource functions

An associated erased resource function with ordinary owner type
parameters can check and return a typed token proof. The source
checker keeps the written owner type when selecting the function and
fixing its arguments. The Core body uses the selected declaration's
identity. The tests cover an inferred location and an explicit
logical expression in the generic arguments, and reject a different
owner type, a different location, and an unproved requirement on a
same-named declaration. The step does not take an implicit receiver.
Erased trait member dispatch still needs its own checked path.

Lean independently rejects calling a different declaration with an
incompatible proof requirement. It passes 1,298 fixed cases and
20,000 generated programs. The source and exact emitted Core check
at both target widths and run in Lean. C, Cranelift and LLVM return
42 in both profiles on the 64-bit host. Core comparison, Clippy,
the focused Rust regression and 23 Rust type tests passed.

Six matched type checking and elaboration controls changed by
-0.010% to +0.077% in instructions against `b0af1f37`.
The new proof-heavy fixture takes 24.19 billion elaboration
instructions. Three paired single-threaded wall samples gave medians
of 7.85 s for the associated form and 7.80 s for the equivalent
checked free function on the base. The profile shows repeated
proof-term normalization, interning and cloning in this workload.

### 2026-12-07, proof normalization in the checked local context

Source proof comparison now normalizes the open term directly after
checking its binder telescope. It avoids normalizing and exporting the
same local declarations as part of every comparison candidate.
The kernel still checks each candidate used in a proof. Rust tests
reject an invalid unused binder and reuse under the wrong binder type.

The resource-function fixture falls from 24.19 to 16.98 billion
elaboration instructions (-29.8%). Its three interleaved wall samples
give medians of 8.38 and 6.81 s. The pure Fungible and erased logical
statement fixtures decrease by 8.60% and 1.34% in instructions.
The ordinary 800-helper control changes by -0.0001%.

Emitted Core is byte-identical at 32 and 64 bits for the resource
fixture and passes the independent Lean checker and interpreter.
C, Cranelift and LLVM return 42 in dev and release. The proof-kernel
comparison covers 1,354 terms with zero disagreements. Core litmus and
generated comparisons, focused Rust checks, and Clippy pass.

### 2026-12-07, Boolean branches in erased resource functions

An erased resource function can end in a Boolean conditional with
token actions in either arm. Each arm checks with its own equality
to the selected Boolean constructor and returns through the original
typed signature. An arm's logical bindings and borrow state stay
within that arm. The passing source validates a borrowed token on both
paths and supplies each returned proof to a subsequent resource call.
General continuation joins for erased branches remain open.

The Lean model separately rejects a wrong branch proof, a non-Boolean
condition, a fallthrough arm and a runtime operation hidden in an
arm. The source checker rejects a non-Boolean condition. Source and
exact emitted Core check at both widths and run in Lean. C,
Cranelift and LLVM return 42 in both profiles on the 64-bit host.
Their output is byte-identical to the equivalent helper that returns
the input directly with no branch.

Lean passed 1,303 fixed cases and 20,000 generated programs. Workspace
checking, Clippy, the focused Rust test and Core comparisons passed.
Four matched elaboration controls were within 0.018% in instructions
against `7f1a311d`. The new conditional fixture uses 2.764 billion
instructions. The preceding compiler rejects the resource action
inside the conditional.

### 2026-12-07, checked unit inputs at direct runtime calls

Unconditional written unit entries in `needs` become ordinary unit
parameters in Core, in their declared modes. A named entry introduces a
unit local in the body. A positional `#` list keeps the original
contract positions. The caller passes an actual value or borrow for a
written unit entry. Omitted shared and exclusive entries each use their
own initialized unit temporary, ended immediately after the call.
By-value omission supplies the unit value directly.

The four existing unit RFC fixtures check at both pointer widths. They
accept omission and full positional supply, and reject overlapping
explicit borrows and a missing positional slot. The Lean corpus checks
distinct unit places, overlap, initialization and arity independently.
Changing elaboration to share the synthetic places made the Rust
regression test fail with a Core overlap error. Lean also accepts and
returns 42 on the exact emitted positive program at both target widths.

C, Cranelift and LLVM return 42 in development and release. The object
disassemblies are identical to the equivalent contract-free example in
all six configurations. The existing zero-sized argument handling is
sufficient once checking has retained the places and argument modes.
The current slice covers ordinary direct runtime calls. Sparse unit
arguments, associated and aliased unit types, unit entries in the typed
proof or resource path, and syntax-generated calls remain separate work.
The independent Lean source frontend does not compare the new unit
argument type check.

Workspace checking, both focused elaboration regressions, Clippy for
type checking and elaboration, and 43 type-checking tests passed. The
Core comparison agreed on 1,307 fixed programs and on all generated
cases sampled with `--fuzz 32`. The Lean suite passed its 20,000-program
check. On the same host, the unchanged 800-function control took 0.101%
more type-checking instructions and 0.071% more elaboration instructions.
On the unit fixture, elaboration rose from 800,001 to 904,907
instructions and median stage time from 0.097 ms to 0.115 ms compared
with the equivalent runtime program without unit contract entries.

### 2026-12-07, sparse named unit inputs

An ordinary call whose `needs` entries are all written unit types can
supply any subset by label, in any order. Omitted entries still use the
value or fresh temporary required by their modes. The label matcher is
shared with existing primitive token calls. The type checker checks each
explicit unit against its selected entry, and Core checks the complete
argument list, including borrowed places supplied by the caller.

The independent Lean contract-lookup model covers sparse unit slots,
duplicate and unknown names, and distinct omitted borrow positions.
Rust's two sparse contract tests passed. Suppressing the duplicate-name
check made the unit test fail. Exact Core was accepted and returned 42
in Lean at both widths. Both widths reject duplicate and unknown names
and overlapping explicit mutable unit borrows. The native program
returned 42 with all six backend and profile combinations. Its object
instructions matched an equivalent program without unit contracts.

In the unchanged 800-function control, type checking changed by
+0.012% and elaboration by −0.163% in instructions. The sparse unit
fixture took 829,077 elaboration instructions versus 838,606 with the
equivalent full positional call on the preceding compiler. Median
elaboration times were 0.102 ms and 0.099 ms, respectively. Mixed
sparse lists, typed proof and resource signatures, and generated
calls still need their unit paths connected.

### 2026-12-07, typed proof requirements with unit inputs

A direct runtime callee can combine omitted unit inputs with a typed
requirement. The certificate telescope includes the actual unit entry
models and the final model of a mutable unit argument. A named unit
input can occur in the body and in a `final!` guarantee. Unit entries
take their ordinary argument positions and the proof remains an
independent call obligation.

Both pointer widths check the positive source, including a caller
using its numeric guarantee, and reject the call with the wrong
Boolean input. Lean independently checks a typed function with shared
and exclusive unit inputs, rejects a missing proof and rejects
overlapping unit borrows even with a correct proof. The full Lean
suite passed all 1,310 fixed cases and found no stuck accepted programs
in its 20,000-program run. The Core differential run agreed on the
1,310 cases and the generated samples. Removing the typed requirement
from the emitted certificate made the Rust regression fail.

C, Cranelift and LLVM returned 42 in development and release.
Disassembly matched the equivalent program with the same numeric
contract and no units in all six configurations. The unchanged
800-function control changed by +0.016% in type-checking instructions
and −0.177% in elaboration instructions. The typed unit fixture took
5.034 million elaboration instructions and a median 0.793 ms, versus
2.530 million and 0.367 ms for the numeric-only comparison. The
fixture checks two extra borrows and a final-value equality. Explicit
lists mixing unit and proofs, normalized associated unit inputs, and
unit inputs to erased resource calls remain open.

### 2026-12-07, dependent proof fields in snapshot equality

An erased resource helper can prove equality of two borrowed record
snapshots after rewriting their state fields with checked evidence. A
proof field indexed by a changed state is generalized in the rewritten
goal. The elaborator checks the reflexive certificate there, then
transports it back with the original field witnesses and the explicit
equations. Nominal record identity and location indices remain in the
snapshot type.

The independent Lean reference checks the transport and rejects an
attempt to omit a needed equation. The Rust case compares two formal
record borrows carrying dependent evidence and rejects a rewrite
whose proof establishes a different value. Disabling the new proof
path made that case fail. Lean accepts the exact emitted Core and
returns 42 at both pointer widths. All six native backend and
profile combinations return 42 with the same object instructions as
the reflexive version. Workspace checking, Clippy, the rewrite tests
and all 1,310 fixed and sampled generated Core comparisons passed.

This provides checked proof transport for resource-backed laws;
dispatch and validation of resource-backed trait witnesses remain
separate work.

The unchanged 800-function control used 0.176% fewer elaboration
instructions and the unchanged reflexive resource fixture used 0.023%
more. The fixture with two dependent rewrites used 1.411 billion
instructions and a median 253.695 ms, compared with 1.368 billion and
246.294 ms for the reflexive version on the preceding compiler.

### 2026-12-07, exact execution modes of trait members

Exact member-signature comparison checks the resource-step flag as
well as types and argument modes. Both directions of an execution-mode
change reject in the comparator. The Rust admission pass already
required these resource bindings to be free declarations. Lean now
enforces the same admission restriction, including the matching-mode
case. Resource-backed trait members still need a checked declaration
and dispatch representation.

Independent Lean and Rust tests exercise the signature comparator
directly, where the admission restriction cannot mask a missing
comparison. Removing the new Rust comparison made that test accept
the altered signature. The ordinary member dispatch example and all
1,314 model fixtures pass with the expected outcomes.

The generic dispatch fixture returned 42 through C, Cranelift and LLVM
in development and release, and the emitted Core passed Lean at both
pointer widths. All 1,314 fixed differential cases and the sampled
generated cases agreed. A matched Core workload of 5,000 member calls
used 100.919 million instructions, compared with 100.934 million before
this change (−0.015%). Median checking time was 15.017 ms versus
14.332 ms across three interleaved runs.

### 2026-12-07, exclusive loans through typed erased token helpers

An erased helper can take an ordinary `&mut Token<R>(location, value)`
argument, reborrow it exclusively or share it, and return a checked
logical result. The caller retains the exact contribution and location.
The checker rejects a shared-to-exclusive reborrow, concurrent
arguments that overlap an exclusive loan, and consuming a borrowed
token. A live exclusive loan is still a borrow of a fixed token
contribution. Mutable contract entries, ordinary runtime helper ports,
and mutable permission record fields remain separate work.

The independent Lean ledger checks exclusive loans, reborrowing,
overlap and consumption. Removing its overlap guard made the expected
rejection accept. The full Lean model passes 1,319 fixed programs and
its generated suites. Rust workspace checking and Clippy pass.

The positive source and exact emitted Core pass at both target widths.
Immutable and shared places reject exclusive borrowing, and repeated
overlapping arguments reject. All 36 focused Rust source tests and 54
Core tests passed. Rust and Lean agreed on all 1,319 fixed differential
cases and the sampled generated cases. The exclusive and shared
versions both returned 42 and produced identical object instructions
for C, Cranelift and LLVM in both profiles on the 64-bit host.

Against `13274f90`, unchanged ordinary typing, ordinary elaboration
and shared-token elaboration used +0.008%, -0.160%
and -0.000% instructions, respectively. Changing two
successive shared borrows to exclusive used
1,331.413M to 1,331.462M instructions (+0.004%) and 241.831 to 253.880 ms median
in elaboration and 1,955.633M to 1,955.773M instructions (+0.007%) and 320.558 to 341.660 ms median
in the Core checker, with three interleaved timings per case.

### 2026-12-07, exclusive primitive token requirements

A typed primitive token can be borrowed exclusively in `needs`,
including by ordinary runtime functions. An omitted request can use a
mutable local or reborrow a live exclusive input. The source checker
rejects an explicit `&mut` argument that names an immutable place.
Explicit arguments reserve their places before the omitted entries are
selected in declaration order. A shared choice that occupies the only
mutable candidate makes a later exclusive choice fail without retrying.

The same record-call path now handles a tail call that passes a
primitive token and returns one ordinary data value. The resource
arguments stay on the checked ledger, so a runtime call can forward
the result while the caller retains its original token contribution.

The focused source test checks an omitted reborrow through an unnamed
requirement, a sparse explicit reservation, and an ordinary runtime
tail call. Immutable arguments and greedy overlap reject. The Lean
lookup model checks the candidate modes, reservation and no-retry
behavior. Its immutable-place rejection fails when mutability is
ignored. Three independent Core programs cover a retained exclusive
runtime loan, overlapping borrows and a wrong location. All 1,322
fixed Lean programs, its generated tests, 36 Rust token tests, the
workspace check and Clippy pass.

All three source fixtures pass and Lean independently checks their
emitted Core at 32 and 64 bits. Two erased-call clients returned 42
with Cranelift dev. The runtime tail-call client returned 42 with C,
Cranelift and LLVM dev and release. The equivalent let-bound runtime
fixtures emit the same object instructions with shared or exclusive
ports in all six configurations. Rust and Lean agreed on 1,322 fixed
Core programs and the sampled generated cases.

Compared with `5fdb58dc`, unchanged ordinary typing, ordinary
elaboration and shared-token elaboration used +0.017%,
-0.196% and -0.012% instructions. The let-bound
runtime contract changing shared to exclusive used
1,016.690M to 1,016.438M instructions (-0.025%) and 203.122 to 214.740 ms median in elaboration and
1,345.817M to 1,345.794M instructions (-0.002%) and 255.786 to 238.476 ms median in Core, with three
interleaved timings per case.

### 2026-12-07, exclusive loans of permission record fields

A wholly logical permission record can be passed by `&mut`, and its
callee can immediately pass a token field by `&mut` to another checked
resource helper. The source fixture has an indexed record and returns
a Resource validity proof through two helper calls. Destructuring the
original record afterwards recovers its unchanged token.

Core tracks a field's active shared or exclusive loans and rejects
overlap in either order. Different fields can be borrowed together.
Taking the record apart requires every loan to have ended. An
exclusive loan cannot leave its region or change the borrowed token's
identity, location or contribution. Lean implements these rules
independently. Removing its field overlap guard made all three
overlap fixtures incorrectly accept.

The source rejects overlapping calls and immutable record places.
All 37 focused Rust token tests and 1,328 fixed Lean programs pass,
along with the full generated Lean suite, workspace checking and
Clippy. Named subloans of exclusive record formals, changing dependent
record state through a borrow, and permission record contract entries
remain build work.

The source fixture supplies the carrier and stable location explicitly.
Inference from an omitted carrier on a borrowed field remains open.
Both target widths check from source through emitted Core in Lean.
Rust and Lean agree on all 1,328 fixed Core programs and sampled
generated cases. The shared and exclusive source fixtures below
return 42 and have identical object instructions in C, Cranelift
and LLVM through both profiles.

Against `73142802`, unchanged ordinary typing, ordinary elaboration
and shared-record elaboration used +0.008%, -0.171%
and +0.013% instructions, respectively. With exclusive
record borrows, elaboration used 1,539.959M to 1,540.044M instructions (+0.005%) and 260.232 to 263.330 ms median.
Core used 2,262.261M to 2,262.313M instructions (+0.002%) and 463.251 to 371.108 ms median. Both
comparisons use the equivalent shared fixture and three interleaved
timings per case.

### 2026-12-07, logical arguments on qualified members

Qualified associated types and methods now take their explicit
argument namespaces from the trait member declaration, including its
enclosing generic parameters. An imported alias retains the trait's
identity. Both uses of a local `key` in the regression resolve to its
value binding. The member name itself remains for type checking to
resolve. This is needed for an erased call such as
`<bool as CertifyToken>::observe<Piece, key>(&token)`.

All eight resolver integration tests and Clippy passed. The independent
Lean frontend agrees on the new fixture and all 647 comparison
programs. The preceding compiler reported P0100 for the new fixture
and disagreed with Lean on both uses of `key`. The explicit resource
trait call passes type checking. Its typed member body and dispatch
still need Core admission and lowering.

Caching the namespaces by trait declaration and member per file
avoids reopening an identical signature at each use. On 2,000
qualified uses it reduced instructions from 50.826M to 24.864M for
type arguments and 86.733M to 58.823M for logical arguments.
Against the preceding compiler the final change used +0.081%
instructions on ordinary source, +2.177% on the qualified type
control and +0.039% on the qualified logical workload. The latter
uses same-spelled value and type bindings, so the preceding resolver
accepted the source but picked the wrong binding.

### 2026-12-07, typed erased resource members

A runtime function can call a static resource member by its qualified
trait name. The selected implementation or default must preserve the
declared dependent token signature after substituting the receiver, type
arguments and checked Resource evidence. Method-owned logical values are
arguments in the token telescope. A returned validity proof can be used
in a later token creation. The same source path works through an abstract
trait bound.

Lean and Rust check the declaration's telescope and the selected body's
ownership and proof results independently. A malformed unused member
declaration, a different location or borrow mode, a changed proof
result, missing trait evidence and an invalid body each reject. Removing
Lean's signature comparison made the mode, location and result checks
fail their expected verdicts. All 1,340 fixed Core programs pass the
Lean model and agree with Rust. The generated model and differential
suites also pass. The selected source implementation and three Core
cases return 42 in C, Cranelift and LLVM in both profiles. The erased
program has no runtime entry for the logical member.

Source currently admits explicit static qualification and members whose
parent trait or implementation has only ordinary type parameters.
Calls between erased members, runtime members with typed token
contracts, indexed parents and permission-backed `Fungible::same`
remain build work. The differential tests check Core acceptance.
Source-to-Core preservation is a separate proof obligation.

The three source variants check as part of all 416 elaboration tests.
The source using an unrelated key rejects at the typed Core call.
Independently checking the emitted Core at 32 and 64 bits returns 42.
The free-helper and qualified-member source examples emit identical
object instructions on each of the six backend/profile combinations.
Clippy and the repository checks pass. A workspace-wide debug test
build hit a linker bus error as the workspace ran out of disk space.

On the same host against `3d25f1ed`, the 5,000-call Core control
used 100.925M to 100.943M instructions (+0.018%), and the matched
free resource Core control used 48.003M to 48.060M (+0.119%).
Ordinary elaboration used 518.930M to 518.005M instructions (-0.178%).
The equivalent free-to-qualified source pair used 1,308.026M to
1,340.649M elaboration instructions (+2.494%) and 245.070 to 266.421 ms
median across three interleaved readings.

### 2026-12-07, composed erased resource calls

An erased helper can invoke a checked resource member and return the
resulting proof. The source test uses a generic helper whose trait bound
selects the operation and then uses its proof to create a token. Turning
the selected implementation into a call back to the helper is rejected.

The two Core checkers include selected implementations and defaults in
the erased call graph. A call with abstract evidence includes the
declared default and all overrides of that member. This conservative
check also rejects an unused recursive default. Recursion whose
termination requires tracking concrete instantiations through abstract
calls remains outside the implemented fragment.

The independent model admits a concrete override and a default, and
rejects cycles through each and through an unused default. Removing
the member edge made the override cycle pass the full Lean checker.
All 1,345 fixed Core cases and generated model suites pass. The
differential Core suite agrees on the fixed and sampled generated
cases. Rust's 54 Core unit tests, eight fixture tests, focused source
test and Clippy passed. Lean checks and runs the emitted Core at 32
and 64 bits. The direct and relayed source examples return 42 on
C, Cranelift and LLVM in both profiles and emit identical object
instructions in every combination.

On the same host against `21adff26`, the unchanged 5,000-call Core
control used +0.024% instructions (100.917M to 100.942M) and
13.624 to 15.012 ms median. The direct resource call used -0.042%
Core and +0.004% elaboration instructions on identical inputs.
Adding the checked generic relay used 72.616M to 81.633M Core
instructions (+12.417%) and 1,340.493M to 1,379.731M elaboration
instructions (+2.927%) against the direct call. Three wall-time samples
per case and instruction counts are in the performance log.

### 2026-12-07, typed runtime resource members

An explicitly qualified static runtime member can take a typed token
borrow and return an ordinary value alongside a checked logical
result. The source checks an override, an inherited default and
dispatch through a generic bound. The caller uses the returned proof
to create another token. A differently indexed argument and a failed
typed data precondition each reject.

Rust and Lean check both the ordinary call and the token contract.
An override must carry the declared token contract as well as its
ordinary signature. Removing that check in Lean made a body that
omitted the contract pass, even though its caller used the declared
proof. The checks also reject a mismatched result proof, a different
token location, a wrong runtime argument type and an erased call to
the runtime member.

All 1,351 fixed Lean Core cases, its generated checks, 54 Rust Core
unit tests, eight fixture tests and Clippy pass. The source and raw
Core cases return 42 on C, Cranelift and LLVM in both profiles. Lean
independently checks the source's emitted Core at 32 and 64 bits.
The source path currently uses explicit static qualification. Method
receivers, indexed trait and implementation parents and general
permission-backed Fungible evidence remain build work.

Against `e78a0398` on the same host, the 5,000-call Core control
used 100.916M to 100.943M instructions (+0.026%) and 15.849 to
14.445 ms median. The typed erased Core and free runtime resource
controls used -0.043% and -0.006% instructions. The equivalent
free-to-member source pair used 1,313.929M to 1,347.543M elaboration
instructions (+2.558%) and 226.281 to 258.228 ms median across three
interleaved timing samples.

### 2026-12-07, receiver modes and inferred token carriers

A typed runtime resource member can borrow an ordinary receiver in
a qualified call or a dot call. The call uses the selected trait
declaration for its token contract. Tests cover shared access, an
exclusive receiver update visible after the call, dispatch through a
generic bound, and rejection of borrowing an immutable receiver
exclusively. A typed data requirement still checks the actual argument.

Named token results retain their resource carrier in the Rust signature
table. The ordinary receiver example can infer that carrier and recover
the exact location from its written token argument. The Lean types
reference also retains the carrier. The new comparison agrees on seven
types at each width. The previous compiler erased the named token
result to an unknown type and disagreed on both widths. One generic
caller in the comparison is skipped by the reference because it uses
unrepresented requirement metadata. Explicitly written logical
method arguments currently need qualified syntax.

All 43 Rust type tests and 39 focused elaboration tests pass.
Lean independently checks the emitted shared and exclusive receiver
examples at 32 and 64 bits. The source cases return 42 in C, Cranelift
and LLVM dev and release, including the caller observing the
exclusive receiver's update.

Against `37db664b` on the same host, ordinary type checking used
+0.026% instructions. The matched typed runtime source used +0.580%
typing and +0.015% elaboration instructions. Median elapsed times
were 17.575 to 18.073 ms, 2.886 to 2.955 ms, and 234.424 to
236.215 ms, respectively, across three interleaved samples per case.

### 2026-12-08, logical indices on inherent resource implementations

An inherent erased helper can use a logical parameter from its
implementation in a record input, a token type or a snapshot proof.
The caller determines it from its written record arguments. A key
represented directly by a token field is inferred from that port.
A separate stable index is inferred from the record's existing
equality port. Two borrowed arguments that give different values
for one parameter reject. The same record may be borrowed twice.

The source checks a read of a token field, a snapshot equality proof
and a wrapper whose extra index is absent from its token field.
Rust and Lean check the emitted programs at both target widths.
Changing an emitted call's key to a different live location makes
both Core checkers reject. The direct example returns 42 in C,
Cranelift and LLVM dev and release. Its object instructions match
a constant 42 program in all six configurations.

The implemented path binds an inherent implementation's key through
its written arguments. Indexed trait evidence and abstract
permission-backed fungibility remain open.

Against `52d85970` on the same host, the matched ordinary
elaboration and typed resource receiver controls used -0.171% and
+0.019% instructions. Median times were 50.303 to 51.757 ms and
234.017 to 229.367 ms across three interleaved samples. The indexed
source uses 1,045.233M elaboration instructions and a median of
195.357 ms. The base reports two diagnostics on that source.

### 2026-12-08, checked indices on erased trait calls

An erased resource member can use its trait's logical indices in the
typed contract. A qualified call names the checked logical values in
the trait application. Core derives the typed argument prefix from
those live binders and checks the carrier, location and contribution
of each token against the selected signature. The override may rename
the binders. This slice represents an implementation that forwards
its index binders in declaration order.

The source client uses an override that renames its key and a default
that calls the override through its abstract `Self` evidence. Both
return proofs used by later token operations. Selecting another
live key while passing the original token fails with P0224. Both
Core checkers also reject that change in the emitted program. The
Lean suite passed 1,355 fixed cases and 64 generated indexed calls
with varying numbers of intervening locations. Removing Lean's
declaration check admitted the fixture with forged index port names.
The fixed Core corpus and the generated comparisons selected by
`xtask diff-core --fuzz 32` agreed.

The exact emitted program checks in Lean at both pointer widths.
The source returns 42 on C, Cranelift and LLVM in both profiles and
matches the corresponding constant program's object instructions.
The existing wrong-carrier source test now checks the earlier type
diagnostic. Both the base and this build reject those two calls
during typing.
This comparison checks the emitted Core and its execution. Frontend
comparison for the index contract and a preservation proof remain
outside that validation.

Against `bd0bdf4d`, the matched 5,000-call Core check used +0.090%
instructions. Matched ordinary and typed resource receiver
elaboration used -0.227% and +0.020%. The new source used 1,030.291M
elaboration instructions and a 243.852 ms median. The base reports
five diagnostics on that source. The remaining indexed cases include
keys derived from an implementation's receiver type, indexed runtime
members and abstract permission-backed `Fungible` evidence.

### 2026-12-08, indexed permission record ports written as Self

An erased helper in an implementation can use `&Self` for a logical
record parameter. Elaboration resolves the implementing record and
feeds its written index arguments through the same schema and
equality ports as an explicit record annotation. The source case
uses a location taken from the token and a separate location absent
from the token field. Borrowing the record twice checks. Supplying a
record at another token location fails even when the separate index
agrees. Alias targets that need index substitution remain open.

The source regression passes. Lean checks the exact emitted Core
for 32 and 64 bits. Rust and Lean reject the emitted call after
substituting its unrelated index for the token location. C,
Cranelift and LLVM return 42 in both profiles with the same object
instructions as a constant-return program. This slice changes
elaboration and uses the existing checked Core resource ports.

Against `0789243c`, the ordinary and explicitly indexed elaboration
controls use -0.162% and -0.030% instructions. The new source uses
1,082.299M elaboration instructions and a 361.057 ms median. The
base reports two diagnostics on that source.

### 2026-12-08, ordinary heads of qualified indexed trait calls

Qualified calls select a structural candidate using the receiver
and ordinary type arguments. Written logical arguments retain
their binder identity when the checker compares a declared
bound. The default and the concrete qualifier can both call a
member when `bool` and `u32` implement the same indexed trait.
The type stage rejects a receiver with no candidate and a
qualifier for a different bound index. It checks the value
argument against the selected receiver's type.

The Lean frontend comparison agrees on 26 types and three
diagnostics at each target width. It still skips two positive
bodies whose indexed generic obligations the frontend reference
cannot represent. The complete resource example checks through
Rust and the independent Lean Core checker at both widths. It
returns 42 in C, Cranelift and LLVM dev and release.

Against `be165e96`, the ordinary and the single-receiver typing
controls use -0.009% and +0.267% instructions. The 400-call
indexed stress case uses 41.546M instructions and a 4.081 ms
median. It passes with zero diagnostics, and the base reports 401
ambiguities. The compile-time comparison is between equivalent
successful runs for the matched controls.

### 2026-12-08, indexed bounds on free erased resource helpers

A free erased helper can declare `T: InspectAt<key>` and use that
evidence with a token keyed by its logical input. The generic
call uses the checked value both to select the bound and to
instantiate the typed token ports. An ordinary borrowed token
argument and an explicit `needs` entry both pass through this
path. Source rejects a token at a different live location.

Both Core checkers reject changing the emitted call to use
another live key. The Lean suite passes 1,359 fixed cases and
the generated token and proof checks. Removing the guard
against locally created keys standing in for declared bound
indices makes the new negative case check. The Rust fixture
corpus and generated comparisons agree with Lean.

The emitted ordinary-argument and `needs` clients check in
Lean at 32 and 64 bits. Both return 42 with identical object
instructions to the constant return program in C, Cranelift
and LLVM dev and release. The previous receiver-selection
checkpoint passed all 421 elaboration tests along with the
type, coherence and associated-type suites. This checkpoint
also passes the focused source and native tests and the Core
unit and fixture suites.

Against `1ded0547`, the matched 5,000 trait calls in Core use
-0.003% instructions. The ordinary and indexed resource
elaboration controls use -0.159% and -0.005%. The new relay
uses 1,041.067M elaboration instructions and a 232.031 ms
median. The base reports one elaboration diagnostic. Untied
index expressions and independent source-level query coverage
for the positive indexed bodies remain open.

### 2026-12-08, nominal evidence for erased permission records

An erased record containing a typed token can supply nominal trait
evidence. For example, `Right<bool>` and `Right<u32>` can select different
associated types even though neither carries runtime storage. Both Core
checkers preserve the nominal declaration and ordinary argument identity.
Logical keys agree after selection and cannot separate overlapping
implementation heads.

Lean checks 1,364 fixed programs and the generated proof and token
checks. The fixture export and differential checks agree with Rust.
Removing the Lean local-storage guard flips the corresponding negative
case to acceptance. The source example checks in Lean from emitted Core
at 32 and 64 bits and returns 42 in C, Cranelift and LLVM dev and release.
Its instructions match a control with the same ordinary local and no
permission operations.

The focused source type comparison agrees on 17 types and zero
diagnostics at each width. The full source comparison disagrees on
primitive token expressions and logical body coverage in the frontend
reference. The checked source descriptor covers direct unindexed
records. Indexed source heads, whole-record ledger arguments, dependent
snapshot selection and permission-backed `Fungible::same` remain open.

Against `be5b615b`, the matched 5,000 Core trait calls use +0.021%
instructions. The ordinary and indexed resource elaboration controls
use -0.191% and +0.016%. The new source uses 1,020.113M elaboration
instructions with a 216.222 ms median. The base reports three
diagnostics on this source.

### 2026-12-08, concrete permission-backed Fungible laws

A concrete logical token record can implement `Fungible::same` as a
checked erased resource step. Both borrows must have the indexed
implementing type, and the declared result must equate their two
snapshots. The body proves that result from the actual logical fields and
its checked shared token ports. Static calls through a qualified trait
alias and through the type's short path use the same checked helper.
A shared call may name one record twice. A different qualifier index or
a reflexivity-only result signature is rejected.

The Lean model checks two live borrowed ports, rejects selecting a token
of another location, and rejects replacing the equality proof with
reflexivity. Its 1,367 fixed cases and generated checks, including 64
permission-law cases, pass. Disabling the Lean location comparison
admits the wrong-location fixture. The Rust checker agrees on the
exported cases and generated differential checks.

The frontend comparison agrees on 15 types at both pointer widths and
skips generic call requirements and logical type-index identity in the
two affected functions. The exact emitted Core checks independently in
Lean at both widths. Concrete laws currently lower to a typed helper
using the existing token ledger. Checked abstract resource-law calls
under `T: Fungible` and general Fungible contract entries still need a
whole-permission port representation.

The focused source and type suites pass, including a separate source
check that passes the returned proof into a later `needs` entry and
a rejection for replacing the parameter indices in `Self`. C,
Cranelift and LLVM dev and release all return 42 with object instructions
matching a constant-return control.

Against `ca92fef7`, matched instruction counts change by -0.010% for
5,000 Core trait calls, -0.001% for ordinary elaboration, -0.006% for
indexed resource elaboration and +0.222% for indexed trait typing. The
new source takes 1,723.427M elaboration instructions and a 299.310 ms
median. The base reports 3 diagnostics on the same program.

### 2026-12-08, declared bounds on nominal permission heads

An erased record can carry ordinary trait requirements on its generic
parameters. Core substitutes the written type and index arguments and
checks the same declared bounds used by source associated-type lookup.
An undeclared trait in the record and an unsatisfied carrier bound reject
even when they appear only in unused declarations. Nominal identity
still gives no way to construct or move an owned permission.

The Lean model passes 1,371 fixed cases and its generated checks.
Removing the permission-bound check admits the new unused-declaration
rejection. In the focused source comparison, the independent frontend
agrees on 17 types and zero diagnostics at each pointer width. A source
record using `R: Resource` can also be constructed, opened and consumed
through the existing typed resource path while retaining its declared
bound in Core.

The matched instruction counts against `d2554d76` change by -0.019%
for 5,000 Core trait calls, +0.019% for ordinary elaboration, -0.002%
for indexed resource elaboration, +0.222% for indexed trait typing and
+0.009% for concrete permission law elaboration. The new bounded
associated-output case uses 1,006.469M elaboration instructions and a
755.721 ms median sampled while checks were running. The base
reports two diagnostics on this source.

### 2026-12-08, checked layouts for packed nominal permissions

Core validates an erased permission layout's dependent logical field
types and token ports. Packing checks the written logical values and
the actual tokens, then records the declaration, ordinary arguments
and checked key values. Typed field loans use that identity. Moving a
packed record preserves it. Opening the record requires the usual
loan cleanup and packing again requires a fresh layout check.

Lean tests the correct loan and rejects a different live key, another
nominal declaration with the same fields, a wrong field or logical
value, ordinary repacking, abandonment of a linear packed record,
an invalid unused field type and a layout without the Resource
interface. The 1,380 fixed cases and generated checks pass. Removing
the nominal identity comparison makes the wrong-declaration case
check.

Direct construction and field borrowing for concrete unindexed source
records now emit the typed operations. The frontend reference still
disagrees on primitive token expressions and types at record
destructuring in the full source fixture. The independent Core check
covers the emitted layout and ledger operations. Generic source
layouts, retained snapshot values and whole-permission arguments
remain open.

Both Core checkers agree on the fixed fixtures and generated differential
cases. The exact source emits a typed pack and borrow and checks in Lean
at 32 and 64 bits. C, Cranelift and LLVM dev and release return 42 with
the same object instructions as the constant control. The wrong source
location rejects with a proof obligation at the field initializer.

Against `cfef714b`, matched instruction counts change by -0.015% for
5,000 Core trait calls, +0.017% for ordinary elaboration, -0.007% for
indexed resource elaboration, +0.200% for indexed trait typing and
+0.007% for permission law elaboration. The same record program
uses +0.068% elaboration instructions with the nominal layout checks
enabled. Both revisions accept it.

### Whole shared permission arguments

Core can pass one checked record as an ordinary shared argument to an
erased free helper. The checker uses the actual packed record's values
and location identities to instantiate the callee's telescope. A helper
can forward its shared parameter and return a proof about one of its
fields. The record stays with the caller. Neither execution profile
allocates a record or tracks its loans at runtime.

The independent model covers a dependent proof, exact live indices and
nominal identity, borrow modes, overlap with an exclusive field loan,
and attempts to move, unpack, or exclusively borrow a shared argument.
Removing the call's identity check admits the different-live-index case.
Rust and Lean agree on 1,390 fixed cases and the generated comparisons.

Source uses the grouped form for concrete unindexed shared parameters
where the source callers can supply the same checked record. Resource
signatures with field-wise borrowed parameters and prepared proof
bodies retain their existing call path where it is needed for
compatibility. Source support for indexed grouped ports and named
`needs` entries still requires further changes. The Lean frontend type
comparison still disagrees on logical resource bodies, primitive token
expressions and destructured field types, although the exact emitted
source passes the independent Core model at both widths.

The source relay runs on C, Cranelift and LLVM in dev and release,
returns 42, and has the same object instructions as the control. Both
source variants reject an invalid proof or borrow mode. An existing
runtime helper forwarding a shared argument still builds and runs on
Cranelift dev.

Against `c9ab5832`, matched instruction counts change by +0.057% for
5,000 Core trait calls, +0.043% for ordinary elaboration, -0.008% for
indexed resource elaboration, +0.216% for indexed trait typing,
-0.002% for permission law elaboration and -0.018% for nominal packing.
The shared relay accepted by both revisions uses -0.018% elaboration
instructions with grouped ports. Wall-clock samples were collected
while checks ran and varied with the load.

### Generic and indexed layouts

A nominal permission whose ordinary arguments all have declared
`Resource` models can keep those arguments through packing and grouped
shared calls. A returned permission uses the caller's instantiation of
its nominal type. For indexed constructions, elaboration supplies the
checked binder of the actual live key to `PackAs`. Core stores that
identity along with the declared field types and checked values.

The independent model accepts grouped calls with the selected witness,
with and without an index. It rejects missing bounds, a second lawful
carrier of the same permission declaration, and a second live key.
Removing the nominal type comparison admits the lawful but different
carrier. Source still uses field-wise call signatures for indexed
arguments. The checked layout is available for the contract path to
use once its entry types and `Fungible` evidence are checked.

Lean and Rust agree on 1,395 fixed cases and the generated checks. All
429 Rust logical elaboration tests pass. The generic relay, indexed
construction and returned permission check in the model at 32 and 64
bits. Each source returns 42 on C, Cranelift and LLVM in dev and
release and matches the instructions emitted by the preceding revision.
The frontend reference still omits generic resource bodies and logical
index metadata.

The first measurement against `7d18329f` used 0.939% fewer elaboration
instructions for the generic relay and 6.129% more for indexed
construction. Both revisions accept both sources. The matched controls
range from -0.014% to +6.136%.

An exact reborrow of a checked nominal permission can reuse the type
and live binders established by packing. Proof checking also validates
the dependent telescope once for the logical fields of each record
and once for each typed signature input or result telescope. Each field
still has its own type check, including dependent proof fields.

After both changes, the generic relay uses -1.069%
and indexed packing uses +5.472% elaboration instructions
relative to `7d18329f`. The concrete permission law uses
+5.479%, ordinary elaboration uses
-0.010%, and 5,000 Core trait calls use +0.428%.
The indexed case pays for checking its dependent layout and retaining
the exact carrier and key. The fixed and generated Core comparisons
still agree after batching and the three source programs still return
42 on all six backend and profile combinations.

### Explicit shared record requirements

An erased free helper can declare `needs(value: &CapturedRight<R>(key))`
and borrow a whole nominal permission record through a positional or
named `#` entry. Normal type inference can take the carrier from the
written argument, and elaboration can take the key from its checked
layout. A call with no way to determine its key rejects before searching
for a permission. The source checker requires the applicable checked
`Fungible::same` law at the declared permission type. This path covers
shared requirements with direct logical index binders and Resource
prerequisites. Omitted entries, additional proof requirements,
owned and exclusive records, and runtime callees remain follow-ups.

The positional and inferred named calls elaborate through checked Core.
The negative source cases reject a different live key, an undetermined
key, and a missing `Fungible` law. The independent Lean Core checker
accepts both emitted programs at 32 and 64 bits and interprets each to
42. Rust and Lean Core check the record layout, type, key, share mode,
logical field values and law body. Selecting the law for the source
contract is currently checked in Rust. The Lean frontend comparison
reports two disagreements per width because resource bodies and logical
index metadata are not represented there. These checks do not prove
source-to-Core preservation.

The inferred case returns 42 on C, Cranelift and LLVM in dev and
release, with the same instructions as the constant-return control.
Against `5a6b2d5c`, instruction counts increase 0.290% for ordinary
source typing and 0.083% for its elaboration. Indexed packing uses
0.458% more typing and 0.009% more elaboration instructions. Generic
relay elaboration is within 0.001%. The previous revision cannot
measure the newly accepted named call.

### Omitted shared record requirements

When the written arguments and generic arguments determine the type and
key of a shared record requirement, the call may omit that entry. Among
matching live places the checker selects the newest eligible record.
The ordinary and explicit arguments reserve any record being consumed
or exclusively borrowed through one of its fields. A moved record can
only be selected at its new binding, and an unpacked record leaves the
candidate set. A named shared requirement can supply a later call in
the same body.

A source test checks the actual emitted record choices after an explicit
exclusive field argument, a move and a destructure. Reversing the search
order changes the second emitted choice and fails that test. The source
also rejects a request for a different live key and a call after both
matching records have been unpacked. The independent Lean lookup checks
confirm the same choice order using keyed record types. The full Lean
frontend comparison still omits resource bodies and logical index
metadata.

The emitted program passes Lean Core checking and returns 42 at 32 and
64 bits in the model. The host executable returns 42 on C, Cranelift
and LLVM in dev and release with the control's object instructions.

Against `2064088b`, checking the same explicit record call uses 0.007%
more elaboration instructions. Ordinary typing and elaboration change
by +0.016% and −0.019%, indexed packing changes by −0.147% and −0.012%,
and generic relay elaboration changes by +0.003%. The call with an
omitted entry first becomes measurable in this revision. The benchmark
includes both the written and omitted calls in the same program.

### Proof requirements on a shared record

A helper can require a proof such as `@(value.count === wanted)` after
borrowing `value` in `needs`. Core checks ordinary logical inputs first,
then reads the checked fields of the shared record, then checks the
remaining proof arguments against those actual field values. The helper
can use that proof to establish its result. The caller can supply a
proof through `#` or leave it to ordinary proof search. This path covers
shared record contracts on erased helpers.

A source test covers a written proof, an inferred proof, and reuse of
the helper's proof result. A proof for the wrong count and an omitted
proof the caller cannot establish both reject. The Lean model checks
1,398 fixed cases and 64 generated dependent shared record inputs.
Removing the model's proof argument check admits the wrong proof and
fails both checks. Rust and Lean agree on all 1,398 exported cases and
the existing generated differential suites. The exact source checks
and returns 42 in Lean at 32 and 64 bits. All six native backend and
profile combinations return 42 with the control's object instructions.
The frontend reference still omits source resource bodies and logical
index metadata. Source-to-Core preservation remains a separate obligation.

Against `639451c3`, the 5,000-call Core trait control uses 0.494% more
instructions. Ordinary elaboration uses 0.037% fewer and indexed packing
uses 0.004% fewer. The preceding shared-record example with an omitted
entry uses 0.007% more. The new dependent contract example first becomes
measurable in this revision.

### Shared requirements on runtime functions

An ordinary runtime function can borrow a named nominal permission
through `needs`. The caller can pass the borrow explicitly or let a
fully determined type and key select a live record. The runtime
function can inspect its borrowed fields with checked resource steps.
Generic runtime calls preserve the declared ledger key across ordinary
argument checking and return their runtime data through the normal
assignment path. The token checker validates the key before the data
checker handles the instantiated signature.

The source test covers a function parameterized by a key alone and a
function that infers its carrier and key from a written record. A
wrong live key and an attempt to move the borrowed record reject. The
Lean model adds six cases covering these runtime calls, exclusive field
loans and dependent proofs. Removing the record identity check admits
a record with the wrong key. Rust agrees with all 1,404 exported cases.
The exact source also checks in Lean at 32 and 64 bits. Runtime source
contracts that use a shared record alongside a typed certificate are
being implemented separately. The frontend reference still omits
resource bodies and logical index metadata.

All six native backend and profile combinations return 42. Five emit
the control's instructions. LLVM dev emits a dictionary stack adapter
for the function whose only generic parameter is the erased key. That
adapter is unnecessary and has a separate follow-up in this build.

Against `9b86e960`, the 5,000-call Core trait control uses 0.402% more
instructions. The matched ordinary, indexed, omitted-entry and
dependent-proof elaboration controls change by +0.012%, +0.010%,
+0.014% and +0.017%, respectively.

### Runtime certificates and erased keys

A runtime function with an indexed shared record requirement can also
publish a checked guarantee about its runtime result. Certificate
elaboration uses the same checked nominal layouts and logical key
binders as ordinary call elaboration. The caller can use that guarantee
in a checked proof. A guarantee contradicted by the body rejects in
both the source test and the independent Core cases.

A function whose only generic parameters are checked logical keys can
use an ordinary runtime call in dev. Reinstating the dictionary adapter
adds a third runtime body to a two-function test and fails its assertion.
The source that previously emitted an LLVM dev stack adapter now emits
the control's object instructions on all three backends in both profiles.
The certified source also returns 42 on all six combinations, and both
sources check and return 42 in Lean at 32 and 64 bits. Lean and Rust
agree on the 1,406 fixed cases. The frontend reference still omits
source resource bodies and logical index metadata.

Against `f962c899`, development erasure uses 0.011% fewer instructions
on the runtime record example and 0.153% more on the 5,000-call trait
control. Ordinary elaboration changes by +0.140% and runtime record
elaboration by −0.003%.

### Runtime proof requirements on shared fields

A runtime function can require a proof about a field of a shared
permission and return an ordinary runtime value. The checker includes
that proof in the resource signature, where the borrowed record's
actual field values determine the obligation. Proof requirements on
ordinary data still use the typed runtime certificate. A function can
use both paths and forward an admitted record proof to a checked helper.

The source test passes an explicit record proof, discharges a record
requirement at the call, and uses the typed result guarantee. It also
checks a signature with a separate requirement on the ordinary argument.
An incorrect proof, an omitted proof the caller cannot establish, and
an ordinary argument that violates its requirement all reject. Lean
accepts the emitted mixed program at 32 and 64 bits. Changing either the
record-dependent logical argument or the ordinary argument in that Core
program makes Lean reject it. All six native combinations return 42.
One proposition that depends jointly on a shared field and a runtime
snapshot still needs the checked link between those input contexts.
The Lean frontend still omits resource bodies and logical index metadata.

Against `c3abe4cc`, the matched ordinary, certified runtime, and erased
record-proof controls use +0.090%, +0.001% and +0.017% elaboration
instructions. The mixed contract first becomes measurable here.

### Class prerequisites of a Fungible law

An applicable `Fungible` implementation can require `Copy` or `Discard`
on a carrier. The typed contract checks these prerequisites using the
carrier's declared classes and the caller's generic bounds. A generic
helper cannot use a law requiring `Copy` when its signature declares
only `?Discard + Resource`. A helper with `Copy + Resource` and a helper
with a concrete copyable carrier can both use that law. A checked
`Resource` witness remains a separate prerequisite.

Removing the class check makes the missing-bound source case compile and
fails its rejection test. The exact accepted source, including its
explicit law call, checks and returns 42 in Lean at 32 and 64 bits. The
source eligibility check stays in Rust. All six native runs return 42
and emit the control's object instructions. The frontend reference
still omits resource bodies and logical type-index metadata. More
general law selection through associated types and `where` constraints
remains open in this build.

Against `91fb4a80`, ordinary elaboration uses 0.104% more instructions
and the mixed runtime record-proof control uses 0.013% fewer.

### Owned record requirements

An erased helper or runtime function can take a whole named permission
record by value through `needs`. Its body receives the checked record
and can recover its fields. The caller loses the record. The ledger
checks its nominal type, live index and ownership before transferring
the fields. If a field is on loan, the record cannot be selected for
transfer. Omitted arguments use the newest eligible record after
reserving explicit arguments.

Source tests cover explicit inference, implicit selection after a move,
a shared argument reserved before an omitted owned argument, and
temporary ineligibility during a field loan. Removing the loan filter
fails the last case. An independently written Lean test catches a caller
trying to reuse a transferred record if consumption is disabled. Lean
and Rust agree on all 1,412 fixed cases. The Lean suite also checks 64
generated whole-record custody cases. The emitted runtime program checks
and returns 42 in Lean at 32 and 64 bits. C, Cranelift and LLVM all
return 42 in dev and release, with the same object instructions as the
control containing the same runtime statements. Workspace Clippy passes.
The full Rust workspace test command exhausted disk space while linking.

Against `94c683a2`, Core checking uses 0.551% more instructions on the
5,000-call trait control. Elaborating the ordinary and mixed-contract
controls uses 0.150% and 0.006% more instructions respectively. The
owned-record example first becomes measurable here.

Moves currently stay within the record's Core control-flow region.
Exclusive whole-record requirements, whole-record contract outputs,
owned fields in dependent source requirements and trait member record
ports remain open. The Lean source reference still omits resource
bodies and logical index metadata.

### Exclusive record requirements

An erased helper or a runtime function can borrow an entire permission
record through an exclusive `needs` entry. The callee can reborrow the
record or its token fields. The caller retains ownership and the checked
record state. A shared input cannot supply that borrow, and a field loan
or another use of the same record prevents an overlapping call argument.
Implicit lookup considers only live records with the required mode.

The source test covers an explicit mutable argument, an omitted argument,
and a runtime helper that reborrows its input. A call without an eligible
mutable place rejects. Lean passes all 1,419 fixed programs and 64
generated exclusive input cases. Removing its field-loan check makes the
overlap case fail. Rust agrees on the fixed programs and generated
differential suites. The emitted program checks in Lean at both target
widths. C, Cranelift and LLVM return 42 in dev and release and match the
control's object instructions. The Rust Core test suite and Clippy for
Core and elaboration pass.

Against `9b7a9004`, Core checking uses 0.504% more instructions on the
5,000-call trait control. The ordinary, mixed-contract and owned-record
elaboration controls change by +0.129%, −0.004% and +0.003% respectively.

The current checker preserves the packed field state during the call.
Whole-record outputs and trait member record ports remain open.

### Whole-record contract outputs

An erased helper or a runtime function can return a whole permission
through `gives`. It selects an owned record of the exact nominal type
and live key. The caller gets a new binding with custody of the packed
record. Written bindings support both the full list and a named subset.
An unnamed output remains available to implicit lookup.

The source test rebinds a record across an erased call and a runtime
call, consumes an unnamed output, and binds a subset of two record
outputs. A function that lacks the required output fails. Lean checks
1,424 fixed programs and 64 generated output cases. Allowing a borrowed
return makes the borrowed-output test fail. Rust agrees on the fixed
programs and generated differential suites. Core and types unit tests and
Clippy for Core, types and elaboration pass. The emitted program checks
and returns 42 in Lean at 32 and 64 bits. C, Cranelift and LLVM return 42
in dev and release with the matched control's object instructions.

Against `056afbc0`, the 5,000-call Core control uses 0.138% more
instructions. The ordinary source control uses 0.654% more to type-check
and 0.118% more to elaborate. The existing contract elaboration controls
change by −0.007% to +0.022%.

This path handles logical indices already determined on entry. Using a
new logical result as a record's index is the next step for creating
`Lifetime` and returning its `Alive`. Trait member record ports and the
independent source comparison for resource signatures remain open.

### Permission records indexed by a logical result

A function can return a logical key and give a permission record
indexed by that result. The ledger checks the record against the actual
returned key. The caller receives the record at its own binding of that
key, so a different live key of the same type cannot borrow it. The
source test creates a key and passes its permission to a checked helper.
Both erased and runtime bodies work, including an ordinary runtime
result alongside the logical key.

Lean checks 1,429 fixed programs and 64 generated cases. Weakening the
returned-key equality check admits a mismatched key and fails the model
tests. Wrong caller keys and malformed result-index declarations reject.
Rust agrees on the fixed programs and generated differential suites.
The emitted runtime case checks in Lean at 32 and 64 bits. C, Cranelift
and LLVM return 42 in dev and release and match the control's object
instructions. Clippy for Core and elaboration passes.

Against `b53ef96b`, Core checking uses 0.076% more instructions on the
5,000-call trait control. Ordinary elaboration uses 0.067% more, and the
contract elaboration controls change by −0.015% to +0.005%.

### Whole-record transfers across control flow

A checked call or return can take a packed record that was introduced
outside its current branch or loop. At a join, every continuing path must
agree on which inherited records it consumed. Loop exits carry that
ownership forward. A backedge preserves the records held at loop entry.

The source test exercises both branches, an early return and a loop
exit. A single-arm transfer and a backedge that loses a record reject.
Lean checks 1,434 fixed programs and 64 generated cases. Removing the
record agreement check admits the single-arm transfer. Rust agrees on the
fixed cases and generated differential suites. Core's tests and Clippy
pass. The emitted program checks and returns 42 in Lean at 32 and 64 bits.
C, Cranelift and LLVM in dev and release return 42 and match the control's
object instructions.

Against `253f617d`, Core uses 0.009% fewer instructions on the 5,000-call
trait benchmark. Ordinary and indexed-output elaboration use 0.041% and
0.002% more instructions. Unpacking or changing fields of an inherited
record still uses the existing within-region rules.
