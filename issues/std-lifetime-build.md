# Compile the source lifetime library

- **Kind:** task
- **Status:** open
- **Rules:** `types.logical.opaque`, `types.param.logical`, `perm.define`, `perm.index-eq`, `life.types`, `life.rules`, `mod.std.pending`, `mod.std.trusted`

## Goal

A normal source program can pass, borrow and return lifetime-indexed
references and their required permissions through checked generic code.
The source lifetime library is compiled with that program. Its keys and
permissions erase in both build profiles.

## Dependencies

1. Compile referenced std source functions and allow explicit logical value
   parameters in pure logical functions. Define opaque `Lifetime` in source
   and check its identity in the kernel.
2. Carry erased logical terms through runtime signatures, applications and
   associated families. Implement indexed shape slots through the Core
   checker, dictionary lowering and specialization. Checked source argument
   equality and declaration identity precede selection of shared layouts.
3. Check permission values at source. Lower named and type-selected permission
   transfers from `needs` and `gives`, fields and calls. Keep multiplicity,
   borrow modes and exact index equality when converting these uses into Core.
   Ordinary permissions derive from `Token`. Coordinate the signature
   determination rules with the RFC 0003 stream.
4. Validate and emit the authorized trust declarations from std.
   [The source spelling question](std-trusted-declarations.md) remains open.
   Keep E8's accepted explicit trust marking in the Core. Preserve
   [the freshness decision](lifetime-key-fresh.md): each execution of New
   creates a distinct key. A new binder does not establish a distinct value.
5. Assemble `Ref`, `RefMut`, `Lent`, `Alive` and `Dead` from the accepted
   operations. Test mismatched keys, ended scopes, transfer and erasure
   through both build profiles and every supported backend. Integrate
   borrowing and cleanup according to the settled using decisions, including
   E9 where it applies.

## Log

### 2026-12-04, initial foundation

The compiler selects referenced ordinary std functions with source
bodies, including their direct transitive free-function dependencies.
An imported pending declaration is available for resolution. Calling it
still fails elaboration. Explicit logical value parameters of pure free
functions use checked binder identities, and the standard source now
declares the opaque logical type `Lifetime`. The kernel checks a pure
function polymorphic over a lifetime value. A Nat and a separately
declared opaque type with the same private representation each fail to
substitute for a lifetime. The new std path does not confer trust.

The Rust rejection controls distinguish an opaque type from Nat and from a
second opaque type, reject substituting an unrelated logical argument, and
detect loss of a std function's transitive source dependency. Each check was
weakened and restored. An imported but unreferenced std function stays outside
the generated program. Calling a pending std declaration reports P0300.

The normal driver checks the shipped opaque Lifetime declaration and builds
the source-std fixture through C, Cranelift and LLVM. All backend and build-profile
combinations return 42. The test harness also checks the C path with sanitizers.
`perf/lifetime-foundations.json` measures the controlled baseline and head.
A separate Lean term check verifies logical binder selection and rejects using
an unrelated binder. The existing Core lifetime and permission tests remain
the next stage's checks.

The actual-kernel comparison checks 6,797 terms and rechecks 2,390 Rust
accepts in Lean, with 356 direct contexts and zero disagreements.
Core compares 890 fixed and 2,000 generated programs, eleven certificate
families and 2,000 proof-search questions with zero disagreements.
No decided litmus expectation changes.

### 2026-12-04, indexed Core shapes

Core retains logical indices as arguments to generic struct and enum shapes.
A call checks those arguments even when two values have identical layouts.
Packing and unpacking a struct substitutes its indices into permission
fields and invariant terms. A field with the same name as an outer key does
not capture it, including across a mutable borrow of the field.

Both runtime strategies can share the physical layout of shapes whose fields,
payloads and invariants are independent of the index binders. Core fixtures
exercise this through C, Cranelift and LLVM. Dependent layout lowering,
nested indexed ordinary arguments, indexed dispatch and models, and the
source typing and elaboration of lifetime-indexed signatures remain open.
The lifetime library still needs those pieces, source permission transfer,
and the trusted declaration mechanism tracked above.

### 2026-12-04, trusted source spelling approved

The owner chose [the trusted declaration syntax](std-trusted-declarations.md).
Implementation still needs to carry the reason and contract from the
declaring standard package into the Core program and build report.

### 2026-12-04, lifetime permission representation approved

The owner chose a sealed wrapper over a `Token` for `Alive(k)`. The
shared lifetime keeps one exclusive contribution. A read borrows that
contribution, and the scope's end consumes it. The representation is
private and introduces no other primitive permission.

### 2026-12-04, scoped shared references

Source can introduce a shared lifetime with `using r = place.lend()`, name
the key with `using (k, r) = place.lend()`, or use a lending expression
with a block result. The generic source `Ref::get` borrows the sealed
`Alive(k)` contribution and calls the admitted read binding. A borrowed
capability can be used repeatedly. Generated exits consume it before
releasing the held place. The source rejects assignment of an indexed value
outside the block; Core independently rejects carrying such a value past
release. Both profiles erase the key and permission.

The Lean Core model checks and runs the shared operations and nested
values. It rejects the wrong token, including a token from a simultaneous
scope. The Rust checker preserves logical slots through nested ordinary
type arguments. Release specializes functions and retains dependent shape
slots until runtime layout erasure. The source tests cover forwarding and
storing a shared reference inside a generic aggregate, copy reads, named
keys, nested scopes, early returns, and activation inside a generic body.
The build report lists the admitted assumptions with their signatures and
reasons.

The shared path uses the compiler-selected std lending binding. Ordinary
user-defined `Scope` implementations, accessor reads of non-Copy or
unsized referents, projection and tuple lending remain work. The current
`get` contract states the returned type and capability, with the referent
model equality still pending. The Lean frontend comparison has no source
model for the new lending and permission forms. The existing
`name-binding/class-alias-identity` test uses a fully public logical
`Key` in the position reserved for `Lifetime`. The earlier name-binding
case stays as written; its unsupported type cannot produce a checked Core
reference. Indexed aggregate definitions that trigger the conservative
class termination check also remain outside the runnable slice.

### 2026-12-04, read-only accessors through shared references

The std `Ref::deref` declaration yields a shared place under
`&Alive(k)`. Its held alias keeps the capability borrowed through release.
Core rejects consuming the capability while the alias is in force.
The Lean model independently checks and runs a field read from a non-Copy
referent and rejects the wrong cleanup order. The source can use a named
alias or a direct field projection. Generic source exercises both records
and slices through the dictionary and specialization paths. Runtime
projections address the referent in place, without copying its storage.

The named alias can borrow an ordinary type or a slice. Projection that
returns another first-class `Ref`, tuple lending, arbitrary user-defined
`Scope` implementations, and referent model equality remain open.

### 2026-12-04, shared range and text references in generic bodies

Generic code can lend a slice range or a text literal. The development
instance adapter keeps a slice descriptor in its own typed stack slot.
The dictionary operation writes the descriptor when the place is held,
and entry borrows that slot. Indices are evaluated once and no elements
are copied. Different simultaneous ranges get distinct descriptors.
Tests exercise nonempty and empty ranges with dynamic ends, a range of a
borrowed slice and a text literal in both profiles on all three backends.

The [shared reference model](shared-ref-model.md) decision tracks the
relation required for the equality in `Ref::get`. The [projection API
decision](shared-ref-projection-api.md) tracks projecting a first-class
reference while keeping its key. The specified tuple split still needs
runtime tuple and general scope support. The Lean frontend comparison
still omits lifetime indexing and using; the independent Core model
covers the admitted scope, capability and accessor rules.

### 2026-12-05, captured shared-reference models

RFC 0010 records the owner decision. The std lending binding relates the
model to the exact place held at entry. `get` and `deref` expose the same
model after taking the matching shared capability. The public `get` body
checks against the admitted private read declaration. Core validates the
exact propositions these executable bindings may promise. Older raw Core
signatures can omit the propositions.

The source proof search can use the resulting equations in bare `prove`
statements and shared model equality contracts. Tests include a generic
helper, copies, a nested shared reference and a wrong referent. The
separate typed proof-certificate path for named proof values and rewrites
inside lending scopes still needs a model of the new scope operations.
Independent Lean Core checks cover the obligations. The Lean frontend
comparison still excludes the relevant scope and permission forms.

### 2026-12-05, source resource laws and exact shared needs

Source code can implement the standard `Resource` interface for a represented
logical carrier and use its checked laws through generic logical calls. A
resource whose validity predicate is false fails at `valid_empty`. Lean's
ledger has a theorem for checking a wrapper's snapshot agreement from the
validity of two contributions and the wrapper's resource-specific law.

The contract policy requested by the owner comes from the first part of
[RFC 0003](https://github.com/nikhilgarg28/proverb/pull/46). The first source
application is borrowed `Alive`: a call fixes its key before lookup, and
multiple borrows of that exact capability can satisfy a need. This slice
does not move the rest of RFC 0003 into the specification. `Resource`
supplies the ledger laws. Fungibility concerns the permission presented
by a wrapper and may use the resource's laws to prove snapshot agreement.

Logical `Loc<R>` signatures now retain the resource carrier. The next
implementation steps are source `Token` identity, admission of the checked resource witness for token operations, logical
permission wrappers and resource steps, and arbitrary permission transfer
through `needs`, `gives`, ordinary parameters, fields and returns. Exact
signature determination, explicit contract arguments and checked `Fungible`
evidence then need coverage beyond `Alive`. Mutable and owned lending must
preserve exclusivity and restore the final referent on every exit. `Dead`
must come from consuming the matching `Alive` and be usable to reclaim only
the matching `Lent`.

The Lean lifetime resource model proves that End preserves every valid frame,
that the same location cannot have both a live and an ended contribution,
and that a frame-preserving update cannot reverse End. The model does not
provide source lifetime handles.

The two decided resource-empty examples still use unqualified logical
member calls and unbound proposition names. The resolver now also checks
their public trait signatures against the private carrier types they name.
Their programs and expected language outcomes are unchanged. The source-law
compiler tests use qualified calls and check the empty law directly.


### 2026-12-05, ghost death after a resource trace

The independent lifetime model derives an issued key with no live
contribution when End consumes Alive. It proves that this consequence
survives any sequence of Create, Split, Join and Update. Create uses the
issued-key history even when a location's token list is empty. This
theorem covers the resource trace needed for duplicable death evidence.
Source introduction of that evidence still needs checked permission
transfer.


### 2026-12-05, scoped mutable references

Source now supports `using mut r = place.lend_mut()` and the named-key
form. The compiler holds the owner exclusively and enters on its private
shared view. The Core checker requires the exclusive parent, excludes
ordinary access through the view, and forgets the old value of the
parent before restoring it. Scope exit consumes the pinned capability on
normal and early exits. `RefMut::deref_mut` borrows the reference and its
capability for the yielded place. An explicit alias keeps that borrow to
the block, and a temporary access keeps it to the statement.
`RefMut::freeze` consumes the reference and keeps the same key, pointee
and runtime address.

The independent model for owned lending now carries the actual End event
in a trace. Merely observing the absence of a live contribution cannot
introduce a death witness. Reclaim checks the matching witness and
returns the latest lent contents. Source now recognizes `Dead(k)` as a
sealed proposition, so pure logical code can forward evidence it receives.
Its introduction requires a source resource-step path. The owned model
also awaits source elaboration, including ordinary permission transfers. General
`final(r)` reasoning about mutable references still needs the live
referent model and its transfer through calls.

### 2026-12-05, erased source steps that borrow Alive

A source `logic fn` with a borrowed `Alive(k)` requirement can call
another such step and can be called from runtime code. The caller fixes
the lifetime before the same exact-type lookup used for shared access.
Elaboration emits an explicitly declared resource step. Core checks
its effects and rejects ordinary calls in a step, resource steps used as
ordinary calls, and cycles in this erased fragment. The step has no
runtime call. Pure logic rejects its use as a term with P0230. A pinned
scope token still transfers by value only to that scope's exit.

This fragment supports borrowed input and no output permissions. Source
End still needs checked linear inputs and the bridge to a returned typed
proof. Source Token operations, general permission signatures and
reclaiming the executable owned loan remain open.

### 2026-12-05, death fact at scoped End

The two standard cleanup declarations now establish `Dead(k)` on
consuming their `Alive(k)`. Both Core checkers validate the guarantee
against the exact key of the consumed token. The model checks that the
fact becomes available after End and rejects claims before End or for a
different key. The fact erases with the cleanup operation. Source
scoped lending still binds the key only within the scope. Turning an
End event into a first-class proof for callers outside scoped cleanup
remains part of the owned lending and permission-transfer work.

### 2026-12-06, owned Alive transfer on the current compiler

Ported the owned-transfer path from #86. Checked source can transfer
`Alive(k)` in a straight-line function through `needs`, `gives`, ordinary
parameters and results, and explicitly linear runtime structs. A logical
resource step can transfer its owned arguments and results without a
runtime call. The Core checker still validates the exact key and
ownership. Borrowed inputs cannot satisfy owned results, and moving a
permission removes it from the caller's available context.

The source-to-execution test elaborates a logical helper and a generic
runtime relay that packs and extracts an `Alive` field. Its entry harness
reuses the Lean Core fixture's permission supply and consumption, because
source lending pins its token to the matching exit. The tested code
returns 42 through C, Cranelift and LLVM in development and release.
Specialization retains the dependent field for Core rechecking and
erasure removes it from the runtime layout.

This checkpoint covers `Alive`, with its existing sealed
representation. Arbitrary source permission declarations, control-flow
joins for ownership transfer, mixed ordinary permission/data argument
lists, generic `Token` and checked `Fungible`, and source creation of an
owned lifetime permission remain part of this task.

### 2026-12-06, mixed ordinary arguments

Ordinary runtime functions may interleave data and `Alive` parameters.
The elaborator evaluates the written argument sequence before resolving
the remaining `needs` entries. An earlier owned permission argument is
unavailable while later arguments are evaluated. The source execution
test passes data and an owned permission together to the struct
constructor helper. A source test also checks that reversing the order
rejects reuse of the permission by a later argument.

### 2026-12-06, generic borrowed validation model

Lean now derives a valid join from two borrowed contributions of the
same resource location when their values differ. The proof removes one
occurrence from the ledger permutation and shows that the other remains.
A singleton lifetime ledger demonstrates why the inequality premise
matters: two shared aliases of its one live contribution cannot prove
that joining the contribution with itself is valid. The source and Core
compiler path for the generic primitive remains open.

### 2026-12-06, owned permissions through conditionals

Runtime functions track owned `Alive` separately on each `if` arm and
merge only the arms that continue. A conditional in return position
checks each return against the function's contract. A lexical block may
use an outer permission or move one into an outer place. It cannot leave
a newly produced owned permission behind when its binding goes out of
scope. A short-circuit operand must leave the same live permission
bindings as the path that skips it.

### 2026-12-06, owned permissions through loops

Explicit and implicit backedges preserve the live permission bindings at
loop entry. Breaks agree with one another and, in a `while`, with the
exit from a false condition. A return checks the function contract inside
the loop without changing the permissions on its surviving paths.

### 2026-12-06, owned permissions through matches

Enum, Boolean and scalar matches keep the entry ownership separate from
each arm. Guard evaluation precedes the split between an arm and the
next candidate, so its effects are visible on both paths. Only
continuing arms agree at the join. The existing guarded-place path also
requires agreement between the paths of its separate inspection
dispatch. This work still transfers the existing sealed `Alive`
permission. The generic token primitives and permission-bearing
logical aggregates still need compiler support.

### 2026-12-06, generic resource-step calls

A free resource step can instantiate an ordinary generic argument while
retaining its logical indices. Core checks the instantiated permission
arguments and includes the selected declaration in its resource-step
cycle check. Lean and Rust exercise the exact index, rejection of
runtime targets, and rejection of a recursive erased call. The
development backend erases the checked call without a dictionary
entry. Release specializes and checks the step before erasing it.

Source forwarding through an abstract type parameter is tested with
`Alive`. This path does not yet carry typed pure step operands or
instantiate a checked `Resource` witness for the primitive token rules.

### 2026-12-06, Resource bounds on erased steps

When a source resource step declares a `Resource` bound, elaboration
retains the interface and its implementations in generic Core. The
existing logical witness supplies the laws of the represented carrier.
Core rejects an implementation with the witness removed, and checks
both a call using a concrete carrier and an erased helper forwarding an
abstract carrier bound. Source forwarding executes through C, Cranelift
and LLVM in both build profiles. Primitive token operations still need
typed logical inputs and results tied to the selected witness.

### 2026-12-06, Resource interface admission and Create freshness

Elaboration identifies the standard `Resource` declaration by its
resolved item. Both Core checkers check its dependent witness family
against the typed operations and laws of `perm.resource`. A marker
without a logical interface, a different interface and two marked
declarations reject. Implementations continue to supply kernel-checked
witnesses.

The Lean model proves that issuance history accounts for the ledger
after each step and that a valid contribution can initialize a fresh
location in such a world. The ghost construction uses the issuance
history even when an old ledger entry is empty. The typed Core operands
and results, their binding to the token's carrier and indices, and the
source operations are the next part of the task.

### 2026-12-06, typed validity for Create

Lean and Rust independently derive Create's `valid(v)` obligation from the
selected `Resource` witness for its carrier. The dependent projection is
checked under the actual type models, declared witnesses and local logical
binders. A proof about an unrelated contribution cannot satisfy the
obligation. Ill-typed values, unrelated proofs and missing evidence reject.
An ordinary generic function bounded by the standard `Resource` now retains
the trait and checked implementation when elaborated, as resource-step
instances already did.

The source prerequisite query still defers missing `Resource` implementations
to Core when it encounters logical data declarations it cannot represent.
Report the missing implementation at the source call once the query can
represent those carrier declarations. For example, a call with `R = bool`
and only an implementation for the logical enum `Piece` currently reports the
Core failure rather than the generic requirement at the call.

The check covers operands only. A primitive Core step still needs to bind a
fresh `Loc<R>` and an owned token indexed by that location and contribution,
then carry them through source elaboration, transfer and erasure.

### 2026-12-07, typed Core token steps

The first Core fragment checks Create, Split, Join and Validate in
straight-line bodies. Each Create checks the selected witness's validity
predicate before binding a fresh location and an owned contribution. Split
checks the exact joined contribution and consumes the input. Join requires
two distinct owned tokens at the same location, then consumes both.
Validate reads the live contribution and binds its typed proof for later
steps. Both compilation profiles erase these operations. The ledger model
derives validity after dropping an owned contribution from `valid_part`.

Control-flow joins, Update, Validate-two, first-class location use and
permission transfer at ordinary signatures and places remain open. Source
elaboration still needs to emit the primitive operations.

### 2026-12-07, frame updates and two-token validation

The straight-line Core fragment now checks all six primitive token steps.
Update checks the frame implication against the selected Resource witness.
Its proof quantifies the carrier and relates the old and replacement
contributions under the same frame. It consumes the old token and binds the
replacement at the original location. Validate-two checks the shared
location and the disequality of the actual contributions. It preserves both
tokens and adds a proof of validity of their join to the typed context.

Control-flow joins, first-class location values, permission transfer
through ordinary signatures and places, and source elaboration remain open.

### 2026-12-07, local token control flow

Lean and Rust check primitive token ownership per case arm and loop edge.
An exiting arm does not constrain a continuing arm. Continuing arms and
loop exits agree on which incoming token bindings survive, and every
backedge preserves the loop-entry bindings. Primitive tokens allocated
inside an arm or iteration are affine and can be forgotten on exit.
Proofs and location names created in a region stay in that region.

The separate checks cover a returning arm, agreeing and disagreeing moves,
a proof escaping a case, unrelated fresh locations under the same spelling,
fallthrough and explicit backedges, and transfers to enclosing loops. The
five accepted fixtures execute in both profiles with all three backends.
Each emits the same code with the ghost steps removed.

Token locations are still private to the primitive operation checker.
First-class typed locations, explicit proof and permission transport across
joins, ordinary signatures and places, and source elaboration remain open.

Rust records declarations and consumes while checking a control-flow
region, rolls back only those changes between edges, and applies the agreed
consumes at the join. This avoids copying the inherited proof telescope
and token map. Compared with the copying checker, the stress body with 24
live tokens, two proofs and 128 branches used 90.7% fewer counted Core
instructions. Its median check time moved from 125.9 ms to 12.6 ms.
Existing straight-line and no-token controls stayed within 0.04% in
counted instructions. The independent Lean checker still compares
projected states.

### 2026-12-07, typed locations from Create

Create now binds an opaque logical `Loc<R>` alongside the token. Later
primitive steps can use that binding in typed kernel arguments. Rust
elaboration marks the resolved standard location type when the Resource
interface and location type are both present. The Rust and Lean Core
checkers independently check the opaque family and derive the new
location type from the model of the selected carrier. A new binder and
the ledger issuance rule serve different purposes: binder names supply
no freshness proof.

The checked cases use a location in a later proof and reject a wrong
carrier, equating separate creations by reflexivity, a missing family,
a finite or visible representation, and a family marked by another trait.
The source integration test uses the exact location type emitted for the
user-defined Resource. Its two Create steps are supplied in saved Core.

Passing primitive tokens and location results across ordinary call,
place, and explicit join boundaries still needs implementation. Surface
calls to the primitive operations also remain open.

Location binders add context to the kernel checks in these token bodies.
Rust reuses the runtime model's single-pass lift for logical witnesses,
instead of traversing a term once per binder. Against the preceding PR
head, counted instructions increased 1.39% for generic Update, 3.09% for
the unit round trip and 4.37% for the loop fixture. The unchanged branch
control stayed within 0.05%. The matched results are in the performance log.

### 2026-12-07, typed resource calls transfer primitive tokens

The Core resource-call checker now admits checked free monomorphic helpers
with a dependent logical argument telescope and typed token inputs and
results. A call checks logical arguments in order, instantiates the token
ports, checks their carrier, location and contribution, and moves or
borrows the actual token. Returns check the promised types and consume
distinct owned tokens. Borrowed tokens remain available for validation.
A helper cannot use an untyped call, an address, a bodyless declaration
or a recursive erased call to bypass these checks.

The returned token in the forwarding fixture rejoins a piece kept by the
caller. The independent checkers also test a dependent proof argument,
shared aliases, a shared borrow followed by a conflicting move, mismatched
locations and contributions, duplicate transfers, and consuming or
returning a borrow. Development erases the typed call. Release erases the
call and omits its checked ghost helper from the specialized program.

Generic typed signatures, source elaboration, typed logical results,
ordinary runtime signatures, and fields remain open.

The four positive fixtures returned 42 in C, Cranelift, and LLVM in both
profiles. Their emitted code was byte-identical after removing the
runtime caller's ghost steps while retaining the checked declarations.
Against the preceding PR head, counted Core instructions stayed within
0.12% on the ordinary resource call and three primitive token controls.
The 8,000-branch control used 1.59% fewer instructions. The new forwarding
and dependent-proof fixtures took 8.21 ms and 5.00 ms respectively on the
same machine. Matched measurements are in the performance log.

### 2026-12-07, dependent logical results of resource calls

Checked resource helpers can now return typed logical values and proofs
alongside owned primitive tokens. The checkers verify each result
against its type instantiated with the actual earlier values. They then
check the exact token types at those values. The caller gets fresh
logical binders with the types in the signature, and returned tokens
whose indices refer to those binders.

A Create wrapper returns a location and its token. A borrowed Validate
wrapper returns a logical value and proof of its validity. The caller
uses that proof for another Create, then validates the token it borrowed.
The independent rejection cases cover an unrelated returned location
or proof, joining locations from separate calls, and malformed result
types and bindings. Both positive Core programs return 42 on C,
Cranelift and LLVM in both profiles. Their emitted code is identical
with the runtime caller's ghost steps removed.

Counted Core instructions stayed within 0.14% on the four unchanged
controls against the preceding PR head. The location and validity
result fixtures took 4.39 and 7.61 ms respectively. Matched samples are
in the performance log. Generic typed signatures, source calls, and
general storage of primitive tokens remain open.

### 2026-12-07, checked generic resource calls

Typed Core resource calls now instantiate free generic resource helpers.
Ordinary arguments select the logical models and the checked witnesses for
the declared bounds. The call instantiates the logical argument and
result types and the token indices in that telescope. The ordinary token
carrier retains its identity. A generic helper can forward its abstract
Resource witness, and a concrete caller can use the selected
implementation. The checked declarations add no runtime dictionary
entries.

The cases accept concrete and abstract witness selection and reject a
missing bound, an unrelated proof, bad arity, a legacy call that omits the
typed ports, and a cycle. Both positive fixtures execute in both profiles
with C, Cranelift and LLVM. Their emitted code is identical with the ghost
calls and helper declarations removed.

Counted Core instructions stayed within 0.13% on seven unchanged controls
against the preceding PR head. The concrete and forwarded witness cases
took 6.08 and 7.73 ms on the same machine. Matched samples are in the
performance log. Source elaboration of primitive Token calls and general
permission storage remain open.

### 2026-12-07, typed token helper source signatures

The standard library declares the primitive `Token<R>(loc, value)`.
Resolution retains its identity through imports and aliases. Free
source resource helpers lower their logical inputs, shared and owned
token inputs, and typed results to the existing Core token contract.
They can call another such helper with a selected Resource witness,
pass named token requirements explicitly, bind an owned returned token,
and return the token or a checked logical value. The location and
contribution are checked in the kernel context, including when the
carrier is abstract.

The source regression covers abstract and concrete witnesses, explicit
shared contract arguments, an owned local result, and an explicit proof
result. It rejects a different location and token use after a move.
Disabling the elaborator's token admission check makes the wrong-location
case fail the test. Lean and Rust also check the Core emitted from source.
A separate integration feeds the source-lowered helper a token created
in saved Core, accepts its returned token for Validate, and checks the
resulting proof at a subsequent Create. Both checkers reject the same
integration with a different location. Both build profiles on C,
Cranelift and LLVM return 42 and emit identical code with the ghost
operations removed.

The unchanged source controls stayed within 0.16% in counted
instructions across resolution, typing and elaboration. The new
source helper package took 1.77 ms to elaborate in the measured
workload. Matched samples are in the performance log.

Source invocation of primitive operations, binding a helper's pure
logical call result, and runtime permission transfer remain open.

With the source declaration installed, the existing `Token::create`
litmus reaches member lookup. Its recorded progress message reflects
that boundary. The required P0230 rejection remains unchanged.

### 2026-12-07, primitive token operations from source

Source resource helpers can call all six primitive operations. The
selected Resource witness supplies proof types for validity, distinct
contributions and updates. The ledger checks carrier and location
identity, ownership and the exact contribution before erasure. The
source regression exercises bindings and transfers between helpers, and
both checkers reject altered proofs, frames, locations and ownership.

### 2026-12-07, straight-line runtime source token calls

A free runtime function can call a primitive or resource helper in a
statement or binding in its outer body. Elaboration preserves the exact
position of the call among the runtime statements. Later resource calls
can use its checked logical values and proofs and move or borrow its
tokens. Rust and Lean accepted the emitted program and rejected the
mutated location and move cases. Both build profiles and all three
backends returned 42 with byte-identical code after removing the ghost
operations.

The runtime proof and resource telescopes still need a shared path for
runtime snapshots and typed runtime certificates. Token calls inside
nested control flow, typed token ports on runtime signatures and
general permission storage remain open.

### 2026-12-07, resource calls in nested runtime control flow

Free runtime functions can call resource helpers and primitive Token
operations in nested statement and binding positions. Elaboration keeps
each call at its position in the lowered body. It restores branch-local
result binders at joins and keeps proofs from closed source blocks out
of implicit proof search. The ledger still checks ownership across
continuing paths and at loop backedges.

A primitive can use the most recent visible proof directly when its
type matches the required proposition. The emitted Core still checks
that proof against the resource witness. The source regression checks
that this lookup cannot use a proof from a closed block.

### 2026-12-07, runtime proof certificates alongside token actions

A free runtime function can capture a value, perform checked token
operations, and prove facts about the captured version. The runtime
certificate follows the actual runtime statements and the resource
ledger checks every token operation at its original position. Both
checks still run on the emitted Core. The source regression rejects a
proof about the overwritten value and use of a transferred token.

The two proof contexts are still separate. Passing runtime snapshots
to token operations, using token results as ordinary proof evidence,
and exposing token ports on runtime signatures remain open.

### 2026-12-07, token actions in runtime methods

An inherent or trait implementation method can perform token actions
using the Resource evidence declared on its implementation. Elaboration
uses the emitted method's generic scope, and the ledger identifies the
source declaration when it reports a transfer error. A Worker method
with `&self` checks in either form. A later use of its transferred token
rejects at the method declaration. Rust and Lean check the emitted Core,
and C, Cranelift and LLVM produce identical backend output with the ghost
actions removed in development and release builds.

### 2026-12-07, scalar snapshot operands at resource calls

The compiler can use `snap!(x)` for a scalar local in a resource call's
logical arguments, including inside a pure helper that constructs its
proof argument. The resource ledger checks the action for an arbitrary
snapshot of the local's exact type. The ordinary place checker verifies
that the read is permitted at that point. Two uses of the same local
inside one call share an observation. A later call gets its own
observation, so evidence that depends on an earlier read cannot be
silently retargeted to the later one.

Reusing a named snapshot from an earlier statement, importing ordinary
proof facts into the ledger, and exporting resource-produced proofs to
the runtime proof checker remain open.

### 2026-12-07, named snapshots in resource calls

An immutable binding such as `let saved = snap!(x)` can supply a later
resource call. Elaboration records the read at the binding and identifies
the snapshot by its source declaration. An assignment to `x` leaves
`saved` usable. The source regression checks a proof about `saved` after
assignment and rejects substituting a fresh read of `x` for it in the
resource call. Non-resource uses of named snapshots keep using the
ordinary runtime proof machinery.

A checked result of `Token::validate` can still be passed to another
resource action only. A source probe that names the result and supplies
it with `prove(R::valid(R::empty())) by valid` fails in the ordinary
runtime proof translation. That translation needs the proof binder
derived from the ledger's checked result at the call site.

### 2026-12-07, proof search cost for scalar snapshots

The call-site snapshot probe spent 22.54 billion instructions
elaborating a small source file. Proof search built dependent Resource
law projections before checking local proof parameters. It now tries
the existing local and primitive candidates first, in the same order,
and forms law candidates only if those checks fail. The scalar probe
uses 1.50 billion instructions after the change. The direct and named
snapshot probes emit identical checked Core before and after it.

### 2026-12-07, validating a token for an ordinary source proof

A runtime function can bind the result of `Token<R>::validate(&token)`
and use it as ordinary evidence, for example in
`prove(R::valid(R::empty())) by valid`. The same binding can still be
passed to a resource helper. The ledger computes the validity proposition
from the live token and its chosen Resource witness. The ordinary proof
certificate introduces the premise at that statement. Core accepts the
certificate only if the ledger confirms the exact proposition.

Release specialization uses the selected concrete model and Resource
witness to instantiate that premise before rechecking the certificate.
The specialized artifact keeps its checked source alongside the
instantiated body. Standalone Core still requires ledger validation.

The exported predicate can mention the declaration's model types and
checked witnesses. Proofs whose propositions depend on resource-local
values, proof exports in certified loops, and ordinary use of the result
of `validate_two` still need coverage across both proof contexts. Runtime
signature token ports and passing ordinary proof facts into the ledger
also remain open.

### 2026-12-07, exporting combined resource validity

A named result from `Token<R>::validate_two` can also supply an ordinary
proof. Core checks that the two borrowed tokens have the same carrier
and location, checks the distinctness proof, then derives the premise
for the selected witness's joined contribution. The source regression
uses two distinct contributions from a checked Resource implementation.
It uses the result first in an ordinary proof and then as an input to
another resource action.

Both validation operations now support export of propositions closed
over a declaration's models and witnesses. Results that mention
resource-local values and exports in certified loops remain open.

The paired source regression's serialized witness reaches the JSON
recursion limit in `xtask check-core`. The source pipeline checks the
same Core in memory, and the Lean reference decodes and checks it
independently. Native validation uses the source pipeline.

### 2026-12-07, exporting validity that depends on a scalar observation

A token validation result can refer to a scalar snapshot captured
earlier in the function. Core identifies the read at its original
program point. The ledger applies the exported predicate to that
observation, and the runtime certificate applies it to the captured
model of the same place. Integer captures include the range justified
by the checked place type. Assignment after the read leaves the old
proof usable and does not authorize a corresponding proof about the
replacement value.

Release specialization keeps the read and the premise through its
certificate check, then erases both. This covers scalar observations
of local places. Other resource-local values and certified loops still
need to share evidence across the two contexts.

The captured-integer example also reaches the existing JSON depth
limit. Its worker certificate replays from the source proof cache.
The deeper validity helper and whole frontend artifact are rebuilt on
a warm check.

### 2026-12-07, named ordinary proofs as resource operands

A runtime function can pass a named proof established by its checked
proof statements to `Token<R>::create`, `update`, or `validate_two`.
The selected Resource witness determines validity, the frame condition
or distinctness. The ledger checks that the runtime obligation is
exactly that proposition. The runtime certificate proves it at the
operation before using any logical result from that operation.

An input depending on a scalar snapshot keeps the identity of its
original read, even after assignment. The checkers reject a different
snapshot, a different proposition or an absent runtime certificate.
Specialization substitutes the selected models and witnesses into the
input and output predicates, rechecks the runtime certificate, and
erases the ghost operations.

This checkpoint covers named ordinary proof bindings in straight-line
runtime code. General resource-call arguments, replay after source
joins, certified loops, and sharing other resource-local values across
the two proof contexts remain open. Token ports in runtime signatures,
permission fields and the lifetime migration are separate remaining work.

### 2026-12-07, replaying token proofs through branches

A named proof established in a branch can satisfy a primitive token
operation in that branch. An explicit proof result from both arms
can also supply the operation after the arms join. Elaboration replays
the proof at the operation's actual statement, after any scalar
observations already emitted for its operands.

The Rust and Lean proof join checkers transport validation results and
snapshot range facts with their original statement identities. A fact
is available in the shared source context only when it is visible on
every represented continuation. The branch regression rejects both a
different scalar snapshot and a proof sought in a sibling arm.

Certified loops, other resource-local values, and runtime signature
and field transfer still need implementation.

### 2026-12-07, token proofs in certified loops

A certified loop can establish the proof for a primitive token step
and use a validation result at its checked program point. Each read
records the value for that iteration. An integer observation supplies
the range of its place type, including when a primitive uses a proof
term checked entirely by the ledger. The runtime certificate proves
each input requirement before receiving the operation's result premise.

The Rust and Lean loop derivations agree on the resource obligations,
validation premises and snapshot range binders. The source regression
takes a backedge and then exits. It rejects using an earlier proof
with a later read, and a separate source probe rejects seeking a proof
after leaving its loop scope. Removing the input-proof obligation in
Lean makes the forged loop certificate accept.

Arbitrary resource-local values shared with runtime proof code and
token transfer through runtime signatures and fields remain open.

### 2026-12-07, owned token transfer at ordinary Core calls

A Core call can pass runtime arguments and transfer an owned primitive
token to a checked internal function. Its return can carry runtime data
and a token. The ledger checks logical arguments and the exact carrier,
location and contribution of each token. The ordinary place checker
checks the runtime arguments and assignment. Erasure keeps the call
and drops the logical arguments and token transfer.

The Core fixture returns 42 on C, Cranelift and LLVM with development
dictionary lowering and release specialization. Its runtime IR matches
the same call written without ghost operations. Rust and Lean reject a
different location, a reused token, an incompatible runtime argument
and calls that try to bypass the contract. Weakening the location check
in Lean makes the wrong-location fixture accept.

This slice covers value-returning internal free functions with concrete
Core signatures. Source translation, generic runtime targets, logical
results and composition with typed runtime certificates remain open,
along with general permission fields and the lifetime migration.

### 2026-12-07, source calls carrying data and an owned token

An internal free function with a concrete signature can take a runtime
argument and an owned primitive token and return both. Its named
result tuple has at most one runtime component. The runtime argument
and data binding are lowered as ordinary places, and the token indices
and transfer go through the checked Resource telescope. Generic
callers use the same concrete callee in both compilation profiles.
The cleanup pass follows the data assignment and any by-value
runtime operands.

The source regression uses `Token` through an import alias and returns
the token before its numeric result. Both target widths check. Rust
rejects a different location and reuse after moving the token. Lean
accepts the emitted Core and rejects a mutation that reuses the
transferred token.

Generic runtime callees, logical locals shared with ordinary proofs,
and mixed calls in typed proof replay remain open. General permission
transfer through fields and the lifetime migration also remain open.

### 2026-12-07, generic runtime calls carrying tokens

A runtime token call can instantiate an internal free generic function.
The ledger applies the declared type parameters and the selected
Resource witnesses to the logical ports. It checks the exact carrier,
location and contribution independently of the runtime parameters.
The location and contribution values erase. The ordinary data
arguments go through dictionary dispatch in development and specialized
calls in release.

The source regression calls a generic worker at two data widths and
checks both results while each call transfers its token. Rust and Lean
check the emitted Core, including token ownership and the selected
witness. The model rejects a different location, a moved token, a call
without the required logical arguments, a missing witness and a runtime
instance invoked as an erased step. The instantiation checker retains
these call edges when detecting type growth.

Mixed calls in typed proof replay, general permission and field
transfer, and the lifetime migration remain open.

### 2026-12-07, typed proof replay at runtime token calls

Typed caller certificates replay the ordinary runtime effects of calls
carrying owned tokens. This includes the assignment, by-value moves and
new values of mutable arguments. A certified loop accounts for these
effects at its backedge. The ledger checks the logical operands and token
transfer independently against the callee's checked Resource witness.

The source regression transfers a token through a generic call inside a
certified loop, validates the returned token and returns 42 after taking
a backedge. C, Cranelift and LLVM agree in development and release. Lean
independently checks and executes the emitted Core. A stale snapshot
proof is rejected. The independent Core case checks the actual final
Boolean value. Removing that argument's update in Lean makes the stale
certificate case accept.

This covers typed proof replay in the caller. Typed runtime contracts
on mixed callees, arbitrary logical values shared with the resource
ledger, general permission fields and the lifetime migration remain
open. Unsigned snapshots of unconstrained call outputs still require
range evidence in the typed proof checker.

### 2026-12-07, dependent logical results from runtime token calls

A checked internal runtime function can return typed logical values and
proofs together with ordinary data and owned tokens. The ledger checks
each logical result using the actual earlier results, then verifies that
the returned tokens have the promised carrier, location and contribution.
The ordinary checker still checks the runtime return operand and cleanup.
Erasure emits the data return, with each proof and token removed.

The generic source example moves its data result out, discards an unused
generic argument and returns a proof used to create another token. The
same source runs on C, Cranelift and LLVM in development and release.
Lean independently accepts and runs its emitted Core. An unrelated proof,
an omitted proof and an incorrectly typed runtime result reject in the
independent Core cases. The unrelated-proof case accepts if the proof
check is removed. The small Core case erases to identical runtime IR
with its logical arguments, results and token operations removed.

The returned proof can be used for further checked ledger steps.
Sharing arbitrary returned logical values or dependent proofs with the
ordinary proof context and adding typed contracts to mixed callees
remain open, as do general permission fields and the lifetime migration.

### 2026-12-07, moving a token across equal indices

A named primitive token can move to a new local binding. If the binding
has a type annotation, elaboration searches for equalities of its location
and contribution indices. The ledger independently checks the equalities
in the selected Resource telescope and consumes the original binding.
The carrier stays the same. The destination receives the original token
with the proved index presentation.

A generic runtime source example supplies both equalities as proof
arguments and returns the token with its data result. The same operation
can rename a token without specifying indices. The model also rejects a
missing location equality, a proof at the wrong index type, a borrowed
input and use of a moved binding. Weakening the Lean location check makes
the missing-proof case accept.

This supplies the checked index transfer needed for dependent permission
fields. Storage in aggregates and its integration with `take`, `put`,
and `pack` remain open.

### 2026-12-07, local records with typed primitive token fields

A monomorphic runtime struct declared `!Discard` can store a primitive
`Token<R>` alongside immutable logical fields and ordinary data. A direct
local literal initializes the runtime fields in its destination and stores
each token in the erased ledger. `put` records its actual type. `pack`
checks the declared carrier and both indices after substituting the logical
siblings. `take` from an open field recovers its actual type. A direct
named destructuring consumes the enclosing struct and restores the token
and its logical siblings to local bindings.

The source example checks at both target widths and returns 42 on C,
Cranelift and LLVM in both profiles. It rejects a missing location proof
and use of the original token after storing it. Lean independently checks
and runs the emitted Core. The model covers an uninitialized or already
occupied field, a duplicate take, an unrelated equality proof, and
branch-local records. Weakening Lean's `pack` equality check admits the
wrong-location fixture. Removing the record's erased steps from the small
Core example yields byte-identical runtime IR, and the source record's
runtime layout contains only its data field.

The Rust Core, elaboration and erasure suites pass 486 tests. The Core
comparison agrees on 1,195 fixed programs and the sampled families.
Across four matched controls, Callgrind instruction counts change by
−0.016% to +0.007% against `dcdb32b9`. The newly accepted source uses
1.05 billion elaboration instructions. The base emits four diagnostics
for it, so there is no passing timing baseline for that case.

The source path currently handles same-file declarations. Whole-record
movement or passing, field mutation and borrows, generic aggregates, and
general permission wrappers still need work. The storage operations on
an enclosing record are currently unavailable inside a nested branch or
loop in the ledger. This is an implementation limit.

### 2026-12-07, moving a packed token record to a new local

A local `let forwarded = record` moves the data and the packed record's
typed permission storage to the new binding. Destructuring the destination
still recovers the token with its checked indices and the same pure logical
siblings. The original binding becomes unavailable. The model also rejects
moving an open record and reusing an existing destination name. Removing the
invalidation of the original binding from the Lean model makes the reuse
case accept.

The source checks at both target widths. C, Cranelift and LLVM return 42
in both build profiles, as does Lean on the emitted program. The standalone
Core fixture produces byte-identical runtime IR after removing the erased
steps. Functions taking or returning a whole permission-bearing aggregate,
generic aggregates, and field mutation and borrows remain open.

Rust and Lean agree on 1,199 fixed Core programs and the comparison's sampled
families. Matched instruction counts rise by 0.001% to 0.021% against
`ea1dc15f`. The new source uses 1.05 billion elaboration instructions, and
the base diagnoses two errors for it.

### 2026-12-07, passing and returning an owned token record

An internal free function can move in a monomorphic token record and return
one as its sole result. The ordinary calling convention carries the data.
The typed token signature separately carries the immutable logical siblings
and owned token fields. On entry and after a call, the ledger checks and
packs those fields. The caller receives the returned indices, including
when the callee replaces the token and returns a different location. A
direct call can also supply the tail result of a function.

The source regression forwards a record, replaces its token and data, and
reads the returned contents through another function. It checks at both
target widths and returns 42 on C, Cranelift and LLVM in both profiles.
It rejects reuse after passing a record by value and packing the previous
token under the new location. Lean checks and executes the emitted Core.
The independent Core fixtures reject an omitted token field and a returned
token at a different contribution. Removing the argument count check in
the Lean ledger makes the omitted-field case accept.

Both checkers agree on 1,202 fixed Core programs and the sampled families.
The checked fixture erases to byte-identical IR to the equivalent ordinary
data call. Matched instruction counts rise by 0.002% to 0.006% against
`c9f2db81`. The newly accepted source takes 1.07 billion elaboration
instructions. The base reports six errors for it.

This path covers whole owned values in the defining file. Generic shapes,
borrowed arguments, mixed results containing a record, use across files and
field mutation still need elaboration. The Lean comparisons exercise the
Core path. There is no source comparison for this case yet.

### 2026-12-07, token records across files and crates

Elaboration checks a record's logical field types and token indices in its
declaring file. It reuses the checked field schema by declaration identity
within each elaboration pass. Constructors substitute the actual logical
fields into it, and function inputs and results use its typed telescope.
A client can move an opaque record through an ordinary function without
accessing its private fields. Public fields can be constructed and unpacked
from another crate.

A manifest-based test accepts forwarding the record through a dependency
and type alias. It rejects unpacking private fields and using a token at
a different location in a public constructor. The two accepting programs
run on C, Cranelift and LLVM in both profiles and check at both target
widths. Lean independently checks and executes their emitted Core. The
runtime record carries only its data field and keeps the defining type's
identity through the client's alias. Generic records and borrowed arguments
still need work.

Rust and Lean agree on 1,202 fixed Core programs and the sampled families.
Reusing the schema reduces elaboration instructions by 6.027% in a source
with 100 by-value record relays. Against `2f0b45cb`, the four other controls
range from −0.026% to +0.006%. The newly accepted two-file source uses
1.06 billion elaboration instructions. The base diagnoses one error for it.

### 2026-12-07, token records with generic runtime payloads

A packed token record can have ordinary generic data fields while its
erased field types and indices are independent of the type parameters.
Construction, local moves, calls, returns and destructuring preserve the
instantiated data type. Field move and copy decisions use the checked
source instantiation. For a tail call, the temporary uses the result type
in the caller's generic scope.

The source regression forwards both a linear payload and a `u64` payload
through the same generic functions. It checks on both target widths and
returns 42 in C, Cranelift and LLVM in both profiles. It rejects reuse of
a moved record and packing a token at the wrong location. Lean independently
checks and executes the emitted Core. A Core fixture rejects a call whose
result slot selects an equal-width payload type with different signedness.
Removing the slot's type equality check in Lean makes that fixture accept.
The passing Core case erases to the same runtime IR as the data-only call.

Rust and Lean agree on 1,204 fixed Core programs and the sampled families.
Matched elaboration and Core instruction counts change by −0.026% to
+0.007% against `abbc9202`. The newly accepted source uses 1.06 billion
elaboration instructions. The base reports five diagnostics for it.

A record whose token carrier depends on a generic resource parameter still
needs source lowering for the shape's bounds and its logical witness.
Borrowed record arguments and mixed results containing a record also remain
open.

### 2026-12-07, token records with generic resource carriers

An owned record can declare `R: Resource` and carry a `Loc<R>` field and a
`Token<R>` field indexed by that location. The record's runtime shape has
the ordinary Resource bound. Elaboration checks the erased field schema
in the declaration's module, then substitutes the actual carrier, its
logical model and its selected Resource witness. It keeps the logical
sibling binders until construction or transfer supplies their values.

The source fixture constructs, relays and unpacks the same record with two
distinct Resource implementations. Both target widths check. C, Cranelift
and LLVM return 42 in development and release. Lean independently checks
and executes the emitted Core. Source rejects substituting a different
location for the stored token. The independent Core cases reject a missing
Resource witness and packing a token at a different location. Removing the
shape bound admits the first negative case in both checkers. Removing the
Lean packing equality check admits the second. The accepting Core case
erases to the same runtime IR as the constrained data-only call.

Matched elaboration and Core instructions changed by −0.025% to +0.007%
against `b108a59d` across four controls. The new two-carrier source uses
2.30 billion elaboration instructions. The base reports four diagnostics
for it. Wall times varied under concurrent validation.

Generic logical fields whose type is the carrier itself, borrowed record
arguments, field assignment, mixed results containing a record and general
permission wrappers remain open.

### 2026-12-07, returning a token record with separate logical results

A function can return an owned token record alongside separately named
logical values, proofs and tokens. Elaboration keeps the record as the
runtime result and appends its fields to the ordinary logical and token
ports. The ordinary results and the record fields use one Core telescope.
This keeps each token indexed by its original location even when the
results on either side of the record add logical binders.

The source fixture returns both a record and a separate token, checks the
separate token against its returned location, and uses the returned proof
to create another token. Source rejects an unrelated proof at the return.
The independent Core case rejects a returned term that does not inhabit
the declared proof type. Its positive counterpart erases to the same
runtime IR as the data-only call. Lean checks the emitted Core and returns
the same value.

The source checker tries kernel-checked reflexivity before looking for an
explicit index equality proof. Core rechecks the same equality. The mixed
fixture uses 2.12 billion elaboration instructions with this path and
21.97 billion with the previous proof search, a 90.3% reduction on the
same accepting source. The preceding commit reports one diagnostic for it.
Five matched controls changed by −0.027% to +0.026% in instruction count.
The fixture checks at both target widths and returns 42 in development and
release on C, Cranelift and LLVM. A Cranelift development build also passes
the record and proof through a manifest dependency.

### 2026-12-07, shared reads of token records

An ordinary function can accept a shared token record and validate one of
its token fields. Its checked signature takes shared token arguments for
those fields. When the caller owns the record, elaboration takes its
erased field tokens before the call and puts them back afterward. Two
shared arguments for the same field use the same checked token. A callee
can reborrow a shared parameter using the original borrowed field names.

The source fixture validates an owned record's token directly, passes the
record twice to a shared call, and then moves the record to unpack it. It
rejects moving the function's shared parameter. The independent Core
fixture rejects consuming a token received through a shared parameter.
Removing Lean's borrowed-token check for transfers admits that negative
case. The accepting fixture has the same executable IR operations as
the data-only call after collapsing empty blocks. Lean independently
checks and runs the emitted Core. The source checks at both target widths
and returns 42 in development and release on C, Cranelift and LLVM. A
manifest dependency also passes a shared record in Cranelift development.

Across six matched controls, elaboration and Core instruction counts
changed by −0.026% to +0.008% against `fbc1069c`. The new fixture uses 1.54
billion elaboration instructions. The base reports five diagnostics for it.

The temporary take and restoration of an owned record's fields use its
Core control-flow region. Borrowing a local record in a different region,
shared local alias bindings, mutable record borrows and field assignment
still need lowering.

### 2026-12-07, shared token fields across control-flow regions

Core can borrow a packed record's token field from an enclosing region.
The borrowed binding keeps the field's carrier, location and contribution.
A loan must end in the region that created it. Leaving a case arm or loop
with one of its loans still active is rejected. The record stays packed
while a loan is active. Ending one of two shared loans leaves the other
in force. Source lowering uses the same checked loans for shared calls
and direct validation of token fields.

The source fixture borrows an owned record in an `if` arm and validates
its token in a loop. It takes a backedge, exits and moves the record to
unpack its fields. The independent Core fixtures reject consuming a
borrowed field, opening a record with another live loan, and letting a
loan outlive a case arm or loop backedge. Removing the relevant Lean
checks admits the opening and escape cases. After erasure the borrowing
case has the same executable IR operations as the data-only call. The
source checks at both target widths and returns 42 in development and
release on C, Cranelift and LLVM. It also runs across a manifest dependency
in Cranelift development.

The existing shared-call fixture uses 2.475% fewer elaboration instructions
than at `a2fcf284`. The other six controls change by at most 0.007%. The new
branch-and-loop fixture uses 1.53 billion elaboration instructions. The base
reports one diagnostic for it.

Shared local alias bindings, mutable record borrows and field assignment
remain open.

### 2026-12-07, named shared aliases of token records

`let view = &record` binds an ordinary shared hold. Resource elaboration
resolves the alias and any reborrows to the record's original checked
slots. Reading a data field uses the held place. A token-field validation
or shared call uses the same location, carrier and contribution as a
direct borrow. The original record owns the slots throughout the hold.

Source rejects moving the owner while the hold lasts and moving the
record through the alias. The independent Core cases accept a call
through a named hold and reject moving the owner during that hold.
Disabling Lean's shared-hold write check admits the negative case. The
passing fixture has the same executable operations as the data-only
alias. The source fixture reborrows an alias, uses it in a shared call,
then moves the owner once the block ends. It checks at both target widths
and returns 42 on C, Cranelift and LLVM in development and release. The
alias also works across a manifest dependency in Cranelift development.

Eight matched controls range from −0.003% to +0.006% in instruction count
against `7de5772c`. The alias fixture uses 1.53 billion elaboration
instructions. The base reports two diagnostics for it.

Local aliases of individual erased token fields, mutable record borrows
and field assignment remain open.

### 2026-12-07, named shared aliases of token fields

Source can name `&record.owned`, reborrow that alias and pass it to a
shared token operation. A field borrowed from an owned record keeps a Core
ledger loan until the alias's block ends. The field keeps its original
carrier, location and contribution. An alias of a field already borrowed
through a shared parameter uses the existing token binding. These aliases
have no runtime storage.

The compiler rejects moving the owner while the field alias is live.
Independent Core cases cover returning from inside an enclosing loan,
releasing on both continuing arms, and ending a loop-local loan on both
break and continue. Both checkers reject continuing branches that
disagree on whether they closed the loan. Removing Lean's join check
admits that case. The passing source takes a loop backedge, moves the
record after release, and returns 42 under the independent Core model.

The remaining exit case is `abort!()` while a named field loan is live.
Both ledger checkers currently require release before abort, even though
`ops.abort` terminates the process without cleanup. This checkpoint covers
normal scope exits.

The source checks at both target widths and returns 42 on C, Cranelift and
LLVM in development and release. A provider dependency runs the same
field-alias pattern in Cranelift development. The scoped Rust suite passed
492 tests. Lean passed 1,223 fixed Core cases, 64 generated shared-record
cases and 20,000 random programs. The sampled differential checks agree.

Across nine matched controls against `2af08413`, instruction counts changed
by -0.000% to +0.010%. The named-field fixture runs through
elaboration in 1.54 billion instructions. The base reports 3 diagnostics.

### 2026-12-07, abort from a live token-record loan

Both token ledger checkers treat `abort!()` as process termination. The
loan and its owner have no continuation. Returns and loop edges still
enforce their existing cleanup and ownership checks.

The Lean case runs the abort edge. Rust's eight Core fixture tests and the
focused source test pass. Lean and Rust agree on all 1,224 fixed cases and
the samples from `diff-core --fuzz 32`. The source checks at both target
widths and its surviving branch returns 42 on C, Cranelift and LLVM in
development and release. The Cranelift development abort path terminates
with SIGABRT.

Across three matched controls against `14005aa8`, counts
changed by -0.001% to +0.000%.

### 2026-12-07, typed data contracts on runtime token calls

An internal runtime token function can declare a typed requirement and
guarantee over its ordinary data models. A caller must prove the requirement
at the actual argument values and satisfy the token ledger at the same
call. The callee proves the guarantee from the actual data operand at
return. Logical results and owned tokens still use their checked output
types. The rule also applies when a certified loop ends at a token return.

The model of a fresh record starts with vacant slots. It derives the
whole value from the fields actually initialized before pack. This lets a
typed caller build a token record locally and use its runtime data model.
Both the value model and the source proof plan track the availability of
that value.

An explicit proof in a typed body that takes an owned token record still
needs its source boundary carried through the ledger's parameter storage
block. Proofs from arbitrary erased logical operands and results still
need a bridge to ordinary data certificates.

The source fixture returns data, a proof and an owned token through a
certified loop, constructs a token record and uses the first call's data
guarantee to prove a shared call's requirement. Both pointer widths check.
All six native backend and profile combinations return 42. Lean admits
the emitted Core. The exact Rust Core and erasure suites and the focused
source test pass. The Rust and Lean checkers agree on 1,232 fixed cases
and the samples from `diff-core --fuzz 32`. Disabling the Lean certificate
check for token callees admits the false-guarantee case.

Across three matched controls against `0ef57cad`, instruction counts
changed by -0.006% to +0.005%. The mixed source fixture elaborates
in 1.73 billion instructions. The base reports 3 diagnostics for it.

### 2026-12-07, source proofs inside calls with owned token records

When a typed runtime function takes an owned token record, elaboration
places ledger initialization before the source body. The certificate now
visits proof statements and match binders at their original source
positions within that body. The regression proves a local's value after
an assignment. Changing the assignment invalidates the proof at the
written expression.

The focused Rust regression and Clippy pass. Lean separately accepts the
emitted Core. The valid source checks at both target widths and returns
42 on C, Cranelift and LLVM in development and release. The base compiler
rejects the valid source.

Across three matched controls against `821c9679`, instruction counts
changed by -0.039% to +0.065%. The new fixture elaborates in
1.68 billion instructions and the base reports one diagnostic for it.

### 2026-12-07, named proof results from checked runtime token calls

An ordinary proof can use the named result of a checked token helper.
The ledger verifies that the actual evidence proves the exported
proposition under the selected witness and recorded snapshots. The
runtime certificate then uses that exact premise. Specialization keeps
the premise for certificate checking, and both profiles erase it.
A returned proof whose type refers to a separate ledger-only value
still needs a way to bring that value into the ordinary context.

The source regression rejects a different proposition. Three fixed Core
fixtures and 64 generated Lean cases cover correct evidence, an incorrect
proposition and a non-proof binder. Weakening the Lean evidence check
admits the forged proposition. Lean checks and runs the emitted source
Core. The case checks at both target widths and returns 42 on C,
Cranelift and LLVM in development and release. Emitted backend code is
byte-identical after removing the source proof use. The scoped Rust suite
passes 495 tests. Lean passes 1,235 fixed cases and the generated
suites. The Core checkers agree on the fixed and sampled cases in
`diff-core --fuzz 32`.

Three matched controls against `cfd6b303` changed by +0.003% to +0.086% in elaboration instructions. The new source case uses 1.74 billion instructions. The base reports one diagnostic for that case.

### 2026-12-07, dependent logical results in ordinary proofs

A token helper can return a logical value and a proof about that exact
value. The ledger checks the value export's binder and type. The
ordinary certificate quantifies the value and uses the same capture
when importing the dependent proposition. Source elaboration also
exports earlier results that the requested proof depends on. These
bindings erase in both compilation profiles.

The source regression rejects applying the proof to a second result of
the same type. Four fixed Core fixtures and 64 generated Lean examples
cover the accepting case, mismatched identity, wrong type, and a
missing binder. Removing Lean's binder type check admits the
wrong-type case. Both target widths check. Lean independently checks
and runs the emitted Core. C, Cranelift and LLVM return 42 in both
profiles and emit byte-identical code with the proof use removed. A
separate loop probe returns 42 on Cranelift development. The eight
Rust Core fixture tests, five focused source tests, Lean's 1,239 fixed
cases and its generated suites pass. `diff-core --fuzz 32` reports zero
disagreements.

Explicit ordinary proof arguments to token helpers still need to cross
from the runtime certificate into the ledger.

Four matched controls against `27ff0e67` changed by -0.061% to +0.014% in elaboration instructions. The new source case uses 1.74 billion instructions. The base reports one diagnostic for that case.

### 2026-12-07, checked ordinary proof arguments to token helpers

A named proof established in an ordinary body can satisfy a token
helper's explicit logical argument. The runtime certificate proves
the selected callee's instantiated input type at the call site. The
ledger checks that type under the selected Resource witness, binds
the proof for the call and checks the actual argument. This also
works inside a certified function that already accepts tokens.

The six fixed Core fixtures and 64 generated Lean examples cover a
missing certificate, the wrong proposition, and an invalid proof in
a caller with its own token contract. Removing the certificate gate
admits a forged import. Both source regressions reject providing
a proof of the wrong proposition. Both target widths check and Lean
independently checks and runs the emitted Core for each source case.
C, Cranelift and LLVM return 42 in development and release for both
source cases. Replacing the named ordinary proof with an equivalent
direct lemma produces byte-identical backend output. The eight Rust
Core fixture tests, six focused source tests and separate relay
regression pass. The checkers agree on all 1,245 fixed cases and
the sampled families in `diff-core --fuzz 32`.

Five matched controls against `6b189591` changed by -0.057% to +0.018% in elaboration instructions. The new source case uses 1.77 billion instructions. The base reports one diagnostic for that case.

### 2026-12-07, owned logical permission wrappers across ordinary calls

An owned logical `!Discard` struct can carry checked token fields and
pass through ordinary parameters and results beside runtime data. Both
checkers track the original carrier and location. They check that the
record is moved or emptied before a normal exit from its scope. A
process abort still runs no cleanup. The wrapper has no runtime
declaration or ABI slot. This works with concrete and generic Resource
carriers. Named wrapper results preserve their source type even when
two declarations have identical fields.

The two source fixtures check at 32 and 64 bits and return 42 on C,
Cranelift and LLVM in development and release. Lean independently
checks and runs their emitted Core. The source tests reject a leaked
record and a same-layout result with a different source declaration.
The targeted Lean frontend comparison agrees at both widths. The Core
fixture tests and Clippy pass. Lean passes 1,253 fixed cases, 20,000
random checks and the generated suites, including 64 wrapper cases.
Weakening the model's ownership and lexical-exit gates admits the
corresponding malformed cases. The fixed cases and sampled families in
`diff-core --fuzz 32` agree.

Against `2fb37a75` the six elaboration controls changed by -0.043% to
+0.001% in instructions. The standard small Core check changed by
-0.075%. The two type-checking controls changed by +0.009% and +0.272%.
The new fixture uses 1.03 billion elaboration instructions. The base
reports five elaboration diagnostics on it.

Stable type indices on logical wrappers, general contract passing and
Fungible evidence remain open. A wrapper whose location is held in an
ordinary field cannot use its type alone to identify that location.

### 2026-12-07, explicit logical generic arguments on token calls

A free resource helper or runtime token function can bind a logical
value parameter such as `k: Loc<R>` and use it in primitive token
inputs and results. Calls supply the logical argument separately from
their ordinary type and data arguments. The ledger checks the domain
under the selected Resource witness and preserves the exact location
at every transfer. No runtime argument or generic layout entry is
needed for the key.

The source fixture passes a location through a runtime function and
two erased helpers, then validates the returned token. Supplying a
different location of the same type fails. Three independent Lean
fixtures cover a wrapper crossing a call at its declared location
and wrong-location substitutions at entry and return. Removing the
model's location comparison admits both malformed cases. All 1,256
fixed cases, 20,000 random checks and the generated suites passed.
The 64 generated wrapper cases also passed with indexed cases included.
The eight Rust Core fixture tests and 24 resource-focused source
tests passed.

The source checks at both target widths. Lean independently checks
and runs the emitted Core. C, Cranelift and LLVM return 42 in both
profiles. Passing the location as an equivalent ordinary logical
parameter emits byte-identical backend output in all six combinations.
Four elaboration instruction controls against `71286de8` changed by
+0.000% to +0.055%. The new fixture takes 1.27 billion elaboration
instructions. The base reports six diagnostics for it.

The next source slice transfers the type index on a library-defined
permission wrapper. General contract transfer, inferred logical call
arguments and Fungible evidence remain open.

### 2026-12-07, stable location indices on owned logical wrappers

A logical `!Discard` wrapper can declare an index such as
`Right(k: Loc<R>)` and use it directly as a token field's location.
An explicit construction annotation fixes the index. Ordinary
arguments and results retain it through the selected Resource witness.
The wrapper and its index occupy no runtime storage. A location
mismatch rejects at construction, argument transfer or return.

The concrete and generic clients check at both widths and return 42
on C, Cranelift and LLVM in development and release. Lean independently
checks and runs both emitted Core programs. The Rust indexed regression
and two unindexed wrapper regressions passed. The focused Lean reference
agrees on the 5,992 represented names and 604 compared types per width.
A direct Lean frontend probe also checks seven written indexed type
applications and rejects one wrong arity at each width. The frontend
comparison skips logical index identity, which the Core model checks.
The broader frontend run for the earlier nominal return change agrees
on the represented cases in 646 programs per width. Clippy and
repository checks passed.

The three elaboration controls against `d2f98259` changed by -0.019%
to -0.017% in instructions. Type checking changed by +0.301% on the
ordinary control and -0.027% on the new case. The new case uses
1.03 billion elaboration instructions. The base reports three
elaboration diagnostics for it.

An index not identified directly by a token location needs its own
checked equality evidence. Explicit type ascriptions on existing
indexed wrapper values also remain pending. Function ports currently
take explicit logical generic arguments. Fungible contract transfer
and the lifetime migration remain open.

### 2026-12-07, typed moves of indexed permission wrappers

An owned local move can give an indexed logical wrapper an explicit
type. When the source and destination mention different terms, the
checker proves the equality of the required token indices. The ledger
transfers each field and checks the proof before repacking the wrapper.
The source fixture uses evidence of `k === j` to move a value of
`Right(k)` into `Right(j)`. It rejects an unrelated proof and a move to
a second freshly created location. The proof and the wrapper erase.

The source checks at both widths, returns 42 on C, Cranelift and LLVM
in development and release, and checks and runs in Lean as emitted
Core. The focused Rust source regression, eight Core fixture tests,
Clippy and repository checks passed. Lean passed 1,259 fixed cases,
20,000 random programs and the generated suites. The new model
fixtures exercise a separate erased equality argument and result.
They require the equality even when the carrier, contribution and
location of the resource token are unchanged. Skipping those equality
checks admits the two malformed cases. The fixed and sampled cases in
`diff-core --fuzz 32` agree.

Four elaboration controls against `5a7db070` changed by -0.040% to
+0.017% in instructions. The new source uses 1.05 billion instructions.
The base reports two diagnostics on it.

Direct ascriptions on call results and source lowering for separate
non-location indices remain open. The latter can use the checked
logical argument and result slots demonstrated by the model fixtures.

### 2026-12-07, logical wrapper indices independent of token locations

A logical permission wrapper may carry a stable type index that differs
from its token's location. Its ordinary input and result ports carry
the actual index and a proof that it equals the index in the signature.
Source writes the index at construction and passes the wrapper
normally. The ledger checks the equality, independently of the token's
carrier, contribution and ownership. Direct location indices keep
their existing path. The additional proof and index slots erase.

The concrete and generic source examples use the wrapper through owned
and shared calls, and return it unchanged. Wrong indices at an owned
call, shared call or return reject even when the token location and
contribution match. The two focused Rust tests pass. Both source cases
check at 32 and 64 bits, return 42 on C, Cranelift and LLVM in both
profiles, and check and run independently as emitted Core in Lean.
The 1,259 fixed Core cases already include the same-location wrong-index
tests. Clippy and repository checks passed.

Five matched elaboration controls against `41b466e0` changed by
-0.002% to +0.011% in instructions. The new case uses 1.04 billion
instructions. The base reports three elaboration errors for it.
Type ascriptions that change a separate index, and passing these
permissions through `needs` and `gives`, remain open.

### 2026-12-07, explicit primitive Token contract transfer

A runtime function can accept a primitive token in `needs` and return
an owned token in `gives` beside ordinary data. The caller can name the
permission with `let value # returned` and pass it to another checked
call. The elaborator selects the unique live owned token of the exact
type at each return. Branches that reach a join must agree on ownership.
Borrowed, consumed, ambiguous and wrong-location permissions cannot
satisfy the outgoing contract. Neither the token nor the location
occupies a runtime argument or result slot.

The source client exercises two return paths and returns 42 on C,
Cranelift and LLVM in both profiles. It checks at both target widths
and Lean independently checks and runs its emitted Core. A unit-result
client also checks and returns 42 in Cranelift development. The source
tests reject a shared input offered as an owned output, a wrong
location, an ambiguous output and a join with inconsistent ownership.
The 26 focused Rust source tests and eight Core fixture tests passed.
Lean passed 1,263 fixed cases, 20,000 random checks and the generated
suites. Removing the ownership check admits the model's borrowed
output. `diff-core --fuzz 32` found no disagreements.

The targeted resolution and type comparisons agree on represented
cases at both widths. The reference directly confirms that the named
`needs` binding has the generic `Token<R>` carrier and by-value mode.
Clippy and repository checks passed.

Six matched elaboration controls against `5e1ad0a2` changed by
-0.019% to +0.167% in instructions. The two type controls changed
by +0.086% and +0.321%. The new client uses 1.43 billion elaboration
instructions. The base reports two diagnostics for it.

Unnamed outputs, omitted token inputs, loop exits and user-defined
Fungible contract entries remain open. This checkpoint uses explicit
arguments and named outgoing bindings.

### 2026-12-07, typed token contracts across loops

A runtime function with a primitive token `gives` entry can return from
inside a loop or after its breaks. Every backedge preserves the inherited
live tokens. Breaks to the same loop must agree on which inherited tokens
survive. Iteration-local bindings do not become candidates after the loop.
Elaboration tracks the actual continuing paths and the checkers validate
the resulting ledger independently.

The source fixture takes a `while` backedge, exits a nested loop and runs
both the early-return path and the break-then-return path. Source rejects
consumption before a `continue` and disagreeing `break` edges. The three
independent Lean fixtures include jumps to an outer loop. Removing the
model's backedge check admits the malformed backedge. The exact emitted
Core checks and returns 42 in Lean at both target widths. The source
checks at both widths and runs in C, Cranelift and LLVM development and
release builds on the 64-bit host.

The 29 focused Rust source tests passed. Lean passed 1,266 fixed cases,
20,000 generated programs and the generated certificate suites.
`diff-core --fuzz 32` found no disagreements. All three matched
elaboration workloads changed by at most 0.004% in instruction count
against `b9aadd24`. The new fixture uses 1.64 billion instructions.
The base rejects that fixture before elaborating its loops. Unnamed
contract outputs, omitted inputs and general Fungible evidence still
need work.

### 2026-12-07, unnamed primitive token results

A runtime call's unbound primitive token results participate in exact
permission selection in the enclosing function. A result left unbound,
including one written with `# _`, can satisfy the caller's `gives` on
return from that scope. The unnamed result has its own ledger identity.
The consumed input cannot satisfy the return and an unnamed result
inside a nested block is unavailable after that block ends.

The accepting source calls a generic helper, retains its unnamed
permission result and forwards it to the outer caller. A second source
check uses `# _`, and a block-scope probe rejects. The independent
Lean model accepts the forwarded token and rejects returning the
argument already consumed by the call. Removing call consumption in
Lean makes the negative case accept.

All three token-contract source regressions passed. Lean passed 1,268
fixed cases, 20,000 generated programs and the generated certificate
suites. The exact emitted Core checks and returns 42 at both widths in
Lean. C, Cranelift and LLVM dev and release builds return 42 on the
64-bit host. The Core comparison found zero disagreements.
Four matched elaboration workloads changed by +0.002% to +0.019%
in instructions against `aa758a31`. The new source uses 1.31 billion
instructions. The base rejects it. Omitted input selection remains open.

### 2026-12-07, implicit primitive token contract inputs

Runtime bodies can now discharge omitted primitive token requirements
through exact type lookup. Elaboration instantiates the callee's checked
carrier, location and contribution from the written arguments before
searching current bindings. It also checks that by-value entries receive
owned tokens and that a single call cannot consume a token borrowed by
another argument. Scope lookup admits one matching live token under the
current specification. The later RFC 0003 candidate policy belongs to
its separate build stream.

The source regression selects an owned token despite a different live
location, forwards the returned permission without naming it, borrows it
repeatedly and passes it on. It rejects after consuming the matching
token, when only shared access exists for an owned entry and when two
live tokens match. The Lean fixtures check shared use of a returned
token and reject sharing the consumed argument. Removing Lean's call
consumption admits the negative fixture.

The four token-contract source regressions and eight Rust Core fixture
tests passed. Lean passed 1,270 fixed cases, 20,000 random programs and
the generated suites. The Core comparison found zero disagreements.
Both widths check from source and return 42 in Lean's independent
execution of the emitted Core. C, Cranelift and LLVM return 42 in dev
and release on the 64-bit host. Implicit lookup within erased resource
helper bodies is still open.

Five matched elaboration workloads changed by -0.026% to +0.012%
in instructions against `2a91152a`. The newly supported fixture
uses 1.65 billion elaboration instructions. The base reports one
diagnostic before elaborating that path.

### 2026-12-07, primitive token contracts on erased helpers

Erased resource helpers can use the same exact primitive Token input and
output rules as ordinary runtime functions. A caller can bind an erased
helper's result with `let _ # token` or leave it unnamed for another call.
An erased helper with no ordinary result can return its matching owned
token through `gives`. A borrow cannot satisfy that slot. Both model
and compiler reject returning the argument already consumed by a call.

The source fixture crosses two generic erased calls, then uses the
forwarded permission in a runtime call. Both widths check and Lean
independently executes their emitted Core. The fixture returns 42 on C,
Cranelift and LLVM in dev and release on the 64-bit host. Removing
the erased forwarding call leaves byte-identical backend text in all
six combinations. Lean passed 1,272 fixed cases, 20,000 random programs
and the generated suites. The Core comparison found no disagreements.
Removing Lean's call consumption makes the rejected case pass.

Six matched elaboration sources changed by -0.062% to -0.013% in
instruction count against `f8aec193`. The newly supported fixture uses
1.37 billion instructions. The base reports two diagnostics instead.

### 2026-12-08, reduce the cost of checking lifetime frame proofs

The proof kernel interns exact binder telescopes and reuses equality
transport reductions in the same context. It skips unaffected subterms
when lifting or substituting binders. Elaboration borrows application
arguments during inspection, lifts each rewrite pattern once per binder
depth, and lifts a sequence of checked proof statements directly to
their final depths. The resulting terms retain all of their proof
checks.

The standalone lifetime frame proof uses 28.2% fewer elaboration
instructions than `269ee453`. Five interleaved runs put median
elaboration at 2.2677 s, down from 2.6146 s. Ordinary source elaboration
and the 5,000-call trait Core control move by −0.014% and −0.034% in
instruction count. The [performance log](../perf/log.jsonl) has the
measurements. The full source resource experiment can check a live
contribution's update to ended, and a false claim of validity for a
live contribution joined with an ended frame rejects. Connecting this
carrier to the public lifetime API remains work.

Lean independently checks the emitted permission control-flow program
at 32 and 64 bits. The C, Cranelift and LLVM builds in dev and release
produce the same runtime instructions as the matched controls and
return 42. The typed proof comparison sends 1,834 terms to the two
kernels with zero disagreements. Mutating scope reuse, binder
substitution, rewrite capture and statement lifting makes the
corresponding Rust tests fail.

### 2026-12-08, check the lifetime carrier in standard source

The private lifetime carrier implements the four-state algebra in
`Proverb.LifetimeResource`. Its source implementation proves the
`Resource` laws and checks the frame for a live-to-ended update.
`new_live` calls the ordinary token creation rule. `end_live` takes the
owned live contribution and returns an ended contribution at exactly the
same location. Standard-library selection now retains the carrier's
resource witness and its logical helpers. The public `Lifetime`,
`Alive`, and first-class `Dead` interfaces still need to connect to these
operations.

A test exercises the actual standard source using a test-only entry
point. Core accepts the transition and rejects an attempt to validate
the consumed live token. Lean accepts and runs the emitted programs at
32 and 64 bits and rejects the same stale token in Core. Removing
selection of the standard resource witness fails the source regression.
The independent lifetime model continues to prove that death is
irreversible and incompatible with a live contribution at the same key.

Elaboration now emits unfolding packages for proof-valued bodies when
an explicit opening can reach them. Bodies without such a request are
checked as opaque definitions. The alias and qualified member test fails
if requested proof equations are omitted. The typed proof comparison
checks 1,834 terms with zero disagreements.

The ordinary 800-helper resolve benchmark uses 70.7% fewer instructions
than `269ee453` after reusing generic argument namespaces and resolving
both import namespaces together. Type checking uses 0.169% more and
elaboration uses 0.008% fewer instructions. The lifetime frame proof
uses 69.2% fewer elaboration instructions than `269ee453`, with peak
RSS falling from 447,188 to 96,852 KiB. The independent resolver
comparison agrees on all 649 programs and 15,690 names in its
supported corpus.

### 2026-12-08, produce a checked first-class death proof

The private standard helper constructs the opaque lifetime around its newly
issued typed location. Ending it takes the live contribution at that
location, performs the checked frame-preserving update, and consumes the
ended contribution to return `@Dead(key)`. The bodyless erased declaration
for the existing End rule appears in the build's trust report. Both Core
checkers validate its typed signature even if no call uses it. The Lean
resource model also derives death from the ended contribution and validity.

The standard-source fixture binds the returned proof and forwards it as an
ordinary argument. Reusing the consumed live capability or forwarding a
proof for a different key rejects. Removing the marker or supplying an
ill-typed proof result also rejects. This checkpoint exercises the private
resource-backed helper. Public `Alive` and the scoped `Ref` and `RefMut`
bindings still use the existing protocol.

All 448 Rust logical-source tests and 1,437 fixed Lean cases passed. Lean
also checked and ran the exact emitted Core at 32 and 64 bits. Changing
the type of the standard End result fails in both Core checkers. C,
Cranelift and LLVM in development and release all return 42, with the
same instruction disassembly as the control that omits the proof.

Against `10bf228f`, ordinary elaboration uses 0.071% fewer instructions.
The same opaque Lifetime client uses 0.13% more and the existing scoped
shared-reference client uses 0.71% more. On the same compiler with the
previous and new standard relay sources, three interleaved runs put
median elaboration at 1,560 and 1,590 ms and Core checking plus erasure
preparation at 834 and 794 ms. These timings include the private resource
proofs and have overlapping samples.

### 2026-12-08, name a returned lifetime in an erased call

An erased resource call can use an immutable local of its declared opaque
index type as an explicit generic argument. Named logical results retain
their opaque nominal type in the frontend. Copyable logical aliases retain
the same checked value and erase with it. Passing a capability for another
live key of the same type rejects at the supplied permission.

The Rust logical-source suite passed all 448 tests. The focused source
test passed again after consolidating index-name lookup. Lean checked and
ran the exact standard-lifetime Core at 32 and 64 bits. Changing the
emitted target to another live key rejects. The Lean frontend compares
the signatures and records three typed-token bodies as outside its
runtime checking coverage per width. The filtered comparison covered
eight programs at each width with no disagreements within that coverage.
C, Cranelift and LLVM in development and release return 42 with the same
instructions as the inferred-key control.

Against `d8c2d4bc`, the 800-helper control uses 0.12% more type-checking
instructions and 0.014% more elaboration instructions. The existing scoped
shared-reference client uses 0.068% more elaboration instructions.
Profiling identified a repeated index-path lookup. Resolving that path
once reduced the type-checking increase from 1.10% to 0.12%.

Ordinary runtime type arguments referring to returned local logical
values remain open. The `Lent` probe also needs typed contracts to model
an indexed runtime aggregate and carry its lifetime through the proof
telescope. The probe reaches those compiler boundaries with a private
backing field and an explicit `Dead` requirement.

### 2026-12-08, check models of runtime records with erased indices

An ordinary runtime record whose logical index does not occur in its
fields can participate in typed runtime contracts. The structural model
uses the actual fields, declaration, and ordinary arguments. A shared
model does not equate the indices of two instances. Both Core checkers
still reject index-dependent fields in this model path. Complete
snapshots of indexed records remain outside this checkpoint.

The source fixture constructs an indexed record inside a shared loan and
calls a function with a checked result certificate. The compiler rejects
a wrong result and rejects passing values for different keys to a
same-key signature. The previous compiler rejects the positive fixture
at model construction. Lean independently constructs a field projection
certificate, rejects an incorrect result and rejects a changed call
index. The updated Core fixture set agrees on all 1,446 verdicts.
Lean also admitted the exact source-emitted Core at both pointer widths,
and changing an emitted branch result invalidated the certificate in both
checkers.

The example returns 42 in development and release on C, Cranelift, and
LLVM. Every executable has the same instruction disassembly as its
counterpart without the proof. Against `a668ada5`, the 5,000-trait-call
control uses 0.020% more checking instructions, the ordinary scope
control uses 0.20% fewer, and the 800-helper source uses 0.13% fewer
elaboration instructions. These are unchanged control workloads, with no
timing comparison for the newly admitted source program.

This lets a runtime contract take a record with a lifetime index. Passing
that index as a logical term to a typed runtime contract, including
`needs(@Dead(key))` on reclaim, still needs a checked binder path.

### 2026-12-08, project the fields of a linear indexed record in a contract

The elaborator can use a checked runtime record's exact indexed type
to type a projection such as `model!(value).data`. The source test
consumes a `!Discard` record with a `?Discard` payload, returns that
payload, and proves its model is the captured field. A second helper
establishes a checked requirement on that field and forwards it to
another generic function. False results and an insufficient forwarded
requirement reject. No new trust is used.

Lean accepts and runs the emitted Core at both pointer widths. Editing
the forwarding requirement in the emitted Core from 42 to 41 causes
both checkers to reject it. All six native backend/profile combinations
return 42 with instruction disassembly identical to the control
without the contracts. Against `0be87f97`, ordinary elaboration uses
0.13% fewer instructions and the aggregate-contract workload uses 0.12%
more. The wall-time samples overlap.

The reclaim-shaped source probe now reaches the `key` in
`needs(death: @Dead(key))`. A typed contract still needs to bind the
actual logical key and instantiate that binder from the checked call
target. The backing model alone carries no evidence of death.

### 2026-12-08, require an erased proof of the exact lifetime index

An ordinary generic runtime function can require `@Dead(key)` through
the checked logical-input telescope. This works when its data arguments
and result are ordinary runtime values and it transfers no permission.
Calls retain the selected logical index and the supplied proof until
Core checks them. The proof and the key erase.

A source fixture creates a lifetime, ends it through the checked resource
helper and passes the resulting proof to a runtime call. A proof for
another ended lifetime rejects. The same fixture admits and checks a
generic pair of reclaim-shaped functions that consume an indexed backing
and forward its death requirement. These declarations also check in a
package with no resource operation. The compiler selects the checked
Resource interface used by the telescope for that package.

Independent Lean cases run a call using matching evidence, reject
evidence for another key, reject a mismatched backing index, and reject
an ordinary call that tries to bypass the typed inputs. Lean also
checked and ran the source-emitted program at both pointer widths.
The scalar call returns 42 in development and release on C, Cranelift
and LLVM. The disassembly matches the equivalent ordinary call.

The remaining source boundary is constructing and passing a runtime
backing indexed by the key returned from an erased call. The runtime
callee's checked declaration and the proof argument are represented.

The 451-test Rust logical-source run passed, as did 55 Core unit tests,
the typechecker UI suite, the focused standalone-signature rerun and
1,450 fixed Lean cases. The Rust comparison agrees with all 1,450
fixtures, 2,400 generated Core cases and 200 search questions.

Against `a505977d`, checking instructions fell by 0.013% on the
5,000-trait-call control and 0.18% on the ordinary scope control. The
800-helper program uses 0.11% more type-checking and 0.15% more
elaboration instructions. Three interleaved calls on the same
compiler put median elaboration at 1,846 ms for the ordinary relay
and 1,921 ms for the typed proof relay. The other median stages were
901 to 971 ms for Core checking and preparation, and 1,949 to 2,262 ms
for development dictionary lowering and erasure. The relay timings
include the standard lifetime Resource proofs and varied between runs.

### 2026-12-20, explicit lending and iterator loops

The compiler follows the standard lending accessor's result to a
`Scope<k>` implementation. The index lives on the trait while the
indexed associated type spelling in chapter 10 remains unsupported in
this path. This implements the two derived loans. General scope entry
and exit methods still require separate work.

A loop over a generic iterator works with a borrowed source, as checked
by `generic_loop_consumes_a_borrowing_iterator`. Directly specializing
the loop to a cursor containing a shared handle can still fail. For
example, inside `using x.lend() as r`, the loop
`for n in once(r) { visit(n.get()); }` fails with P0200 at the loop.
Core rejects the generated initial model binding for the iterator.
Check structural models containing a field with its own model before
extending this path. The compiler must retain the loop's proof obligations.

Exclusive exit records a write to the parent for loop and branch joins.
The explicit write followed by a break runs in both profiles. The
`mutable-scopes-restore-referent` example now reaches its final
`x + 2u32`. The helper's signature supplies no upper bound for that
addition, so the checker still reports P0312. The older `*r += 1`
example still requires lowering a compound assignment through a dereference.

### 2026-12-20, independent review of explicit lending

A specialized loop over `once(r)` lost the nested model conversion twice.
The proof of the initial iterator model used the runtime fields of the
handle. The proof returned by `next` also lost the conversion under
`Option<Self::Item>`. Elaboration now retains the conversions of
parameters and projections in structural contracts. Lean and Rust compose
a model function for nested named type arguments with their own models.
The same constructor applications and case splits are checked as
ordinary proof terms. No new assumptions are required.

The [iterator tests](../examples/iterators/tests/lending.prvb) run
both `once(r)` and `once(r).copied()` directly in a written scope, then
mutate the owner. A separate two-field item with a Boolean model exercises
the same path. A generic relay preserves the model of an option. Replacing
the argument with `None` fails the caller's guarantee with P0312.

An omitted binding and `as _` both retain the capability until cleanup.
Tests reject writes to the owner in either case. The accessor protocol
now checks the implementation head and lifetime argument as well as the
associated types. Direct calls to the scope trait's entry and exit
report P0229, including under an import alias.

The [remaining rule and fixture questions](explicit-loan-holds.md)
need a design decision. The tests for a mutable view and an early
return exercise restoration without assuming a postcondition absent
from a helper's signature.

The in-place loop rule applies to projections too. For a head such
as `&mut pair.0`, bind the mutable place once and carry its snapshot
like the snapshot of a named hold at a join. A break releases the
cursor with its updated position. Writing `pair.1` during iteration
succeeds, and replacing `pair.0` during iteration reports P0307.
