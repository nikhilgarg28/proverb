# Erased core

`chapter13::Checked13` checks chapter 13 Core before its runtime
declarations are prepared. `chapter13::erase` then lowers each function
independently, in parallel. No source tree, proof term, permission, lifetime key or C construct occurs in
the output. Types and declarations have program-wide dense identifiers;
locals and loop labels have per-function identifiers.
Structured statements live in a per-function array, with child IDs instead
of individual boxed allocations. Reference types introduced by lending
are interned per function and merged deterministically after workers finish.

An internal, monomorphic function returning `u32` with a single checked
`gives(@(result < literal))` can retain the nonzero exclusive limit on its
return statements. [Projection](src/chapter13/body/postcondition.rs)
recognizes the exact Core application and result binder. It never runs
search, normalizes a term or infers facts from source names. Missing the
shape leaves the original return. The annotation is part of the serialized
function body and has the runtime behavior of an ordinary return. The
canonical Lean comparison projects away only the bound. As with proved
arithmetic, direct producers of this IR must justify the annotation.

The supported input includes resolved 8/16/32/64-bit integer constants,
bool, unit, pointers, structs, enums, fixed arrays, slices, indirect calls,
immutable scalar/array statics, structured control flow and holds. Integer
arithmetic remains the model's u32 fragment, including remainder, shifts,
and bitwise operators. Boolean bitwise operators retain boolean results.
Shift counts and nonzero divisors have been proved before erasure. A hold on a local or dereference reuses its storage.
A projected hold captures its address once, including any dynamic index.
The model's trusted monomorphic lifetime declarations use the same
one-pointer representation as legacy references. Logical keys and shares
never become pointer fields. General accessor bodies, arbitrary trusted
accessor implementations, projected references beyond the represented
place forms, and generic source elaboration remain unsupported.

Shared tuple parameters receive one address per runtime leaf, in field
order. A nested group keeps the original addresses, including repeated
ones. A top-level unit takes no arguments, while a unit component keeps
its slot. Calls, member thunks and function pointer types must all follow
this convention. Exclusive tuples still split only at the outer level.

Permission state and proof-field invariants are checked before erasure.
A Core `absurd` carries a checked proof of False at that program point.
Erasure preserves it as `Stmt::Unreachable`. Explicit aborts and defensive
fallbacks retain `Stmt::Abort`. The Lean erasure and interpreter distinguish
these exits in the same way.
Unit, empty structs, all-erased structs and arrays of zero-sized elements
have no payload. The typed IR retains their logical component positions;
the backend omits their physical fields and storage. Calls still execute.
Optional linkage and public type-alias metadata classify foreign entries
and layouts. The core checker validates every extern function definition
before erasure, including unused functions. Publication requests are left
for the backend. Erasure retains Copy/Discard flags and whether logical
fields were removed, as well as enum linkage and alias targets (an erased
logical target is represented by absence). This lets the backend reject
ineligible standalone types after erasure without putting publication
checks in the core checker.

The IR keeps function calls even when they return unit. Moves and copies
both become reads. Logical fields and operations disappear. Runtime struct
identity, enum tags, borrows, references and assertions remain. Locals are
storage slots; `End` ends their logical lifetime, with no destructor invented
by this stage. Reusing a slot after `End` is valid because checked core has
already accounted for every access and drop.

Development dictionary bodies also reuse such slots when their core types are
exactly equal. Different type parameters or logical indices do not become the
same type because an instance has equal layouts. Repeated local names with
different core types remain explicitly unsupported by dictionary lowering.

A whole-local hold in a shared development body reuses the current slot
address. Field and element holds ask the instance's layout callback for the
address. An element hold evaluates its index when the hold is made.
A branch on a projected Boolean reads it through the layout callback
before the shared body chooses a successor. Release restores the slot's home address. Nested holds therefore
read and write the original storage, including across calls.

Bindings use an undo journal across branches and loops. Only changes are
saved for a control-flow exit; the local table is not copied at branches.
The output order is the declaration order regardless of thread scheduling.

## Chapter 13 item requests

`chapter13::Erasure::new` takes a checked program, target and specialization
policy. It builds the declaration and specialization indexes once. A
non-generic runtime declaration can be requested with `root(name)`. Its
`Request::lower` returns a `LocalBody` without lowering callees. Following a
callee yields another request pinned to this environment. Callers can key
work by `Request::identity`. The `InstanceKey` distinguishes functions,
shared bodies, thunks and cleanup routines even if their display names
coincide. A specialized function and its adapter implement one symbol.
Thunks use trait and method names, the runtime receiver and the exact
type arguments used in dispatch, even if an argument itself erases. A key alone gives no assurance that the defining inputs match.
For priority requests, `InstanceKey::scheduling_key` groups specializations
and adapters with the originating declaration. Thunks and cleanup routines
use their generated symbols directly.

The local function's types, constructor indices, calls and static operands
address its own tables. A data slot describes a named static, member table
or type record. The batch collector uses the same lowering function and
assigns program-wide numbers only at link time. It also expands witness
tables and checks the whole erasure. For a linked subset, `Request::collect`
places the requested instance at function slot zero and follows calls,
table entries and named data imports. It gives reachable statics dense
slots in discovery order. `Erasure::collect_roots` starts the same walk
from a list of concrete function names. Each distinct root takes one
slot in first-request order, before any imports. Unknown names and open
generics fail the request. The empty list produces an empty selection.
The driver still requires whole-target validation before execution.

Chapter 13 uses the same lowering for a single checked request and eager
collection. The [scheduler](../work/src/lib.rs) publishes results in input
order. On publication, the collector assigns each newly referenced instance
its permanent index for this build. Workers can pick it up while earlier
siblings finish. A recursive edge only records the existing index. No worker
waits on its own dependency. Relocation runs as each result is published.
Discovery errors still take precedence over relocation errors.

Follow a local static operand through `LocalBody::data_requests`. Its
`DataRequest::identity` distinguishes named statics, type records and member
tables. A table key includes the complete bound in Core tree form, so it
preserves logical indices across stores. The batch linker compares bounds
directly in the revision and skips this serialization.
`DataRequest::lower` returns a local initializer, runtime types and function
imports. Size and alignment operands use that initializer's type slots.
Function address operands refer to its imports, including witness thunks
and record drop glue. Reading a table does not lower the functions it
names. The batch collector consumes the same initializers and relocates
them into its single data address space. Exact bounds distinguish member
tables even when their rendered names coincide.

### Trait values

In a runtime trait value the first field is the payload. Each hidden type
then contributes a pointer to its static type record and a pointer to each
member table in shared-ABI order, including supertraits. Both kinds of
static use the ordinary local data requests. Opening a value loads those
addresses at the open site. Nested opens may read outer witnesses. Hiding
an opened type again forwards the same addresses. A payload projection is
a place, so borrowing it keeps the original storage. Only the payload
needs cleanup. Logical trait values contribute no runtime fields.

This path covers concrete payload types with argument-free bounds.
Payload types that still name a hidden parameter, parameterized bounds
and general calls at opened type arguments need further lowering. The
checked Core fixtures exercise a subset of the source language.

### Live edits

For fully filled Core, keep a `LiveSession` and call `update` with the
current store, program, target, specialization policy and worker count.
A successful `Revision` exposes checked Core and an immutable linked program.
Clone the latter's `Arc` to keep a running image pinned across edits.

For elaborated source with proof holes, use
`LiveSession::with_search(search, library)` and call `update_and_fill`
with each revision's unfilled program. Use deterministic search such as
`proverb_elab::from_typed::FactSearch`. The session fixes the search and
library for its lifetime. Start another session to change either. Each
update validates the library prefix. Cached solutions belong to a specific
declaration, its unfilled body and the store holding the terms. They are
applied to the current body slots only after all checks succeed. On a
check error the caller's program is unchanged. An erasure error leaves
the checked solutions in the program. A strict session cannot see these
cached results.

Independent filling sessions may pass a common `LibraryInstances` to
`PendingRevision::erase_with_library`. One-shot callers can use
`LibraryInstances::collect` with the same cache. Each link owns its dense
indices. A failed link leaves the cache unchanged.
The first successful link publishes
local bodies for ordinary functions, specialized instances, adapters and
shared generic bodies of the admitted library. A lookup uses the full
instance key and compares the original inputs. Keep logical arguments,
indexed types, open parameters and existential packages local. Their
term IDs or binders can depend on the client. A sibling
can reuse a body only in the same store lineage, with an unchanged library
prefix, target, specialization policy, runtime type and implementation
tables and library static storage. A target may append its own statics.
Every named data import of a shared root must resolve within the frozen
prefix, including strings whose lengths are embedded in the local IR.
Extending the library with function declarations
is safe only for bodies whose signature reads all resolved inside the
library and when no extension defines a bodyless library function.
Imports, relocation and verification still belong to each linked program.
An edit replaces a shared entry privately so earlier readers keep their IR.

Core rebuilds the namespace on each revision. Within one store lineage
and fixed library, the session can fork the admitted logic if the generated
and written inductives, reserved names and full definitions still match.
A runtime signature change alone can retain this result even when it
invalidates all body checks.
A successful live check can retain the erased call graph verdict when the
declaration environment, body membership and all erased bodies match.
This includes erased steps in ordinary body storage. Scalar values and
logical definitions alone cannot add an edge. A changed graph is checked
in full, expanding each requested trait member across implementations and
defaults, then removing leaves through reverse edges. Diagnostics retain
the original order of all remaining callers.

The session can retain other declaration checks when store ancestry,
generated and written declarations,
static initializers and the set of functions with bodies all match.
Admission checks a changed opaque value even when its type and opacity
are unchanged. Clients can then retain their judgments. An explicit
opening exports a separate equation. A changed equation, transparent
body, statement or opacity flag requires fresh declaration and body checks.
Erasure does not consult these equations. After a successful check it can
keep the linked program if the runtime environment, bodies and all newly
filled terms match. A rejected edit publishes neither checks nor IR.

For an unchanged ordered namespace, Core reports the previous signatures
at the positions that changed. Core rechecks declarations and affected
readers. Erasure can retain instances if only ordinary proof terms in
requirements or guarantees changed. It compares the binders, modes,
logical results, permission rows (including lifetime operations), calling
convention and all other signature fields exactly. Changed bodies or new
proof solutions still take the usual edit path.

A change confined to the parameters of concrete, non-generic roots
keeps the same root set. Rebuild sharing analysis and require the same
choices for every existing instance. Lower the edited functions and all
instances that read a changed signature. Stage the new bodies and maps
until every relocation passes the usual local patch checks. A failed
attempt leaves the old functions and maps paired for full rediscovery.

Other runtime signature edits force fresh discovery, sharing analysis and
linking. Live lowering records the signature positions each instance reads,
including erased calls and primitives that leave no callee slot. An edit
can replace that list even if the IR stays identical. Keep a local body
only when its full instance input, own declaration, signature reads, body
and forced specialization still agree. These positions never leave the
session. One-shot lowering skips read recording.

Batch and live lowering use one name index for signatures and bodies.
Its rows own only positions. Lookups compare the full name against the
current signature. A live body edit can retain the index when Core reused
declaration checks, which confirms both signature order and which
functions have bodies. The body order is independent. Validate the name
at a requested body position, even after a no-op revision. The first
mismatch rebuilds the index once for all workers. Only a successful link
or patch publishes the repaired index.

A no-op retains the linked program. In sharing profiles each generic declaration
records whether it requires specialization or depends on the availability
of shared callees. A Closed type parameter, a missing body or an unavailable
member table forces specialization. A body edit refreshes only the edited
declarations' constraints. When an edge changes, walk reverse edges to the
affected callers. Clear their decisions, then propagate concrete requirements
and constraints from unaffected callees. A cycle can lose its last reason to
specialize without revisiting unrelated components. Fully specialized builds skip that analysis. Changing the
ordered namespace, type environment, store ancestry, target or profile prevents reuse
of local instances. Within one profile a change in forced specialization
invalidates only definitions entering or leaving the forced set, including
dependent callers. If any have live instances, rediscover their imports
and keep unrelated local bodies. Otherwise ordinary patching still works.
The threshold decision depends on the instance's own definition.

For a compatible edit, an index maps each changed definition to its
previous instances, including adapters and shared bodies. Lower them on
the usual workers. If every ordered list of types, callees, data and
witness requests still matches, discovery would assign the same numbers.
Apply the saved relocations only to changed functions. A proof edit that
produces identical local IR can keep the linked image. `linked_instances`
counts the functions relocated, independently of how many were lowered.
For a successful local patch, `Revision::patch_since` supplies
the ordered function and scalar initializer slots to a consumer holding
a weak reference to the exact previous IR. A copied or unrelated
base, or a full relink, gives no such list. An empty function list means
that the functions survived unchanged. The patch owns the function rows
displaced by relocation for the lifetime of the revision. This lets the
verifier check old signatures even after the old arena has been released.

On a full signature relink, if a consumer holds a weak reference, move
the prior image into the returned revision for
comparison through `relinked_since`. The reference must identify that
exact input. This provides no change list. Only the new image enters the
session, so retaining successive revisions cannot form a history chain.

During signature rediscovery, for a retained local body,
a worker copies its previously linked instructions. The collector rebuilds
the relocation maps and compares every function, data and type slot. A
type slot must also have the same type table entry because constructors
use the struct or enum index stored there. On a mismatch, relocate the
local body again. Publish fresh discovery prefixes either way. A failed
speculative patch can leave the old local and linked instructions out
of sync, so rediscovery after a patch always relocates from local bodies.

The batch collector reserves source statics and roots before discovery.
Keep the instance and type indices and record their sizes immediately
before each body. A previously discovered instance, including one
registered by a witness table, already has a fixed slot. A later caller
can add, remove or reorder references to that slot. Only the first
request chooses the full lowering input. References to source statics
can change independently of table discovery.

Every other type and callee import must keep its exact input and order.
Table requests must match. Apply the new relocations even when local
instructions are identical. Adding a first caller or moving the first use
of a type requires a full relink. During rediscovery, look up each request
in the retained index as it arrives. An instance with exactly matching
inputs can supply its current local body. If speculative lowering failed,
discard that attempt and run the ordinary collector. This preserves diagnostic order and avoids
reporting failures in instances no longer required. A new image always
requires interface verification.

An initializer edit to an immutable scalar with the same name, type and
position causes a fresh check of its readers. Proof search has the
admitted logic and records any initializer it consults through
`SearchContext::static_decl`. Workers share an immutable name index.
The checker records positions only within the matched declaration
environment. A rename, insertion or reorder discards those positions.
A proof unrelated to a scalar value edit stays reusable.
Unchanged bodies with identical filled terms can retain their lowering.
If only scalar data changed, look up the changed source positions in the
sorted relocation list and refresh only their linked slots,
including any unused declarations. The existing function arena can stay
in place when there is no other owner. Pinned readers keep their old
revision, and the new data still requires interface verification.
A change to string storage can affect the length in a function and therefore
still invalidates the environment.

A rejected check leaves the last successful pair intact. If erasure fails
after checking advances, discard the old IR before the next edit.

This opt-in path retains local and linked bodies plus relocation maps.
Relocation borrows the local type, callee, data and witness tables. Live
workers copy only the function for patching. One-shot workers move both
the function and its tables to the collector. A one-shot CLI invocation
fills fresh holes against the selected library and uses the ordinary collector.

A caller that needs to report warnings or inspect checked signatures before
lowering can use `check_and_fill` followed by `PendingRevision::erase`.
A failed check preserves the previous revision. Dropping a successful
admission before erasing it discards the previous IR because the next body
delta will be relative to the newly admitted program. The ordinary
`update_and_fill` entry performs both operations together.

### Retaining unsigned facts

[Order projection](src/chapter13/body/orders.rs) reads the already checked
Core terms before proof bindings disappear. It recognizes unsigned integer
projections, representable literals, natural order (including successor on
the left), natural equality and bounded conjunctions. A fact becomes an
`Order` statement at function entry, at the local proof binding, or on
each arrival at a join, loop or loop exit. It has no executable effect.
Reference erasure, which development builds use, omits every such fact, so
editing a predicate does not relink the functions that only rely on it.
All other planning policies retain them.
A listed variable describes the arriving place. An ordinary input name
describes its entry snapshot. For a later use of that snapshot we discard
the annotation if the input could be overwritten or its address exposed
anywhere in the body. Generic bodies, foreign interfaces, borrowed inputs,
unsupported terms and mismatched widths get no such fact.

The Lean erasure comparison removes only these annotations from block
lists. It checks executable structure, leaving the preservation of the
annotations to [separate tests](../testkit/tests/backends.rs). A direct
runtime IR producer must establish each annotation at its exact site.

### Planning before erasure

`Erasure::new` uses reference erasure. A caller can select
`with_planning(Planning::Full)` before issuing requests. The driver does
so for release builds, including executable entries and projected tests.
The existing live revision API keeps the reference policy. Plans belong
to one checked revision and are never shared across revisions.

The [planner](src/chapter13/body/plan.rs) borrows the original Core
statement and consumes its decision immediately, before building the
corresponding instruction or traversing a discarded arm. A local ID
identifies a slot already allocated for a binder. No second body or set
of logical terms is built. All declarations are still checked, including
code whose execution the plan rules out. The ordinary eraser and the
planner share the same signature read tracking.

**Invariant.** Planning must never invoke proof search, elaborate terms,
synthesize evidence, or recheck a rewritten Core program. It has only
the immutable checked store. If an operation cannot be justified from a
recognized fact, retain the original computation. The only order
deductions are bounded [integer rules](src/relations.rs) shared with the
runtime fallback. No normalization, saturation or loop fixpoint is needed.

The cumulative policies expose these boundaries for differential tests.

* Facts emits `Order` statements and leaves the computation unchanged.
* Guards uses projected needs and local copies to decide comparisons.
* Semantic adds proof bindings, listed arrival facts, arm-local comparisons,
  exact unsigned arithmetic, bounded call results and branches where every
  discarded arm immediately supplies a checked proof of False. A body scan
  allows entry relations to survive backedges only when inputs are stable.
  Otherwise each arrival starts with its listed proofs alone.
* Compact keeps local facts in the planner and suppresses their runtime
  annotations. Relations on parameter slots still reach the LLVM exporter.
* Full replaces quotient and remainder of a normalized unsigned coordinate
  and forwards adjacent accesses to the same element of a private fixed
  array. Both the root and index must match. A replace still executes.
  Unknown calls and aliases invalidate the remembered element.
  Unsigned order facts survive widening, checked exact conversion, or a
  narrowing whose input already fits. If the value is below 2^k, its
  low k bits equal the original value and a right shift by k yields zero.
  The shift count must fit the operation, including for wrapping shifts.
  [PlanningBounds.lean](../../../lean/PlanningBounds.lean) checks these
  arithmetic identities separately from the implementation.

The planner handles concrete internal functions. Generic bodies, explicit
foreign interfaces and unrecognized logical shapes keep the existing path.
The Lean comparison checks reference erasure. The optimization rules are
tested separately in [backends.rs](../testkit/tests/backends.rs).
