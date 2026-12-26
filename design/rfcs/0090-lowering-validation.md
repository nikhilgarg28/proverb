# RFC 0090: Validate generic dispatch during specialization and lowering

- **Status:** draft
- **Issue:** issues/lowering-validation.md
- **Supersedes:** none

## Summary

Let specialization choose how to implement a checked call. Require the
compiler to check the selected entry and the evidence actually passed to
it before that choice can reach a backend. Use a restricted set of
constructors so most choices need no separate certificate. The check is
mandatory in every build profile and costs nothing at runtime.

Acceptance would add one compiler obligation under `gen.compile`,
`elab.dictionary` and `elab.specialize`. It changes no source verdict,
profile policy, proof visibility, coherence rule or ABI. The existing
trust obligations remain in force. This PR specifies a validator. It
does not implement one.

## Motivation

```
trait Read<A> { fn read(&self) -> u32; }
impl Read<u32> for bool { fn read(&self) -> u32 { 11 } }
impl Read<u64> for bool { fn read(&self) -> u32 { 29 } }

fn second<T: Read<u64>>(t: &T) -> u32 { t.read() }
fn forward<T: Read<u32> + Read<u64>>(t: &T) -> u32 { second(&t) }
fn main() -> u32 { let b = true; forward(&b) }
```

The interesting call is `second(&t)`. It never names a member. It still
chooses the table from which `second` will call `read`. Both tables can
have identical layouts and both integer arguments model as `Nat`.
Checking only method invocations, function signatures or pointer types
misses the mistake. Even unanimous backend results can be wrong when
every backend consumes the same lowered operation.

The bug fixed in [#325](https://github.com/nikhilgarg28/proverb/pull/325)
motivates a more general test. With the fix in place, deliberately substitute
the first table for the second while retaining the correct annotation.
The compiler should stop before producing an object file.

## Design

### Give the optimizer a small choice

A search algorithm may propose a plan. A fixed policy is equally valid.
For example, given a closed call the policy may choose a specialized
body or an adapter to a shared body where the compilation rules allow
either. It need never justify profitability or report failed attempts.
The builder checks strategy eligibility first. Preserve the specialization
of generic function addresses in development builds
([D56](../decisions/unfold-generated-open-fn-pointers-specialise.md)),
the static tables and records, closed parameters and shared openings of
`gen.any.compile`, and the primitive binding of `core.check.intrinsic`.
No new strategy is authorized here.

Keep the source traversal trusted. It visits each runtime use in checked
Core, creates the required positions for that use, and owns their order.
The planner cannot choose the source site, skip a position, introduce
another call, or decide which proof can be erased. For generated code,
the checked declaration and the selected template determine the positions
of an adapter, thunk, record or table. A trusted builder consumes each
position exactly once. A body can be sealed only at the end of that
traversal. This restriction avoids a second control-flow analysis.

### Compare the choice with an independent requirement

Core admission supplies stable identities for checked applications. An
identity is meaningful within its admitted environment. The checker
projects the runtime part of the following information, as needed.

- The declaration, receiver, full trait application, selected member and
  the member's type arguments.
- For a bound, its owner, formal application and checked projection path.
- For a concrete implementation, its declaration, substitution and ordered
  child requirements, including any selected default.

Logical constraints have already been discharged. Preserve distinctions
required by `elab.generic.identity` until then. Use checked normalization
and ordinary type identity for dispatch. Two paths may coincide only
when they reach the same runtime application with the same evidence.
Neither a fresh implementation search nor a second call to the planner's
slot lookup may establish the expected answer.

[RFC 0089](https://github.com/nikhilgarg28/proverb/pull/318) is the
preferred source of these facts. Its description of one dictionary per
trait must distinguish applications of the same trait to different
ordinary arguments, as #325 does. Path independence applies **within**
an application. Enforcement depends on Core supplying this information.
Until then, tests can exercise the model. Guessing missing evidence from
erased types would defeat the check.

### Validate the operation that will be emitted

The certificate for a choice is normally the operand itself. For example,
at the call in `forward` the builder knows the formal input positions
from the checked signature. It looks up the proposed argument by its
actual input position in a vector established at function entry.

```
required = checked requirement of second at T := forward.T
           = Read<u64> for forward.T

input 0  = Read<u32> for forward.T
input 1  = Read<u64> for forward.T

pass input 0    reject, even if a label says Read<u64>
pass input 1    emit a read of that exact input
```

Each permitted constructor both checks and emits. Its private result
owns the symbolic operation. The planner has no raw write path into the
sealed result. When an operand alone is insufficient, carry a local
reference to an already checked source, such as a parent table and
entry index. No general proof language, global event log or persistent
certificate format is required.

| Operation | Local check |
|---|---|
| Call any generic function | Check the destination declaration, ordered substitution, permitted strategy and calling convention even when it takes zero dictionaries. |
| Bind a shared input | Read the declaration's ordered formal applications. Compare each caller operand with the corresponding instantiated requirement. |
| Use or forward a table | Check its origin and the member or projection position against the checked declaration. Construct the load from that operand and index. |
| Call a concrete member | Compare the selected declaration and full instance, including member arguments and child bindings, with the checked selection. |
| Build a table, thunk or adapter | Check every required entry and forwarding position using the same operations. Check the destination's calling shape, arity and ordered argument modes. |
| Take a function address or link a reference | Require the checked entry or its authorized adapter. Bind the symbolic reference to exactly that definition with the required signature. |

For example, `T: Read<A> + Read<B>` has two formal positions. A caller
with `A = B = u32` may pass one table twice. Collapsing the positions
in the shared body would break a later caller with distinct arguments.
For a supertrait diamond, coalesce equal applications when constructing
the formal list. Keep distinct arguments even if the paths have the
same final trait name.

Runtime evidence operands are immutable within this interface. The
builder introduces them only as checked inputs, concrete tables, checked
projections or bound adapter arguments. An arbitrary pointer, a cast
with an asserted origin or an opaque merge of different origins cannot
enter it. Where an existing representation uses raw pointers, perform
the check at the last symbolic operation and let trusted code materialize
the pointer. When building a trait value, check each static record and table
against its witness. When opening one, create a fresh origin for the
actual package occurrence and binder position. Extract the payload,
record and tables together. Keep them tied to that origin, including
during cleanup. Even two packages of identical public type cannot
exchange their records or tables.

Calls through ordinary runtime function pointers retain the
existing indirect-call rules. Check generic address formation, without
attempting to predict the value of a mutable function pointer.

### Link and reuse

Chapter 13 lowering already uses body-local callee and data references
in `erase/src/chapter13/body.rs`. Check those references before sealing
a local body. The linker owns the binding from each local reference to
a concrete definition, including each table initializer. Compare the
actual destination identity before installing its dense index.
Each definition carries the identity of the checked body the builder
traversed or the template and bindings it used. Derive this identity
inside the builder. Compare it with the requested instance even for
roots, exports and address-taken entries. A mutable label on an
unrelated body cannot authorize a binding.

Recursive calls refer to declared signatures. Check each reachable definition once
and require all references to resolve before publishing the unit.
Recursion in the call graph never requires recursive proof search.

A live entry can carry validation with the immutable body and its exact
dependencies. These include the checked body and signature, substitutions,
evidence and member order, selected plan, target and ABI assumptions,
and the validator version. Reuse requires unchanged dependencies in the
same trusted environment. A changed relocation must be checked again
even when the local body survives. An instance name, digest alone or
deserialized success bit cannot grant admission. A persisted candidate
must reenter the checked constructors or be regenerated. Already
published object caches remain subject to the existing artifact trust
and invalidation rules.

Any transformation that changes dispatch before publication must use
the constructors again. Arbitrary inlining, call elimination, pointer
rewrites and whole-body equivalence checking lie outside the proposed
interface. Later backend transformations remain trusted.

### Cost and failure

Use dense local references to interned, structurally compared identities.
A hash is an accelerator. Equality requires exact identity. Project
checked evidence once per distinct substitution and share common
subgraphs. Check child references locally after validating their nodes.
For example, validate a supertrait step once per distinct parent and
edge. Memoize the resulting application and share its path.
Require finite checked derivations for evidence. A cycle of evidence
references cannot justify itself by the rule for recursive functions.
Do not expand proof terms, enumerate paths through a diamond, walk the
call graph per call or search for an alternative implementation.

For a changed unit let E count distinct instantiated evidence nodes **and
edges**, S the required positions including forwarded operands, and R
the relocations being bound. Target O(E + S + R) additional work after
interning, including building the slot vectors. Account separately for
normalization and interning, including the size of new types. A single
indexed slot comparison is constant time. A call with k dictionaries
takes at least k checks. No claim of constant time per program follows.
Retain only shared identities and dependencies needed for reuse. Discard
temporary position state when the body is sealed.

An invalid choice, missing evidence, stale binding or unsupported route
fails compilation before publication. Report a compiler defect at the
original call where possible, with the required and supplied application.
Never ask the author for another source proof. Ordinary cache misses
rebuild normally. A failed check cannot be silently retried under a
different policy.

## Rules

| Rule | Examples |
|---|---|
| `lowering.dispatch` | `litmus/lowering-validation/direct.accept.prvb`, `litmus/lowering-validation/forward.accept.prvb`, `litmus/lowering-validation/substitute.accept.prvb` |

The three programs returned 51, 29 and 84 respectively on C, Cranelift
and LLVM in both profiles with the compiler from #325. Exchanging the
first pair of actual type arguments in the last example changed its
result to 102 on C in both profiles. These runs exercise today's
dispatch. The rejection cases below are requirements for a future build.

The [proposed chapter](../../spec/90-proposed-lowering-validation.md)
pairs valid and invalid lowerings of the same accepted source. A source
rejection would test the wrong stage. The expected coverage warning
for a missing rejected source example is intentional.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Preserve ordinary type and declaration identities through dispatch selection. No implementation overrides another. |
| Contracts, logic and proofs | Consume admitted evidence. No new axiom, unfolding, proof search or visibility. A wrong Core witness is outside this guarantee. |
| Ownership and permissions | Check which drop entry is requested. The order and number of drops and preservation of permissions remain separate obligations. |
| Erasure and runtime behavior | Validate selection through the symbolic link. The value arguments, effects and correctness of emitted pointer arithmetic remain trusted. No extra runtime field or branch. |
| Modules, compilation and caching | Validate changed bodies locally and rebind references on a changed link. No serialized verdict. |
| C interoperability | Preserve existing public ABI and function pointer shape. Foreign code and physical ABI lowering remain trusted. |
| Diagnostics | Classify a disagreement after admission as a compiler failure. Source errors keep their current codes. |
| Trust model and Lean model | Keep `trusted.erasure`, `trusted.backend` and `assumed.target`. The builder and evidence projection are trusted until justified. |

## Alternatives

- Keep the #325 fix and differential tests alone. Cheap, but a common
  lowering bug can make every backend agree on one incorrect value.
- Check only the optimizer's plan. A correct plan followed by a swapped
  load or relocation still fails the motivating example.
- Validate arbitrary final IR. This allows more aggressive optimizations
  but requires reasoning about aliasing, memory, control flow and effects.
- Prove the whole specializer correct. This would cover more properties
  while making changes to heuristics part of the proof maintenance burden.

## Prior art

[Pnueli, Siegel and Singerman, Translation Validation](https://doi.org/10.1007/BFb0054170)
check individual translations. [CompCert's register allocation validator](https://compcert.org/doc/html/compcert.backend.Allocproof.html)
illustrates separating an allocation algorithm from a correctness argument
for a checked result. This proposal restricts the choices to generic
dispatch operations and uses the builder to establish their correspondence
to Core sites.

## Unresolved questions

[D1–D3](../../issues/lowering-validation.md) block acceptance. The
recommendation is to limit the first theorem to dispatch, use checked
constructors and require them in all profiles. Wider validation of layout,
value flow, ownership or optimization needs a separate decision.

### Implementation and verification after acceptance

1. Model the constructors in Lean first. Prove that, given admitted
   evidence, faithful traversal and well-formed incoming bindings, each
   accepted operation denotes the required member or forwards the required
   evidence under every satisfying substitution. Prove the link step
   preserves those identities. This is a local theorem, with no claim
   about whole-program equivalence or the Rust implementation.
2. Expose checked evidence, integrate the Rust constructors and audit
   every route into executable and reusable IR. Cover direct calls,
   adapters, default and generic members, projections, drops, packages,
   addresses and live reuse before enabling mandatory enforcement.
3. Mutate a single choice at a time. Swap equal-layout tables, forge a
   correct label on a wrong operand, change a child, omit a position,
   swap two same-signature generic bodies with no bounds, substitute a
   different default, exchange records between two trait values with
   identical public types, redirect a relocation and replay a
   body after changing a bound. Each must fail at its first invalid
   boundary. Reverse declaration order consistently, share a diamond,
   use equal actual arguments and compile a recursive call as controls.
4. Run both profiles and all backends against independent expected
   values. Measure cold builds, unchanged rebuilds, one changed callee,
   long chains and wide diamonds. Report added instructions, peak memory
   and counts of nodes, positions and bindings. Doubling repeated uses
   must not rebuild their evidence. Unchanged bodies must incur no new
   local checks. Include projection and interning in total timings.
