# RFC 0007: Proof-capable generic declarations

- **Status:** accepted
- **Issue:** issues/core-generics-choices.md
- **Supersedes:** none

## Summary

Reconcile PR #44 with the owner's accepted G1-G11 and G7a decisions in
[core-generics-choices](../../issues/core-generics-choices.md). The owner
requested recording these decisions and their full-pipeline implementation.
This revision replaces the unaccepted RFC 0001 draft on that PR; 0007 avoids
the competing 0001 and 0006 proposals. It does not supersede RFC 0002 or
adopt the Try protocol. The common associated Discard rule moves out of its
proposed chapter under the separately accepted G6.

The owner accepted and requested recording G1-G11 and G7a; fresh
adversarial review of this reconciliation is complete. Acceptance covers
those decisions and the subsequent G8 size-change choice recorded below.

This design PR contains no compiler or Lean implementation. Its litmus
outcomes are paper requirements; syntax checks do not execute them. The
[reconciliation task](../../issues/core-generics-reconciliation.md) remains
open. Const generics and derive generation remain specified later build
follow-ups; runtime-only generics do not satisfy this milestone.

## Motivation

```proverb
fn twice<T: Copy>(x: T) -> (T, T) { (x, x) }
trait Source { type Item: ?Discard; fn get(&self) -> Item; }
trait Family<A> { type Out; fn make(a: A) -> Out; }
// Explicitly select an application, not a desired associated result:
// <S as Family<u32>>::Out
// <S as Family<u32>>::make(7u32)
```

A generic `max<T: Ord>` promising that its result is at least both inputs
must use checked comparison contracts and ordering laws. Executing the
comparison with an unchecked promise is not this feature. Generic libraries
need checked logical members and defaults along with ordinary values.

The AI-agent priorities in AGENTS favor fast runtime, fast compilation and
strong signature guarantees. Explicit qualifications and matching signatures
are acceptable boilerplate. Development dictionaries avoid repeatedly
compiling bodies; release specialization preserves the runtime strategy.

## Design

| Decision | Reconciled behavior |
|---|---|
| G1, G10 | Source functions, structs/enums, traits and associated types with checked logic, contracts, laws and defaults, through both profiles and both backends |
| G2 | Exact trait/implementation signatures after substitution and renaming, including modes, bounds, needs and gives; concrete calls see the trait contract |
| G3 | Development dictionaries; release specialization; common meaning and ABI |
| G4 | Conservative static rejection of type-growing recursive cycles including indirect dispatch, trait and member-owned arguments |
| G5 | Copy follows declared evidence, never the set of concrete callers |
| G6 | Associated types default Discard; ?Discard permits linear choices; Copy follows a bound or known equality |
| G7, G7a | Independent frontend/core structural coherence; logical indices, bounds and associated outputs do not distinguish overlapping heads |
| G8 | Combined static bound/normalization termination with unchanged arguments allowed; the fixed-u32 wrapper passes |
| G9 | Explicit validated runtime-primitive identity, retained across aliases, both compilation strategies and backends |
| G11 | Rust-style full trait qualification for types and calls; short forms only when unambiguous |

### Contracts and logical checking

A method returning seven can implement a trait promising `r < 10` only
with that declared postcondition (up to renaming). A separately named
ordinary method may promise `r === 7`. No source contract adapter reconciles
a differing implementation signature. Runtime layout/calling-convention
adapters are a distinct concern and remain possible.

Defaults are checked once with Self abstract. An implementation that
supplies an override is checked against the same signature. Law definitions
and generic logical helpers obey existing logical totality: a law cannot
assume itself already proved through a generic helper that dispatches back
to it. Checked structural/measure recursion retains `logic.fn.total`.
Neither finite specialization nor bound-resolution termination proves this
logical obligation.

### Coherence and identity

Structural selection ignores logical indices but application checks them.
`Allocator<a> for Arena<a>` does not establish `Allocator<b>` for Arena<a>
without the accepted index-equality evidence. Different ordinary arguments
can distinguish implementations even if layouts coincide. A qualifier cannot
make conflicting logical-only implementations legal. Trait methods retain
their full application identity even in the type's own module; G11 refines
the old own-method clash wording while preserving duplicate ordinary-method
rejection and ambiguous short-call rejection.

Associated identity includes receiver, trait ordinary/logical arguments and
member logical arguments. Known equal outputs may compare equal; distinct
applications are not assumed unequal. Existing `logic.rewrite`,
`logic.rewrite.compare` and `perm.index-eq` govern equality; this revision
withdraws the old draft's unvalidated syntactic-only interpretation.

Both compilation strategies retain repeated-index relationships, constants,
and ties to declaration-owned logical arguments, plus the evidence under
which a use checked. Proof terms do not become runtime instance identity.
An assumption used at one call cannot become an unconditional equality in
a generalized body. Sharing executable code after erasure is separate.

### Termination boundary

The old draft required each argument to decrease, wrongly rejecting
`impl<T: ConvertTo<u32>> ConvertTo<u32> for Wrap<T>`. The accepted rule permits
unchanged arguments but requires well-founded progress around complete
cycles of bounds and normalization. `ConvertTo` is illustrative, not a new
standard trait. Logical indices are not used to select implementations.

The additional material boundary is decided in
[generic-termination-criterion](../../issues/generic-termination-criterion.md).
Size-change analysis admits receiver descent even with growth in another
argument, provided every infinite dependency path has a thread with
infinitely many strict decreases. An unknown projection supplies no relation
without a justified bound; reject when the remaining analysis cannot prove
termination. The independent model must validate the analysis.
This is distinct from the already accepted G4 policy and its unscheduled
future relaxation. No fixed depth limit substitutes for validation.

### Runtime bindings and function addresses

Runtime primitive metadata is checked against the operation's already
authorized signature and contract. An ordinary function called alloc stays
ordinary. Explicitly trusted assumptions without a primitive binding remain
assumptions under accepted E8; this is not the withdrawn std-only admission
table. New metadata cannot authorize arbitrary trusted runtime code.

Existing function-address eligibility is retained: all generic arguments
supplied, no needs/gives, owned result and one pointer. Development code may
need a concrete typed entry adapter that supplies fixed dictionaries. It
may not attach an environment and change the value to a closure pair.

## Rules

| Rule | Examples |
|---|---|
| `types.param.copy` | `litmus/types-param/copy-param-used-twice.accept.prvb`, `litmus/types-param/param-used-twice.reject.prvb` |
| `core.check.generic` | `litmus/gen-param/checked-once.accept.prvb`, `litmus/gen-param/field-of-parameter.reject.prvb`, `litmus-packages/generic-core/associated-copy.accept.json`, `litmus-packages/generic-core/associated-copy-missing.reject.json` |
| `core.check.instance` | `litmus/gen-instance/generic-struct.accept.prvb`, `litmus/gen-instance/two-keys-one-instance.accept.prvb`, `litmus/gen-instance/unequal-keys-miss-bound.reject.prvb`, `litmus/gen-instance/same-key-meets-bound.accept.prvb`, `litmus/gen-instance/argument-not-copy.reject.prvb`, `litmus/gen-instance/index-tied-to-logical-parameter.accept.prvb` |
| `core.check.impl` | `litmus/gen-impl/overlapping.reject.prvb`, `litmus/gen-impl/two-types.accept.prvb`, `litmus/gen-impl/identity-differs.reject.prvb`, `litmus/gen-impl/identity-matches.accept.prvb`, `litmus-packages/generic-core/signature-strengthened.reject.json`, `litmus-packages/generic-core/signature-renamed.accept.json`, `litmus-packages/generic-core/bounds-do-not-separate.reject.json`, `litmus-packages/generic-core/logical-only-overlap.reject.json` |
| `core.ty.assoc` | `litmus/gen-assoc/abstract-in-generic.reject.prvb`, `litmus/gen-assoc/one-type-two-arguments.accept.prvb`, `litmus/gen-assoc/known-at-the-instance.accept.prvb`, `litmus/gen-assoc/two-bounds-two-types.reject.prvb`, `litmus-packages/generic-core/qualified.accept.json`, `litmus-packages/generic-core/qualified-wrong-result.reject.json` |
| `gen.assoc.copy` | `litmus-packages/generic-core/associated-equality-copy.accept.json`, `litmus-packages/generic-core/associated-copy.accept.json`, `litmus-packages/generic-core/associated-copy-missing.reject.json` |
| `gen.member.qualified` | `litmus-packages/generic-core/qualified.accept.json`, `litmus-packages/generic-core/qualified-wrong-result.reject.json` |
| `gen.recursion` | `litmus/gen-recursion/member-argument-grows.reject.prvb`, `litmus/gen-recursion/same-argument.accept.prvb`, `litmus/gen-recursion/growing-argument.reject.prvb`, `litmus/gen-recursion/member-argument-same.accept.prvb`, `litmus/gen-recursion/interface-argument-same.accept.prvb`, `litmus/gen-recursion/interface-argument-grows.reject.prvb` |
| `core.check.impl.founded` | `litmus/gen-assoc/definitions-name-each-other.reject.prvb`, `litmus/gen-assoc/known-at-the-instance.accept.prvb`, `litmus/gen-assoc/definition-names-itself.reject.prvb`, `litmus-packages/generic-core/wrapper-fixed-argument.accept.json`, `litmus-packages/generic-core/wrapper-growing-destination.accept.json` |
| `core.check.generic-logic` | `litmus-packages/generic-core/law-default.accept.json`, `litmus-packages/generic-core/law-circular-helper.reject.json` |
| `elab.generic.identity` | `litmus/gen-instance/two-keys-one-instance.accept.prvb`, `litmus/gen-instance/unequal-keys-miss-bound.reject.prvb`, `litmus/gen-instance/same-key-meets-bound.accept.prvb`, `litmus/gen-instance/index-tied-to-logical-parameter.accept.prvb` |
| `elab.dictionary` | `litmus-packages/generic-core/fn-address.accept.json`, `litmus-packages/generic-core/ordinary-alloc.accept.json`, `litmus-packages/generic-core/fn-address-contract.reject.json` |
| `elab.specialize` | `litmus/gen-instance/two-keys-one-instance.accept.prvb`, `litmus/gen-instance/same-key-meets-bound.accept.prvb`, `litmus/gen-instance/index-tied-to-logical-parameter.accept.prvb`, `litmus-packages/generic-core/fn-address.accept.json`, `litmus-packages/generic-core/ordinary-alloc.accept.json`, `litmus-packages/generic-core/fn-address-contract.reject.json` |
| `core.check.intrinsic` | `litmus-packages/generic-core/ordinary-alloc.accept.json` |
| `gen.assoc` | `litmus-packages/generic-core/qualified.accept.json`, `litmus-packages/generic-core/qualified-wrong-result.reject.json` |
| `mod.method.clash` | `litmus-packages/generic-core/qualified.accept.json`, `litmus/mod-method/method-clash.reject.prvb` |
| `gen.trait.contract` | `litmus-packages/generic-core/signature-strengthened.reject.json`, `litmus-packages/generic-core/signature-renamed.accept.json` |
| `gen.impl.coherence` | `litmus/gen-impl/two-types.accept.prvb`, `litmus/gen-impl/overlapping.reject.prvb`, `litmus-packages/generic-core/bounds-do-not-separate.reject.json`, `litmus-packages/generic-core/logical-only-overlap.reject.json` |
| `gen.assoc.discard` | `litmus/gen-assoc/linear-item-declared.accept.prvb`, `litmus/gen-assoc/linear-item-undeclared.reject.prvb`, `litmus-packages/generic-core/associated-abandon.reject.json` |
| `core.syntax.types` | `litmus-packages/generic-core/qualified-wrong-result.reject.json`, `litmus-packages/generic-core/qualified.accept.json` |
| `core.check.trait` | `litmus/gen-impl/two-types.accept.prvb`, `litmus/gen-impl/identity-differs.reject.prvb`, `litmus-packages/generic-core/law-default.accept.json`, `litmus-packages/generic-core/signature-renamed.accept.json`, `litmus-packages/generic-core/law-circular-helper.reject.json` |

The intrinsic metadata rejection side is a core-format validation case for
the model/build PR: no new surface attribute syntax is selected here. Test
invalid tags, signatures/contracts and distinct memory/reference layouts.
The ordinary alloc case covers the source-side name boundary. Direct core
cases must also exercise distinct named opaque constants (including known
inequality) in overlapping heads: the paper logical-parameter overlap case
alone does not distinguish structural overlap from index-aware overlap. Compilation
strategy rules require cross-profile execution tests, not different source
verdicts. The build task also requires explicit equality-transport cases,
mutual cycles with argument permutation/growth-reset, checked generic max,
and unsupported-comparison reporting; this paper corpus alone is incomplete.

## Interactions

| Area | Effect |
|---|---|
| Types and traits | Exact signatures, abstract evidence, full associated identity, independent coherence |
| Contracts, logic and proofs | Checked laws/defaults; no circular proof or contract-refinement adapter |
| Ownership and permissions | Copy/Discard evidence, linear values accounted for, index equalities retained; no runtime ownership counters |
| Erasure and runtime behavior | Dictionary development and specialized release; no runtime ghost identity |
| Modules, compilation and caching | Preserve original declarations through aliases and visibility; cache validated environments, not unchecked selection |
| C interoperability | Existing export/address rules and common ABI; distinct layouts must lower correctly; no new Rust backend |
| Diagnostics | Source heads, bounds or cycle paths explain rejection; planned codes identify unimplemented checks |
| Trust model and Lean model | No new trust; independent checking, model-first work and preservation obligations remain |

## Alternatives

Always specializing development builds loses the accepted compilation-speed
policy. Contract refinement and generated source-contract adapters lose G2's
simple signature guarantee. Index-sensitive overlap and bound-based selection
lose the accepted structural policy. Requiring every argument to shrink
rejects ordinary fixed-destination wrappers. Depth limits provide neither the
chosen language boundary nor a termination argument.

## Prior art

Rust uses qualified paths such as `<Type as Trait>::Assoc` and bounds to
make operations available in generic bodies. Proverb retains its own law,
permission, class and development-dictionary semantics; Rust is spelling
and usability precedent, not authority for those choices.

## Unresolved questions

The material acceptance boundary identified in
[generic-termination-criterion](../../issues/generic-termination-criterion.md)
is settled by the owner's size-change choice. G1-G11/G7a remain closed.
The type-argument rule follows existing kinds and positions; it does not
retain the draft's unsupported blanket ban on permission arguments.

Implement the accepted parts model first, with independent Lean frontend
references and Rust checks, then elaboration, both strategies, erasure,
runtime IR, C and Cranelift. Check source-to-execution on both profiles and
backends, generic memory layouts, indexed function addresses and proved max.
Weaken rejection checks to demonstrate that tests detect them. Compare
compiler stages and report omitted rules explicitly. Measure changed stages
against the base on the same host; necessary slowdown is authorized but
must be measured. Rechecking/differential agreement is not a preservation
proof. Keep reconciliation open until the complete contract is met.

PR #46/RFC 0003 and #50 own the accepted assurance/contract machinery;
integrate their accepted work without duplicating it. PR #35 follows this
milestone; retain E8 trust marking and E9 mutable using without its obsolete
per-type bridge. Scope::Needs, organization/testing proposals and Try remain
outside this acceptance. Neither a merged proposal nor an open build grants
acceptance to its remaining questions.
