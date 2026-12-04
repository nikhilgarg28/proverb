# Choices for generic declarations in the implemented core

- **Kind:** decision
- **Status:** closed
- **Closed by:** owner decisions G1-G11 and G7a recorded on 2026-12-02; specification and implementation reconciliation remains open in core-generics-reconciliation.md
- **Rules:** `core.syntax.decls`, `core.check.trait`, `gen.compile`, `elab.dict`, `gen.trait.laws`, `gen.trait.contract`, `gen.trait.default`, `gen.assoc`, `types.class.copy`, `types.class.derive.compiler`, `types.param.discard`, `gen.impl.coherence`, `mod.std.trusted`

## Question

[PR #44's draft RFC](https://github.com/nikhilgarg28/proverb/blob/core-generics-design/design/rfcs/0001-generic-declarations-in-the-core.md)
proposes how the type parameters, traits and implementations that
chapter 13 describes are built in the model and the compiler. This record
tracks its owner decisions and additional boundaries found during the
discussion and audit. Undecided rows remain proposals; their recommendations
are not accepted decisions. The draft's original choices are argued in the
RFC; additional questions are described below.

| # | Question | Options | Recommended |
|---|---|---|---|
| G1 | What is required for the first end-to-end milestone? | B: runtime generics and associated types, plus checked logic members, laws, generic contracts and default bodies needed by ordinary generic libraries; const parameters and derive generation remain explicit follow-ups | Accepted 2026-12-02 |
| G2 | How is an implementation checked against its trait member? See [core-impl-member-signature](core-impl-member-signature.md) | Exact source and core signatures after Self/associated-type substitution and parameter renaming; no automatic contract refinement or generated contract adapters | Accepted 2026-12-02 |
| G3 | How does a generic program run? | Decided: dictionaries in development builds, specialization in release builds; preserve the existing common meaning and ABI requirement | Accepted; reaffirmed 2026-12-02 |
| G4 | What of a program with no finite set of instances? | A: a conservative static rule rejects type-growing recursive cycles in both profiles; investigate possible relaxation separately in [generic-recursion-relaxation](generic-recursion-relaxation.md) | Accepted 2026-12-02 |
| G5 | Does `T: Copy` on a type parameter get an explicit generic checking rule? | A: require a Copy argument and permit repeated by-value use in the generic body; preserve Copy as a compiler-validated class under RFC 0004 | Accepted 2026-12-02 |
| G6 | What are the classes of an associated type that is abstract? | A: as a type parameter, Discard unless declared `type N: ?Discard`, with copying permitted only when Copy is established by a bound or known type equality | Accepted 2026-12-02 |
| G7 | Does the core check that implementations do not overlap? | A: independent checking in both the frontend and core; the core validates the declaration environment rather than trusting frontend selection | Accepted 2026-12-02 |
| G7a | What precisely counts as overlapping implementations, including logical indices? | A: structural overlap of receiver and ordinary trait type arguments, ignoring logical indices and without using different bounds or associated results to distinguish implementations; check bounds and indices when applying the unique candidate | Accepted 2026-12-02 |
| G8 | What of bounds and associated types whose resolution does not end? | B: size-change analysis admits unchanged arguments and receiver descent despite growth elsewhere when complete cycles establish well-founded descent; validate the precise criterion before claiming termination | Accepted 2026-12-02; formal validation and implementation pending |
| G9 | What binds a trusted declaration to what it does at run time? | A: validated intrinsic/declaration metadata preserved through development dictionaries, release specialization, erasure and both backends, replacing spelling-based recognition; retain existing trust authorization and signature/contract checks | Accepted 2026-12-02 |
| G10 | Does completion stop at the core? | Decided: generic source must pass the frontend, elaboration and core checks, then execute through both C and Cranelift; the feature boundary is the accepted G1 milestone | Accepted end-to-end goal; not acceptance of the draft's entire ten-step plan |
| G11 | How does source name a member of a particular trait application? | A: Rust-style explicit qualification, such as `<S as Family<u32>>::Out`, retaining short forms only when unambiguous; the same qualifier applies to trait member calls | Accepted 2026-12-02 |

## Accepted decisions

### G1: proof-capable end-to-end milestone

The owner chose B. The completion requirement includes generic functions,
structs and enums, trait calls and associated types, together with checked
generic contracts, logical trait members, laws and default method bodies
needed by ordinary generic libraries. Both development dictionaries and
release specialization must support this milestone through the G10 pipeline.

A generic identity function or a runtime-only trait call is insufficient.
For example, a generic `max<T: Ord>` promising that its result is at least
each input must be able to use the trait's declared comparison contract and
ordering laws in a checked proof. Logic members and laws are not omitted,
assumed without checking, or replaced with runtime tests to claim completion.
Proofs remain erased under the existing rules.

Const generics and derive generation are separately tracked follow-ups and
are not completion requirements for this milestone. This scopes the build;
it does not remove these features from the specified language. No pending
RFC 0003 contract mechanism, new trusted shortcut or other undecided generic
rule is accepted by choosing this scope.

### G2: exact trait-method signatures at source and core

An implementation method's signature must match its trait member's
signature after substituting `Self` and associated types and allowing
consistent parameter renaming. This includes parameter and result types,
borrowing modes, generic bounds, `needs` and `gives`. The method body is
checked against that contract. Exactness concerns the declaration's
structure after those substitutions, not identical source spelling.

The body may establish stronger facts internally, but the trait method
exposes only the trait's declared contract, including on a concrete type.
A stronger public guarantee or weaker public requirement is expressed by
a separate ordinary method with its own declaration. For example, a trait
method promising `r < 10` may return seven; an ordinary `get_seven` method
may separately promise `r === 7`. The trait implementation does not replace
its declared postcondition with the latter.

This is the owner's stricter alternative to the draft's G2 A and B. Source
elaboration does not accept different implementation contracts by generating
contract-adapter functions, and the core gains no contract-refinement rule
for this purpose. Dictionary calling-convention/layout machinery remains a
separate implementation concern; the decision promises no absence of all
runtime adapters. Existing source examples, std declarations and proposed
RFC text must be audited for mismatches during section reconciliation.

### G3: development dictionaries, release specialization

The owner reaffirmed dictionary-based development builds for fast compilation.
Release builds specialize, preserving the existing `gen.compile` policy and
T1's accepted cross-record. The draft's temporary always-specialize approach
is not accepted. Dictionary passing aims to reduce compilation work; it is
not a promise of faster generated code, and may retain indirect calls and
runtime layout handling in development builds. Proofs and logical indices
remain erased under the existing rules. Dictionary representation and
instance identity remain separate concerns; G4 records the accepted
recursion policy.

### G4: conservative static rejection of type-growing recursion

The owner chose A. A conservative static finite-instantiation rule rejects
type-growing recursive cycles during checking, in both development and
release builds. Ordinary recursion at unchanged type arguments remains
allowed. The analysis must cover indirect recursion and trait-member calls,
including growth in a trait's arguments and a member's own type arguments.

For example, a recursive `nest<T>` calling `nest<Wrap<T>>` would require
`nest<u32>`, `nest<Wrap<u32>>`, `nest<Wrap<Wrap<u32>>>` and so on under full
specialization. Decreasing a runtime counter does not make that family of
instances finite. Such a cycle is rejected even though development
dictionaries might execute it. Rejection is not deferred to an arbitrary
specialization depth limit, and release builds do not gain an automatic
dictionary fallback through this decision.

This accepts the conservative policy, not a claim that the draft's exact
graph criterion is already proved sufficient. Its formal statement must be
validated in the Lean model and covered by direct, indirect and trait-call
examples during reconciliation. Termination of bound resolution and
associated-type normalization is governed separately by G8.

The owner requested a future investigation of relaxing the restriction;
[generic-recursion-relaxation](generic-recursion-relaxation.md) records it
as later work. This may explore more precise analysis of finite instance
families. No relaxation is adopted, and the investigation does not block
the current generic-core milestone.

### G5: Copy bounds govern generic ownership checking

The owner accepted A. A type parameter bounded `T: Copy` may be
instantiated only with a Copy type. In the generic body, that guarantee
permits repeated uses by value. Without a Copy guarantee, a by-value use
moves the value; later uses require reinitialization under the ordinary
ownership rules. The body is checked from its declared guarantees, even
if every current call supplies a Copy type.

For example, `fn twice<T: Copy>(x: T) -> (T, T) { (x, x) }` is allowed,
while the same body with an unbounded `T` is rejected. Instantiating the
latter only at `u32` does not repair its missing guarantee. Development
and release builds enforce the same rule.

Copy is compiler-known because it changes move analysis. Representing it
as a trait would still require compiler awareness; the accepted choice
preserves RFC 0004's compiler-validated class and prohibition on handwritten
class implementations. This decision formalizes how that class guarantee
is used in generic checking. It adds neither a runtime Copy test nor an
implicit Clone call. Performing a copy may still have a runtime cost, and
development dictionaries may supply layout information for that operation.

Rust and independent Lean ownership/type checks must carry and enforce
the bound, with both accepted repeated-use examples and rejected missing-
bound or non-Copy-argument examples. This records the semantics only;
model, compiler, spec and litmus reconciliation remains deferred with the
rest of the section.

### G6: associated-type classes follow declared guarantees

The owner accepted A. An associated type declared `type Item;` requires
Discard, as an ordinary unmarked type parameter does. An implementation
cannot give it a linear type. Declaring `type Item: ?Discard;` permits
linear instantiations, and generic code with only that abstract declaration
must treat its values as linear: consume, return or lawfully transfer them,
without abandoning them, overwriting them or ignoring results containing
them. The marker does not require every implementation to choose a linear
type.

For example, a `Source` trait returning `Option<Item>` must mark its Item
`?Discard` to permit an implementation that yields a `!Discard` Ticket.
Generic callers then have to account for each returned ticket. With an
unmarked Item, generic callers may drop it under the ordinary drop rules,
but the linear-Ticket implementation is rejected.

An abstract associated type is not assumed Copy. Copying is permitted when
the declaration supplies a Copy bound, such as `type Item: Copy;`, or when
known type equality establishes it, such as `Item = u32`. An implementation
must meet those declared bounds. A concrete implementation choosing u32
does not supply extra guarantees to a generic body that knows only the
abstract declaration. This qualifies the draft's unconditional "never
Copy" wording consistently with G5.

The checks apply in both compilation profiles, in Rust and independent
Lean references, without runtime linearity tracking. Existing drop or copy
operations may still perform runtime work. Section reconciliation must
cover accepted linear-associated-type uses, rejected unmarked linear
instantiations, rejected abandonment, and Copy bounds/equalities and their
absence. No implementation or decided example is changed in this record.

RFC 0002's proposed `gen.assoc.discard` overlaps this decision. Its common
associated-type default must be reconciled with G6, without accepting the
separate Try protocol, its Self rules, carrier behavior or cleanup choices.
[try-blocks](try-blocks.md) retains that open decision queue. This decision
introduces no type-parameterized associated types or new trust.

### G7: independently check implementation overlap in the core

The owner accepted A. The frontend diagnoses overlapping trait
implementations at the source, and the core independently validates the
implementation declaration environment. The core does not trust a
frontend assertion or arbitrary selected implementation to establish
uniqueness. Runtime methods, logical members and associated-type
normalization must agree on the implementation.

For example, an `Element` trait with associated Item cannot have both
`impl<T> Element for Wrap<T> { type Item = T; }` and
`impl Element for Wrap<u32> { type Item = bool; }`. At Wrap<u32> these
overlap and give incompatible associated-type definitions. Rejection must
not depend on a call exercising the ambiguous instance. Existing language
rules already disallow this overlap; G7 decides that the core enforces it
independently of the frontend.

Rust and independent Lean core checking must exercise both overlapping
and disjoint declaration environments, including inputs that bypass the
frontend, and the rejection tests must detect a weakened overlap check.
This adds compile-time validation, with no runtime coherence check.
Unchanged declaration environments may reuse valid cached results; this
decision does not require a full overlap scan at each call. Measure the
implementation's compile-time cost during reconciliation.

G7 establishes the checking boundary. G7a records the accepted structural
overlap policy and preserves the separate checking of logical indices.
It introduces no specialization, blanket-implementation exception, change
to module ownership rules or new trust. Foreground work records only the
decision; implementation remains pending.

### G7a: structural overlap ignores logical indices

The owner accepted A. For a given trait, implementation overlap is
determined from the receiver type and the trait's ordinary type arguments,
disregarding logical index positions. If those type patterns have a common
instance, the implementations overlap. Different bounds, associated-type
results or logical equality/inequality proofs do not separate otherwise
overlapping implementation heads. Ordinary type identity is preserved:
Wrap<u32> and Wrap<bool> can distinguish implementations even when some
types happen to share a runtime layout.

For example, `impl Allocator<HEAP_A> for Pool` and
`impl Allocator<HEAP_B> for Pool` conflict because only an erased logical
allocator identity differs. They remain conflicting even if the identities
are provably different. Distinct nominal wrapper types can express distinct
implementations where needed. Erasure alone is not an impossibility
argument for the rejected alternative; the owner chose structural selection
for predictable compilation and explicit guarantees.

After selection, the unique candidate's bounds and logical indices still
have to match the use. For `impl<k: AllocId> Allocator<k> for Arena<k>`,
selecting the implementation does not by itself establish that Arena<a>
satisfies Allocator<b>: the required index agreement must be checked under
the language's index-equality rules. A single implementation restricted to
a named identity remains possible; it does not become applicable at every
identity merely because overlap ignores indices. Failure of that check does
not trigger selection of a different overlapping implementation.

This decision neither erases distinctions in permission/type checking nor
allows proofs to select among implementations. It does not adopt an
unstated automatic equality search or change the existing rewrite and
permission-index rules. Reconciliation must test disjoint ordinary types,
overlapping logical-only distinctions, differently bounded overlapping
heads, and matching versus mismatching index constraints in independent
frontend/core references. The checks add no runtime identity storage or
dispatch by erased indices. No implementation is made in this record.

### G8: static termination checking with unchanged arguments allowed

The owner accepted B. Trait-bound resolution and associated-type
normalization must terminate under a conservative static structural rule.
The rule must recognize well-founded progress around recursive dependency
cycles while allowing arguments that remain unchanged. It must not require
every argument to strictly decrease at every step, as the draft's coarse
criterion does. A resolution depth or work limit is not the language rule
for acceptance.

For example, for a user-defined trait ConvertTo<Dst>, the conditional
implementation `impl<T: ConvertTo<u32>> ConvertTo<u32> for Wrap<T>` must
not be rejected merely because the destination remains u32. Resolving
Wrap<Wrap<X>> against that trait reduces to Wrap<X>, then X. The receiver
shrinks and the destination is unchanged. This example does not introduce
a standard conversion trait or settle the separate conversion API.

An associated type defined in terms of itself, directly or through other
definitions without well-founded progress, is rejected. Cyclic bound
dependencies likewise require a static termination argument. The analysis
must account for complete cycles and interactions among type arguments;
seeing a decrease on one edge is not enough if later edges restore or grow
what decreased. Bounds and normalization can depend on each other and
must be covered together.

This accepts the policy and the wrapper boundary example, not a particular
unvalidated measure or graph algorithm. Specify a precise terminating
criterion and validate it in the Lean model before claiming the guarantee;
implement independent Rust checking and meaningful comparison/rejection
coverage. Cover fixed-argument wrappers, direct and mutual cycles, and
cross-argument changes that would defeat an unsound local-decrease test.
The check may conservatively reject other terminating programs where
progress cannot be established. If choosing the criterion exposes further
material language boundaries, record them for the owner rather than
silently selecting new semantics.

Both compilation profiles enforce this rule. It is compile-time work and
adds no runtime tracking; measure the implementation's compile-time cost.
G4's separate finite-specialization policy remains unchanged. This record
does not claim that a proof, formal criterion or implementation is already
complete, and introduces no new trust.

### G9: explicit validated identity for trusted runtime operations

The owner accepted A. Trusted runtime operations and special library type
representations are identified by explicit declaration/intrinsic metadata,
with the type arguments and layout information required by the instance.
Their runtime meaning does not depend on source spelling, generated names
or name prefixes. Aliases and internal renaming preserve the original
declaration identity and its approved binding.

Development dictionary compilation and release specialization must both
preserve the binding through erasure to C and Cranelift. Development
compilation obtains generic layout information through its existing
machinery; specialization supplies concrete layouts. For example,
alloc<Point> and alloc<u64> retain the allocation primitive's identity
while using their respective size and alignment. Special representations
such as Ref<k, T> likewise retain their declared identity and type arguments.

The identity is validated, not an unchecked authority granted by a tag.
The checker must validate the permitted primitive and its signature and
contract against the already-authorized trusted rule. Ordinary source
functions with names such as alloc remain ordinary functions. Arbitrary
metadata cannot grant a new trusted body omission or a different primitive
contract. Preserve the existing authorization and explicit trust-marking
requirements; this decision does not choose new surface trust syntax or
approve additional trusted rules or foreign interfaces.

Reconciliation must cover metadata validation and preservation in Rust and
the independent Lean model, then erasure and both backends under both
profiles. Include aliases/internal renaming, ordinary lookalike names,
invalid or incompatible intrinsic metadata, and generic memory/reference
operations at distinct layouts. Check that weakening metadata validation
is caught. The metadata adds compiler work but requires no runtime identity
test; existing development dictionary/layout costs remain. Measure the
affected compilation stages rather than claiming no compilation cost.

This records the decision only. No compiler, model, spec, trust table or
litmus change is made during the foreground discussion.

### G10: runnable source is the completion criterion

The owner's goal for 2026-12-02 is generics working end to end. A checked
handwritten core example alone does not complete this section. Completion
requires generic source checking, elaboration and core validation, followed
by C and Cranelift execution, with development dictionaries and release
specialization exercised. Rust and independent Lean checking, applicable
rejection cases and compile-time measurements remain required.

This records the goal, not a claim of implementation or a guaranteed finish
time. G1 records the accepted feature boundary. It does not accept all ten
steps in the draft verbatim, settle the later using/cleanup group, introduce
new trust, or accept open RFC 0003 mechanisms.

### G11: explicit Rust-style trait qualification

The owner accepted A. Source may explicitly name the associated type or
member of a chosen trait application using a Rust-style qualifier. For
example, if S implements both Family<u32> and Family<bool>, with an Out in
each, `<S as Family<u32>>::Out` and `<S as Family<bool>>::Out` identify the
respective types. The same qualifier is available for trait member calls.

Existing short forms remain usable when their receiver, visible
declarations and declared bounds determine one trait application.
Ambiguity requires qualification; expected associated results do not
reverse-select an implementation. Qualification does not bypass visibility,
bounds, index agreement or G7a's coherence rule. It resolves during checking
and introduces no runtime dispatch. The alternative trait-first spelling,
Family<u32>::Out<S>, was not chosen.

## Decision closure and remaining work

G1-G11 and G7a are decided. Closing this issue records those choices; it
does not claim that the specification, model, compiler or litmus are
reconciled. [core-generics-reconciliation](core-generics-reconciliation.md)
tracks the authorized specification PR and separate end-to-end build work.
The future G4 relaxation issue remains unscheduled.

The draft requires a reconciliation audit of equality evidence during
specialization, function addresses with logical indices, generic memory
layouts, and the unproved G4/G8 analyses. Preserve existing rewrite and
permission rules and function-pointer eligibility; an unvalidated draft
assumption does not supersede them. If that audit finds further semantic
boundaries not covered by accepted rules, record them for the owner while
continuing independent work.

## Discussion and recording workflow

Decisions are discussed one at a time or in small groups, with examples,
options, costs and a recommendation. Foreground work records decisions in
one amended local commit. Specification reconciliation and a design PR
follow section completion; model/compiler/library/litmus implementation
runs separately in the background. Accepted choices are preserved while
other questions remain open. No implementation changes are made here.

## Log

### 2026-12-01, RFC 0001 drafted

Raised with the RFC, at the owner's request that generic declarations in
the core be designed and built before `using`.

### 2026-12-02, review of PR #44

The review found: `gen.recursion` missed growth in a member's own type
argument across a call through a bound; nothing made associated-type
definitions or bounds end; specialization left a logical parameter free
when a type argument mentioned one; trusted declarations would lose their
runtime bindings, which are matched by name today; and the plan stopped at
hand-written core. The RFC was revised: `gen.recursion` restated with
member parameters as nodes, `core.check.impl.founded` and
`elab.specialize` added, intrinsics as data, and the order of work
extended to ten steps. G8 to G10 were added. None is decided.

### 2026-12-02, second review of PR #44

The review found: `gen.recursion` still missed growth carried in an
interface's own type argument; opening every index position on its own
broke a bound that two positions met by being equal; requiring a distinct
logical parameter in every index position of an implementation ruled out
`impl Allocator<SYS> for System`; and the one accepted example for
`elab.specialize` broke `types.param.logical`. The RFC was revised:
interface parameters are nodes; an instance keeps one parameter for one
variable; choosing an implementation is separated from matching its
indices; the example was replaced. No new decision. None is decided.

### 2026-12-02, third review of PR #44

Two gaps. An instance formed from the type arguments alone lost the tie
between an index in a type argument and the declaration's own logical
parameter, which a bound can require; instances are now formed from the
type arguments and the opaque logical arguments together. And an
associated type was named by the type it is for alone, though an
implementation's parameters can come from the interface's arguments; it
is now named by the whole interface application. No new decision. None is
decided.

### 2026-12-02, owner starts the generic-core section

Copied the existing PR #44 choice record into an isolated recording branch,
preserving its historical log. The owner chose generic core next, made
end-to-end generics the goal for today, and reaffirmed dictionary-based
development builds. Recorded G3 and G10 at that scope; the remaining choices
are open. G1 is first: whether the milestone includes checked trait logic
members/laws and generic contracts, or stops at runtime-only generics. The
recommendation is the proof-capable milestone, not an accepted scope yet.

### 2026-12-02, owner accepts G1 B

The owner agreed to the proof-capable milestone: runtime generics and
associated types, plus checked generic contracts, logical trait members,
laws and default bodies, through both backends and both compilation
strategies. Const generics and derive generation remain separate follow-ups.
Recorded the scope only; implementation remains for the background after
this decision section. G2, how implementations satisfy trait contracts, is
next. No choice of its checking mechanism was made here.

### 2026-12-02, owner accepts exact source signatures for G2

The owner proposed requiring the implementation signature to match the
trait declaration exactly and accepted the recommendation to do so. This
replaces the earlier adapter recommendation, rather than accepting the
draft's A verbatim. Recorded equal types, modes, bounds and needs/gives
after substitution and parameter renaming; stronger guarantees use separate
ordinary methods. Closed the existing member-signature decision by this
cross-record. No compiler, model, spec or litmus change was made here.

### 2026-12-02, owner accepts G4 A and requests a later relaxation issue

After comparing the static rule with Rust's specialization-depth limit,
the owner accepted A and requested an issue about potentially relaxing it
later. Recorded conservative rejection of type-growing recursive cycles
in both profiles and added the separate later design issue. The precise
analysis still requires model validation; no implementation was made.

Preparing G5 also found that accepted RFC 0004 already rules out its old
ordinary-user-implemented-trait alternative. Narrowed the open question to
formalizing the generic Copy bound consistently with that accepted class
rule; no new G5 decision is recorded here.

### 2026-12-02, owner accepts G5 after clarifying move analysis

The owner noted that the compiler must know whether a type is Copy in
either representation because that changes move analysis. Confirmed that
point and the distinction between compile-time permission to copy and the
runtime work of copying a value. The owner then accepted A and asked to
continue. Recorded the bound's call-site and generic-body requirements;
amended the section's single local commit without implementation changes.

G6 is next. Its recommendation now says no Copy assumption without evidence,
rather than the draft's unconditional "never Copy": an explicit Copy bound
or equality to a known Copy type can provide that evidence. The associated-
type default and this clarification remain proposals pending the owner.
RFC 0002 also proposes the Discard default; its presence on main is not
treated as acceptance of that rule or of the separate try design.

### 2026-12-02, owner accepts G6 A

The owner accepted associated-type classes following ordinary parameter
rules: Discard by default, explicit ?Discard for potentially linear values,
and copying only with a Copy guarantee or known type equality establishing
it. Recorded the decision and its boundary examples, and cross-recorded
the overlap in the still-open try issue. Other RFC 0002 choices remain
open. Foreground work remains recording only in the section's amended
commit. G7, independent core checking of implementation overlap, is next.

### 2026-12-02, owner accepts G7 A and asks about Rust

The owner accepted independent frontend and core overlap checks and asked
whether Rust rejects the same construct. Compiled the exact Element/Wrap
example with Rust 1.100.1: rustc rejected the declarations with E0119 even
with an empty main. The Rust Reference's coherence rule and E0119 page
confirm the overlap rejection. This comparison does not claim rustc has
Proverb's independent core/kernel/Lean validation architecture.

Recorded G7 at the stated checking-boundary scope and kept the precise
overlap/index criterion as G7a. Preparing G8 found that the draft explicitly
rejects terminating wrapper bounds with fixed trait arguments. Its revised
recommendation is a more precise static descent check, retaining guaranteed
termination and conservative rejection when descent is not established.
This is a proposal only; neither G7a nor G8 is accepted here.

### 2026-12-02, owner accepts G8 B

The owner accepted the recommendation to refine the static termination
rule, allowing unchanged trait arguments when recursive resolution makes
well-founded progress. Recorded the fixed-u32 wrapper example, rejected
non-progressing cycles, and the obligation to validate the precise criterion
in Lean before claiming termination. No compiler, model, spec or litmus
changes were made; the section remains one amended recording commit.
G9, preserving trusted runtime bindings through generic compilation, is
next. G7a's precise overlap/index boundary remains open.

### 2026-12-02, owner accepts G9 A

The owner accepted explicit validated metadata connecting trusted runtime
operations and representations to their approved declarations, preserved
through both compilation strategies and backends. Recorded the examples
and validation obligations without adding trust or choosing new syntax.
Amended the section's single recording commit. G7a is next: the exact
overlap boundary, including erased logical identities and whether distinct
bounds may separate otherwise overlapping implementation heads.

### 2026-12-02, owner accepts G7a A; audit finds G11

The owner accepted structural overlap using ordinary types, ignoring
logical indices and without using differing bounds or associated results
to separate implementation heads. Recorded that applying the unique
candidate still requires its bounds and index constraints to hold.

All original rows are now decided. Auditing the draft's stated gaps found
that explicit source qualification of a particular trait application's
associated type or member is not specified by an accepted rule. Added G11
with examples, alternatives and a Rust-style recommendation. The record
stays open pending that owner decision; no implementation or spec change
was made during the foreground discussion.

### 2026-12-02, owner accepts G11 A and closes the decision section

The owner accepted Rust-style explicit trait qualification, shared by
associated types and trait member calls, with short forms retained only
when unambiguous. Recorded G11 and closed the decision queue. Added the
reconciliation task for the already-authorized design PR and separate
background compiler/model implementation; closure makes no implementation
claim. Rebased the single recording commit onto main 1d891bc, preserving
upstream's removal of the generated QUESTIONS.md from version control.

### 2026-12-02, owner selects the precise G8 policy

The owner accepted size-change analysis for the additional boundary in
[generic-termination-criterion](generic-termination-criterion.md), including
receiver descent with compensating destination growth. Unknown projection
sizes need justified bounds or conservative rejection. Recorded the choice;
formal model validation and end-to-end implementation in PR #59 remain open.

### 2026-12-02, accepted-boundary fixture corrections

The default-body rejection now binds the returned value and asks for a static
proof. Its previous runtime assertion could execute its own test and therefore
did not test whether the public signature supplied the fact. The two-bounds
associated-type rejection now selects each trait application in a separately
bounded helper, so it tests distinct output types rather than stopping first at
ambiguous selection. Qualified syntax remains covered by the RFC package
fixtures; the bounded helpers also parse with the current main compiler.
Both rejection outcomes and error codes are retained. These corrections enact
the accepted G2/G11 boundaries; they introduce no new owner decision.
