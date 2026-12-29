# Grounding the Lean model in the Proverb specification

The [English rules](../../../spec/README.md) define the language. First
formalize each current rule and prove that its clauses work together.
Next prove the executable Lean checker agrees with those judgments. The
third pass compares Rust with the grounded Lean pipeline on the decided
litmus programs. An accepted rule
counts even when implementation has yet to start. Keep proposals visible
without assigning them the authority of accepted language. Check the
status of the relevant RFC and the legacy decisions before interpreting
a rule. A chapter filename can still say “proposed” after acceptance.

The [reference register](references.json) records requirements that
an accepted design explicitly retains from a proposal. For example,
[RFC 0046](../../../design/rfcs/0046-unfold-term.md) keeps the access
rules, checked-body restriction and diagnostics of RFC 0008. Seven
of those IDs have only a proposed row in the RFC tables. The ledger
counts them separately as required by reference, preserving the
original status. It checks the exact passage in the accepted design,
its governing rule, the source status and each retained rule's text.
A general dependency on a proposal is insufficient. This mapping is
a review judgment and must be revisited when either text changes.

## First five whole-rule formalizations

The first batch takes five rules from [RFC 0084](../../../spec/84-proposed-exact-equivalence.md).
Each clause, including the examples in the rule text, has an English scope
and a checked theorem in the [clause index](clauses.json). The four modules
below depend only on Lean's `Init` and each other.

| Rule | What the judgment establishes | Decided fixtures |
| --- | --- | ---: |
| `gen.std.logical.laws` | Every admitted `PartialEquiv` supplies symmetry and transitivity of its chosen relation. Strict order fails at 0 and 1. | 7 |
| `gen.std.logical.refl` | `Equiv` adds a required reflexivity proof. The builtin declarations for sequences, sets and bounded integers supply that member. | 3 |
| `gen.std.exact-equiv` | `==` coincides with sameness. The standard instances construct checked laws for the primitive, tuple, list and model heads. IEEE NaN refutes exactness for each raw float width. | 6 |
| `gen.derive.exact-equiv` | Requested derives on a logical type or its structural model construct the ordinary law members. All compared fields participate. A hand-written model uses existing evidence. | 3 |
| `gen.std.exact-equiv.helper` | The public helper needs visible exact evidence. The resulting equality can be passed to a function or used by a strategy to transport a fact. | 2 |

[Equivalence](Equivalence.lean) defines the member signatures, written
bodies and evidence judgments. [EquivalenceLibrary](EquivalenceLibrary.lean)
interprets std instance heads at resolved types. Visible evidence for a
type parameter is distinct from its mathematical denotation. Option and
Result require runtime Eq and exactness of the corresponding payload models.
[DerivedRelation](DerivedRelation.lean) proves the laws by induction on
finite values of sums, products and self-recursive types. A field may occur
more than once. A mutually recursive group requires written members.

[EquivalenceCases](EquivalenceCases.lean) ties the rule family together.
In `derived_transport`, an exact derive on any eligible schema supplies the
ordinary law members, which make the public helper callable and permit
transport of any predicate. A two-field point realizes those hypotheses.
Two records with the same key and distinct notes realize the opposite
case. Both satisfy reflexivity, and a key comparison cannot transport an
arbitrary fact about the note.

The two litmus directories contain the programs behind the judgments.
Each `witnesses` entry in the clause index maps a decided file to its
semantic theorem. CI checks the lists against the files' own rule tags
and resolves each theorem in Lean. These are human translations of the
programs' obligations. Executing the source text and matching a diagnostic
or inferred term belongs to the correspondence passes.
[Written laws](../../../litmus/gen-equiv-laws) · [Exactness](../../../litmus/gen-exact-equiv)

The pass-one input is a resolved logical carrier, the selected relation,
type identities and visible trait evidence. It represents a submitted
body by absence, failure or a proof of its signature. The later checker
proof must establish those inputs, including that a successful Proverb
body really denotes such a proof. Structural derivation starts with the
resolved datatype shape. RFC 0028 supplies the current nested Model
derive syntax. RFC 0120 replaces the older illustrations' `rewrite`
statement with proof strategies and amends the helper's use.
[Current derive syntax](../../../spec/30-proposed-surface-grammar.md) ·
[Current use of equality](../../../spec/120-proposed-without-rewrite.md)

## Stage contracts and consistency for the first five rules

The [source theorem](EquivalenceSource.lean) uses the actual
`Reference.Types.missingMember` called by `memberErrors`. For an unelided
implementation of one of the three named, default-free method interfaces,
the missing-member gate passes exactly when every required name denotes a
function in the implementation. A rejection at this gate has a missing
name as a witness. The caller emits P0225 there. The proof covers any
order of declarations, extra implementation items and arbitrary method
bodies. The [source tests](../EquivalenceStageTests.lean) pass the actual
foundation interfaces and five existing litmus files through the Lean
parser and the certified gate. The key-only ExactEquiv implementation
passes this gate because its method is present. Its semantic law fails
on two records with different notes.

[EquivalenceStage](EquivalenceStage.lean) composes two executable decisions
using `Stage.thenDo`. The first consumes a resolved structural schema, a
requested trait and the visible parent and component evidence. It produces
an entry carrying the ordinary law proofs. The second consumes exactly
that entry and an established fact `a == b`; its successful output carries
a proof of `a === b`.

| Outcome | Necessary and sufficient condition |
| --- | --- |
| Equality returned | The derive is eligible and the requested level is ExactEquiv |
| Derive fails | The request, immediate parent or a compared field lacks the required evidence |
| Helper fails | The derive is eligible and the installed level is PartialEquiv or Equiv |

`pipeline_accepts` characterizes each returned value by the declarative
helper judgment. `pipeline_errors` and `success_domain` give the three
disjoint cases above for every input, without assuming the equality the
helper would return. `reachable_outcomes` exhibits all three cases on a
two-field record. These stages decide on resolved evidence. Connecting
that evidence and the submitted member proofs to the production checker
requires a further theorem. The source gate and the derive/use pipeline
have different inputs and serve different paths through the language.

[EquivalenceModel](EquivalenceModel.lean) states the consistency question
as existence of one interpretation satisfying all five translated rule
judgments at once. The fields of `Satisfies` quantify over arbitrary
logical carriers, bodies, scopes, standard requests and eligible structural
derives. Lawful evidence can exist while remaining unavailable at a use
site. In `joint_model`, standard Nat equality, the record relation that
compares only its key, and the Bool relation that relates only true to
itself coexist. They distinguish all three levels of the hierarchy.
As a negative control, `universal_promotion_inconsistent` proves that adding
“every Equiv is exact” would leave no satisfying interpretation. The two
records with matching keys and distinct notes contradict that requirement.
Consistency here is relative to Lean and the translation of these five
rules. Extending that conclusion to another family requires a common
interpretation for their shared types, evidence and operations.

## Order independence for deterministic stages

For a fixed input to a program-producing stage, every maximal sequence of
legal steps must finish. All successful sequences must return the identical
output program, including annotations and resolved identities. Two failing
sequences can report different diagnostic codes. Each code needs its own
witness on the input. A success and a failure on the same input are
incompatible. The stage can express this observation as `Option Output`
and keep the actual code on the failing terminal state.

[Normalization](Stage.lean) quantifies over the entire step relation.
For each permitted step, prove that it preserves the shared meaning and
descends in a well-founded order. In the existing input domain,
`Normalization.extend` admits another transformation by checking those
properties and that the new transformation leaves terminal states alone.
The conclusion covers all mixtures of old and new steps. The proof does
not enumerate pairs of rules. Changing the observable contract or admitting
new inputs requires re-establishing the corresponding obligations.

[EquivalenceOrder](EquivalenceOrder.lean) applies this to the resolved
derive and helper query. Request, parent, field and helper-bound checks
can run in any order. Inspecting the helper bound early leaves its result
pending until the derive's eligibility is known. A failed derive may
short-circuit the remaining work. Each check consumes one outstanding
obligation, so even a scheduler that always picks the last field finishes.
`joins` proves that any two intermediate states reached from the same
state can continue to the same final state. `agrees_with_pipeline` ties
that state to the existing typed pipeline for success and both failures.

Early **helper** failure illustrates the distinction between verdict and
diagnostic choice. For the same query it can give a helper error while the
fixed pipeline gives a derive error. `verdictNormalization` proves that
every order in the enlarged relation still has the same accept/reject
verdict. `premature_rejection_inconsistent` proves that this relation
cannot additionally guarantee the fixed pipeline's choice of error origin.

[PartialTypingTests](../../PartialTypingTests.lean) exercises a stage whose
success carries an actual program. Its inputs are boolean literals, explicit
u8 literals, calls to a single function with a boolean parameter, and nested
pairs. Every slot starts unknown. A tuple rule can run when its children are
typed. Either child can advance first. Each refinement fills exactly one
slot, and a failed check carries a witness. The contract proves progress
and termination for every schedule. `accepts_iff_typed` ties successful
runs to an independent typing judgment, `same_program` compares whole
trees, and `reported_fault` justifies each returned code on the input.
For `(300u8, wantsBool(1u8))` both P0207 and P0200 are reachable.

The boundary theorem `seal_iff` characterizes exactly which partial tree
seals to a given typed tree. Adding `some` to every slot recovers the
complete partial tree, including all nested annotations. Sealing only
changes representation. Reachability from the untyped input establishes
validity. Full Proverb typing also needs resolved choices, shared inference
variables and outstanding constraints in the working state. For example,
an unsuffixed integer passed to a function taking u8 can acquire that type
from the call. The i32 default applies only once the context can establish
that no use fixes the type.

Order independence concerns the registered transformations. The separate
`joint_model` and validity proofs account for what the English clauses
require, including mandatory steps and examples where their premises hold.
A checker that rejects everything can be deterministic. Completeness with
respect to the independent validity judgment rules out that implementation
when the language requires acceptance. Future families must register their
rules on the shared stage state. For intentionally nondeterministic
execution, such as scheduling concurrent threads, the contract instead
describes permitted observations and the invariants common to them.

## Applying a rule at a site

[Look up a spec rule or a transformation](TRANSFORMATIONS.md). The index
records the stage, all owning clauses, the kind of transition and its source.
The entries for `gen.impl.const` include the source traversal, the freshness
decision, and the steps that consume a literal or parameter. The index
also distinguishes original spike proofs, superseded clauses and execution
trace labels. The 20 historical [pipeline ports](../../../spikes/rule-derivations/Transformations.lean)
show which adapters exist, which return a report, and which require a
provider. Their whole-port proof obligations remain open. The IR validation
port returns the very program for which it obtained a validity witness,
so the native build port can consume its output. A trace label records code that ran.

The shared [interface](Transform.lean) returns `blocked`, `advance state`
or `reject code`. A blocked attempt contributes no step to a path. An
atomic site takes its inputs and proof prerequisites, runs on a pending
slot and fills that slot exactly once. A shared-state rule can instead
advance the actual tree, environment or remaining work. A site with a
`Unit` rejection in its original contract still certifies only rejection.

| Kind | What the consumer gets |
| --- | --- |
| Stage decision | The original stage output or diagnostic. The two directions of `Stage.advance_iff` and `Stage.reject_iff` recover the original judgments on exactly their original input domains. |
| Verdict decision | The original checker supplies its output. A success iff covering every possible output justifies rejection with `Unit`. A separate error proof is needed to certify a particular code. |
| Exact decision | The computed output or error from a checker operation and the theorem specifying its exact outcome under the supplied premises. |
| Observation | The computed value and the scoped theorem as a postcondition on that value. An interpreter stop, harness failure, or nested checker result can itself be the value. |
| Proof | A typed proof of the original proposition after supplying its premises. A universal trait law can be passed on to the next operation as evidence. |
| Scheduled | A specific site changes a shared state. The typing, derive/helper, and const-head models prove correspondence and termination for their permitted schedules. |

For example, `Transforms.ConstHead.stage [] [.parameter 7, .parameter 3]`
returns a task that advances to `[3, 7]`. Repeating 7 rejects. The
[incremental version](../ConstHeadSites.lean) exposes the individual checks
and proves that reachable outputs are exactly those admitted by `ConstHead.Valid`.
The selection-slot stage combines `slot_iff` and `slot_error` to preserve
the native `badPlacement` diagnostic as well as the selected Boolean.
For transformations sharing a source, `ScheduledRules` asks each site to
preserve the stage meaning, decrease remaining work and transport later
diagnostic witnesses back to its input. The stage supplies progress and
its final result. These premises establish order independence and justify
reported errors on the original input. `handoff` carries a valid first
stage output to the actual second-stage input.

### Adding or reviewing a binding

1. Record the scoped theorem and its English clause in [the ledger](clauses.json).
2. In [the registry](transforms.json), place the theorem under its stage
   and the fully qualified operation that should be observed. The elaborator
   abstracts that operation's first matching closed application in the
   theorem conclusion. It checks that the postcondition mentions the
   result and typechecks the original proof against it. An output variable
   used only in the postcondition remains universally quantified. Use
   `evidence` for a pure proof, `decide <operation>` for a specified
   checker success or failure, `verdict <operation>` for an exhaustive success
   characterization, or `stage` for an existing stage contract.
   Use `siteName=theoremName` to expose a second operation in the same
   theorem, including in another phase. For example, `LogicalField.logical`
   computes a Copy decision and `LogicalField.logical_erasure` computes its
   erased type. Both retain the joint theorem.
3. For a rule whose scheduling matters, implement its site on the shared
   state. Prove which original steps it admits. Register its stage and rule
   owners at the dispatcher and individual clauses. The three current
   dispatchers are linked from the index.
4. Regenerate the index and build `Reference.TransformationTests`. The
   build checks for unbound scoped theorems, unregistered stage decisions,
   mismatched observations and axiom dependencies. The Python check
   verifies both directions of the index and its source links.
   Register every definition that builds a stage. Lean-generated field
   projections only retrieve stages supplied as inputs, as in
   `CheckedBody.Rules`, so the registry excludes those projections.

```sh
python3 .github/scripts/transform_index.py --rule gen.impl.const
python3 .github/scripts/transform_index.py --transform ConstHeadSites.applySite.parameter
python3 .github/scripts/transform_index.py --operation Proverb.CoreSpec.Erase.rty
python3 .github/scripts/transform_index.py --write
(cd lean && lake build Reference.TransformationTests)
```

These bindings preserve the scope of the existing proofs. A computed
observation or a logical consequence alone supplies neither whole-stage
progress nor a proof that its premises hold on every source program. The
open clauses in the ledger and the missing whole-pipeline joins still
require those proofs. The historical spike remains independently buildable.

## What constitutes evidence

1. Identify a clause and write the judgment in terms a reviewer can
   compare with the English. State the domain and all assumptions.
   Defining validity as success of the function under review gives no
   independent account of the rule.
2. Give each observable choice a reason. Link the executable decision,
   its specification and its proof to the relevant rules. Separate
   incidental choices such as diagnostic wording. If two interpretations
   permit different programs, record the question in [issues](../../../issues/README.md).
3. Prove agreement for the actual function on its whole stated domain.
   For a deterministic stage, [Stage](Stage.lean) requires

   ```lean
   check i = .ok o    ↔ valid i o
   check i = .error e ↔ rejects i e
   ```

   Use `Stage.ofDecision` when only the verdict and successful output
   matter. The adapter forgets error details and proves rejection exactly
   when no output is valid. A checker that silently skips inputs, or reports
   a timeout as a rejection, cannot be justified that way. For a permitted
   choice among outputs, compare observations or prove existence of a valid
   output. For interpreters, account for divergence, aborts and stuck states.
4. Check the joins. `Stage.thenDo` proves agreement for two stages sharing
   an intermediate type. A later failure needs an earlier valid result.
   Where an adapter is needed, prove it preserves the required information.
   Establish that callers supply every applicable input and discharge
   every premise. A local expression theorem leaves whole-program
   coverage open. Prove transformation and erasure preserve the specified
   observations separately.
5. Review in both directions. For each English rule find a proof for
   each requirement. For each semantic decision in Lean find the English
   authority, or prove the choice unobservable. Track remaining work even
   when an ID already has citations. Neither the number of links nor a
   passing kernel check settles the interpretation of the prose.

## Checking rules together

Group clauses by the observable decision they constrain. Give the family a
shared input and an interpretation of its permitted outcomes. Prove each
applicable clause against that same interpretation, including prohibitions.
For deterministic decisions, prove that overlapping derivations agree on the
result. For permitted variation, exhibit an outcome satisfying all applicable
constraints. Carry the same interpretation of types, state and observations
across families. Separate models may make incompatible choices for these.

In [Index](Index.lean), `bounds_model` constructs a decision for every length
and pair of normalized endpoints. It satisfies the Core inequalities and each
applicable source spelling. For a resolved array or slice with a known layout
the interpreter agrees on both outcomes. `overlap_witnesses` exhibits source
derivations at the boundary and one past it, including length zero. This
guards against proving agreement for inputs that can never occur. These
witnesses concern bounds. Source elaboration and reachability of a complete
program remain separate obligations.

A joint model establishes consistency of the clauses as translated. English
review, coverage of every normative clause, reachability from actual stage
inputs and composition of the family models are separate requirements for a
language-wide claim. A missing proof indicates an investigation. A concrete
reachable input on which two normative clauses demand incompatible outcomes
establishes a conflict.

The generated per-rule JSON reports two independent statuses. For
`clauseCoverage`, a partial entry has quoted claims, unquoted passages
in `unmapped`, and unresolved semantic requirements in `open`. An `exhaustive` entry explains why a proof covers the whole quoted
requirement. A whole rule requires exhaustive coverage of all its clauses
and a positive review of the English. The audit checks its text coverage and theorem references.
A review still has to check that those theorems express the English.

An accepted RFC can change a rule without editing its marked paragraph.
Each affected clause cites the governing row in `authority`, optionally
alongside other authorities such as the chapter text. The coverage
report lists uncited rows in `unreviewedRevisions`. An added, changed
or removed amendment invalidates the previous whole-rule review and
any joint proof relying on it. This check covers the recognized revision
tables. Prose amendments still require separate review.

The audit reads amendment tables in both accepted RFCs and their
spec chapters. In a chapter the opening attribution has to link
the corresponding accepted RFC. Chapter 18, for example, attributes
its contract rules to RFC 0003. The chapter number alone cannot
establish authority. A chapter citation pins the complete row, including
the rule column. Neither a fenced example nor an incidental cross-reference
can supply it. Review leads without an exact marker stay in the
surrounding text inventory.

[Retirements](retirements.json) preserves old markers when an accepted
amendment explicitly replaces or removes a whole rule. Chapter 49
replaces the old Drop trait, field-declaration and mutable tuple rules
with `values.drop.contract`, `values.drop.fields` and `perm.tuple.parts`.
Chapter 145 removes `life.scope` and `life.lend.several`. The earlier
closure rule `fn.closure.move.needs` has amendments from several chapters.
The removal in chapter 123 stands. Chapters 133 and 49 describe the new
permission entries. The audit pins all those rows so a new change to
the old marker reopens review. The successor rules still need their
own proofs.

The [interaction register](interactions.json) lists decisions shared by
rules. Each entry identifies which rules a theorem relates, the scope of
that proof and the remaining obligation. In the per-rule report,
`jointCoverage` is scoped when at least one such proof covers that rule,
pending when only obligations are recorded, and unassessed when the rule
has yet to be assigned. A theorem marked with `"result": "conflict"`
takes precedence on its participants. It proves that the translated
requirements cannot hold together. The report retains the individual
proofs and lists the counterexample once, separately from conflicting
litmus expectations. This classification is a review of the theorem
statement. A stale participant invalidates the shared evidence.

Work depth first from the inference under review. Follow its semantic
premises, then return to the parent and compose their theorems. For
`core.check.copy`, [Copy](Copy.lean) characterizes the entire operand
branch on an arbitrary place. The classifier and the meaning of place
lookup are its two remaining dependencies. The registered interactions
with size and holds retain those dependencies explicitly.

The first classifier dependency is a type parameter. [CopyBound](CopyBound.lean)
provides a stage for that query with independent `Bound` derivations on
the declaration scope. The actual kernel agrees on both Boolean answers.
The same declaration evidence feeds the whole local read and arbitrary
finite repetitions. [ParameterMove](ParameterMove.lean) proves the other outcome
on a writable local. Moving empties the local, and both uses reject on the
resulting store. Reinitialization by a checked assignment makes the new
term available to the next move. Right-hand side evaluation, conversion
and the source choice of operation are separate obligations.
[CopyParameters](CopyParameters.lean) gives a stage for the header check
that treats `Copy` and `?Discard` as incompatible. Preparation preserves the
original binder lists. A conflict in an original struct, enum or function
header forces the whole Core checker to reject. Every accepted header
supplies the same scope to the proofs for Copy, plain and Discard.

[CopyDepth](CopyDepth.lean) discharges the clause “a tuple
or array of Copy types” for any tuple, array length and nesting depth.
Its proof exposed the old classifier’s limit at 64 nested Boolean arrays.
[The independent correction](https://github.com/nikhilgarg28/proverb/pull/937)
lets the kernel and Rust traverse the finite syntax.
[NominalCopy](NominalCopy.lean) follows a named application's declaration
through every field of a struct or payload of an enum or union. The full
query has a sound and complete stage when the instantiated fields are
aggregates of supported leaves.

[FieldArguments](FieldArguments.lean) proves the substitution equations for
parameters, arrays and tuples and the class of substituted scalars and
pointers. It relates the written field requirements to a copy or move from
a local. A single generic enum at two different arguments witnesses both
class decisions. Associated projection evidence is still open.
[NominalDepth](NominalDepth.lean) derives Copy for any finite nesting of a
marked record `Wrap<T> { value: T }` over Bool. The proof follows each
field substitution through the kernel. Its default budget accepts 63 wrappers
and rejects 64. This leaves completeness for nominal fields open under
the [accepted generic Copy amendment](../../../spec/162-proposed-copy-for-generic-types.md).
The general traversal limit is tracked in
[CORE-21](../../../issues/consistency-audit.md#core-21-fuel-caps-in-type-traversals).

[LogicalField](LogicalField.lean) connects the class checker to runtime type
translation. Substituting an unbounded parameter into a field of type `T`
requires its Copy bound. The same substitution into a field of type
`Snap<T>` or `ModelOf<T>` needs no bound. Inserting any logical field
leaves the index of the next runtime tuple component unchanged.

[CopyDeclaration](CopyDeclaration.lean) follows the accepted whole program
back to each original struct, enum and union header. A named instance
classified Copy always selects a declaration marked plain and non-linear
with an empty Core drop slot. [CopyPlain](CopyPlain.lean) uses these
declaration facts to show that **every** type the checker accepts as Copy
is plain and passes the whole-local discardability check. The argument
covers all type forms and does not assume that the classifier found every
Copy type. [CopyDiscard](CopyDiscard.lean) relates the generic
Discard decision to Copy at every Core type. In every admitted struct,
enum or function parameter scope, the implication holds for all types,
including projections that remain abstract.

[AssociatedBounds](AssociatedBounds.lean) characterizes the source class
query and the exact member name selected for a conflicting-bound diagnostic.
[AssociatedClassStage](AssociatedClassStage.lean) proves both verdicts of
the Core header check and constructs a joint interpretation for every legal
header. Each member has one generic guarantee, including when its two
marks appear in either order or when different members carry different
marks. [AssociatedAdmission](AssociatedAdmission.lean) derives compatibility
from whole-program admission. It also proves that every implementation in
that program supplies a type for each associated member and satisfies both
required class checks in its own scope. The source-to-Core transfer and
the generic ownership actions remain open. [Declaration fix](https://github.com/nikhilgarg28/proverb/pull/939).

[ProjectionBinding](ProjectionBinding.lean) connects Core parameter projections
to equalities in the receiver's bound closure. On a scope where all matches
agree, the lookup returns an output exactly when some bound establishes it.
A parameter with one bound on a trait without supertraits satisfies this
coherence condition for all searched arguments. Without a binding the
projection stays abstract. Replacing the entire implementation table and
changing the evidence on a use preserves both class decisions for a free
member. A binding that resolves to another
parameter uses that parameter's Copy guarantee. [ProjectionRead](ProjectionRead.lean)
follows that free-member decision into a generic function's checker. For an
initialized readable whole local, the member's mark determines the exact
returned contents and preserved state, or the copy error. This assumes the
body opens fresh names for the receiver. The interpretation of
logical indices and the proof that admitted scopes have compatible
equalities remain open.

[BoundReach](BoundReach.lean) proves every bound returned by the inherited-bound
search follows a path of declared supertraits. Every equality chosen by Core
has such a path from a written bound of the receiver. The search covers all
paths exactly when its result contains the immediate successors of each bound
it returns. This proof exposed an admitted hierarchy in which three branches
shared a parent and the search omitted its last ancestor. The depth-limited
breadth-first search covers that hierarchy. Completeness now follows for any
ranked hierarchy with faithful duplicate comparison on reached applications.
For bare bounds, unique trait names and a topological numbering suffice. In
a ranked parameter scope, the optional binding returned by the real search
agrees with paths through declarations when matching paths agree. Deriving
those premises for every admitted scope is open. [Independent fix and regression](https://github.com/nikhilgarg28/proverb/pull/942).

[NoSpecialization](NoSpecialization.lean) relates the generic selector to
one matching occurrence in the declaration list. An earlier or later
second match causes ambiguity. It also follows the source overlap report
and the separate Core check on unused declarations.
[Override](Override.lean) formalizes `gen.impl.no-specialization` for
resolved head families. It proves two statements about the whole family.

* Every possible ordinary application identifies at most one declaration
  position exactly when all heads are pairwise disjoint. Registration is
  equivalent to that property plus individual head admission.
* After any insertions and reordering, the generic selector can only return
  its original selection and substitution. It succeeds exactly when every
  inserted declaration misses. Even a duplicate match defeats selection.

The [two-type case](../../../litmus/gen-impl/two-types.accept.prvb)
and the [overlapping case](../../../litmus/gen-impl/overlapping.reject.prvb)
have semantic witnesses in `two_types` and `wrap`.
[Source tests](../ConstDispatchTests.lean) parse and resolve both programs,
check the two head locations, and check the overlap report in both orders.
The separate task of proving every source and Core form translates to the
resolved model remains open.

[HeadInstance](HeadInstance.lean) gives a common instance an independent
meaning. Each declaration can assign its variables finite trees, and
both assignments must produce the same receiver and arguments. The
unifier's even/odd renaming represents exactly that condition. Splitting
constructor equations and substituting for a variable preserve
satisfiability. A variable cannot equal a tree containing it below a
constructor. [HeadUnification](HeadUnification.lean) proves that every step preserves the
existence of a solution or gives the final verdict. Substitution removes a
variable from a finite supply, and each remaining step removes syntax.
Thus the production solver always terminates and reports precisely the
pairs with common instances. The proof covers every extracted source head. The normalized generic registry
accepts exactly when every declaration has a structural head and no earlier
head of the same trait has a common instance. Its first-overlap diagnostic
names the earliest conflicting declaration.
[HeadAdmission](HeadAdmission.lean) characterizes the separate source form
check for an associated type in an implementation head. For a structural
model it checks the resolved trait and member, logical class, union kind,
written implementations of `Model` and the enclosed head. Every failed
head in the source instance table produces P0236 at its declaration before
the checker examines its bounds or defaults. This accounts for the head
gate even on unused declarations. Source-world construction and Core
eligibility remain separate obligations. The current rule comes from the
[accepted head amendment](../../../design/rfcs/0072-model-heads.md).

[SourceHead](SourceHead.lean) checks how a declaration's trait parameters
control extraction. Constant and logical arguments occupy slots but cannot
choose an implementation. An array's count and nominal const arguments
are likewise erased for overlap. Application still inspects constant
arguments. For each resolved sequence of literals and parameter identities,
the [declaration proof](ConstHead.lean) shows that the checker accepts
exactly distinct parameters and retains their identities across the
receiver and its trait arguments. A derivation from the resolved receiver
and arguments enumerates the actual const slots in order and preserves
repeated occurrences. A fixed array length always fails this
check. Two fresh lengths produce the same array coherence pattern. The
[source argument proof](CountSource.lean) follows a bare parameter to
its resolver token and scope index. The [unsigned evaluator](CountEval.lean)
agrees in both directions with finite arithmetic derivations, including its
diagnostic codes. A closed expression at a written array root that evaluates
to a number reaches the implementation's diagnostic location. This also
holds for a direct const argument of a trait. Its slot is determined by
the resolved trait declaration, even when ordinary type arguments occur
on either side. The type stage preserves formation errors such as P0294
when a length computes with a generic.

### Boolean order and model comparison

[ModelOrder](ModelOrder.lean) characterizes comparison by the two
directions of a logical order. A tie means equivalence. Replacing either
argument by an equivalent representative preserves the order. A total
runtime comparator agreeing with that order is unique and gives the
same equality answer as the ordinary method.

[RFC 0179](https://github.com/nikhilgarg28/proverb/blob/grounding-design/design/rfcs/0179-comparison-cases-on-total-order.md)
settles the comparison cases decision. The public `Total` entry includes
`le_decidable`. The internal `Base` record isolates the other laws for
checking a submission. Given those other laws, the case proof is
equivalent to proving that every pair has a comparison direction.

[OrderMember](OrderMember.lean) checks the required member and exposes it
through that same bound. A missing proof fails even on a relation that
admits a valid implementation. The proof is erased in the local model.
These are the resolved obligations of the
[three companion examples](https://github.com/nikhilgarg28/proverb/tree/grounding-design/litmus-packages/logical-order).

| Design example | Lean obligation |
| --- | --- |
| `cases.accept` | `OrderMember.call` projects the proof from the bound |
| `member.accept` | `OrderMember.forwarded` uses the order of Key’s Nat field |
| `member.reject` | `OrderMember.absent` rejects the same declaration without that proof |

[TupleOrder](TupleOrder.lean) constructs all the order laws by extending
the prefix with one last component. Ties coincide with pointwise
equivalence. The proof works at every arity. Library lookup still
requires all component entries and stops at twelve. The axiom audit in
[TransformationTests](../TransformationTests.lean) excludes classical
choice from the proof of cases, their projection and tuple lifting.

[BooleanOrder](BooleanOrder.lean) supplies that premise constructively.
Boolean implication defines the model order. All four operand pairs agree
with both runtime comparators and scalar equality. The strict comparison
returns false for the reversed pair. Only the subsequent postcondition
requiring true fails. Both directly attributed programs are linked.

### Logical comparison and substitution

[LogicalComparison](LogicalComparison.lean) resolves comparison operators
on already typed operands. It records the chosen predicate and the order
of its arguments in the result. A missing PartialEquiv blocks both
`==` and `!=`. A missing PartialOrder blocks the four order operators.
`===` always denotes identity. [LogicalScalar](LogicalScalar.lean)
instantiates the relations for Nat, Int, Bool and both families of
bounded integers. [LogicalCarrier](LogicalCarrier.lean) checks the order
parents and member bodies, including the separate Equiv entry required
by TotalOrder. The proofs quantify over all logical values.

Only an identity supplies endpoints to the replacement step. The proof of
that identity transports a fact or a dependent value. A biconditional
supplies two implications. For an Equiv relation, preserving every
predicate is equivalent to satisfying ExactEquiv. Even on an exact type,
a proof of the identity is what justifies replacement. The judgment
leaves individual strategy steps and proof search to their own rules.
[LogicalCases](LogicalCases.lean) includes two sorted lists with the same
members and different lengths, and the selected predicate for Flag that
relates both variants. The ledger maps all 19 fixtures tagged
`logic.eq.equiv` to their resolved comparison obligations.

### Logical conditions and deciders

[DecisionFact](DecisionFact.lean) takes a proposition, a boolean and
evidence that the boolean is true exactly when the proposition holds.
[LogicalIf](LogicalIf.lean) forms two contexts, each with its own boolean
equation. Exactly one holds under any interpretation. A recognized
decision also gives the corresponding proposition or its negation, named
if requested. An alias can expose the same fact in either orientation
once its bit is known. Extraction preserves the whole proposition. An
ordinary call of the underlying function needs its correctness proof to
obtain that fact. [DecisionCases](DecisionCases.lean) and the clause
index cover the conditional and decision obligations in 13 fixtures.
They leave subsequent search, checking of borrows and closure typing to
the rules for those operations.

[ClassicalGuard](ClassicalGuard.lean) reads the single assumption in
[the trust model](../../../design/TRUST.md) as a parameter. Its answer
agrees with every proved decision. Only the separate proof that such
an interpretation exists uses Lean's classical choice. The transformation
tests audit this boundary across all six modules. A finite demand tree
represents a strategy with ordinary inputs already evaluated. Its run
fails this check exactly when it asks for a classical value. A classical
query on an untaken path therefore has no effect on that run.

[DeciderReach](DeciderReach.lean) considers every syntactic call,
including untaken paths, in a finite graph of resolved function names.
Removing repeated visits bounds the search without excluding recursive
definitions. [DeciderSignature](DeciderSignature.lean) checks just the
resulting signature. For each forbidden use the summary records one
actual path if any exists. The model reports the first such path in
call order and prefers a classical use when both bans apply. Those
choices select a diagnostic without imposing an order on Proverb.
The proof function's signature is independent. A computation located
in an admitted body never needs a classical answer. The ledger maps
the other five fixtures to these judgments. Constructing the graph,
selecting deciders and the full semantics of strategies are separate
obligations.

### Deciding logical identity

[DecidableMember](DecidableMember.lean) checks a resolved
`std::logical::DecidableEq` declaration. It needs the Logical parent, the
typed boolean function and the checked proof for that function. The
combined check also excludes both forbidden uses through the signature.
Any two admitted entries agree as functions, by their proof and boolean
extensionality. This says nothing about the syntax of their bodies.
An absent bound still blocks an abstract call. At a visible entry, the
branch facts express identity and disequality. A separate ExactEquiv
proof lets the same bit decide the chosen relation.

[DecidableLibrary](DecidableLibrary.lean) defines primitive entries
directly by their prelude operations. Int uses decidable integer identity.
[DecidableTuple](DecidableTuple.lean) compares heterogeneous components
and checks every entry and the arity bound. List uses the same field
comparison recursion as structural equality. Option and Result take
entries on the logical payload models, independent of runtime Eq.
[DecidableCases](DecidableCases.lean) covers all six decided fixtures,
including the generic lemma specialized to open Nat arguments, nested
tuple computation and a comparison that ignores the second field.
The choice audit also covers these four modules. The clause ledger
keeps the form table, opening of functions and derive rules separate.

### Deriving a decision of identity

[DecidableRequest](DecidableRequest.lean) reads a resolved struct or
enum. It rejects a missing field decider, dependence of a data field's
type on earlier fields, and an occurrence of Self inside a field type.
A direct recursive child is allowed. Each parameter mentioned by
compared fields needs a bound on the logical type, or on its model for
a structural model derive. The plan lists the first occurrences from
ordinary fields followed by any further parameters of direct Self.
This order is a deterministic representation of the required set.

[DecidableDerive](DecidableDerive.lean) computes recursively on the
same finite sums and products used for ExactEquiv. Its truth theorem
characterizes the variant and every field. On exact field relations it
also proves agreement with the generated relation. A predicate over
the whole data tree represents the joint obligations of all proof
fields. This permits dependencies on earlier data without inspecting a
proof. The proof rule for eliminating witnesses remains separate.

[DecidableInstance](DecidableInstance.lean) checks the bounds at the
chosen site, reads all field entries and passes the generated pair of
members through ordinary installation. Signature safety is a separate
premise for written and generated members alike.
[DeriveDecisionCases](DeriveDecisionCases.lean) covers the four fixtures,
including the recursive tree, a number with a proof of its bound, and
the distinction between a proposition field and a proof field. The
axiom audit excludes classical choice throughout these four modules.

### Selecting a decision for each form

[DecisionForm](DecisionForm.lean) describes the forms in RFC 0113 at the
point where the operands have types, names have been resolved and any
explicit unfolding or range decomposition has supplied its body. A site
identifies an expression in that tree. The resolver supplies the local
evidence for a site under a list of assumptions. An empty alternative
stands for elimination of an impossible case. It has no result to check.

[DecisionAtom](DecisionAtom.lean) selects a primitive, an identity
method, a predicate method or a range bound. [DecisionScan](DecisionScan.lean)
retains the tree and all selections. The proof of `all_parts` relates
the existence of that program to the recursive premises for **every**
subformula. Even an untaken branch needs a decision. On failure the
scan names the first offending site in source order. A read or call
lacking an ordinary proof gives P0312. Absence of a method gives P0325.
Other valid schedules can identify a different failing site.

[DecisionPrimitive](DecisionPrimitive.lean) proves the laws of numeric
chains, boolean comparisons and equality at an abstract type.
[DecisionLogic](DecisionLogic.lean) lets the right operand depend on the
actual proof supplied by the left. [FormCases](FormCases.lean) uses
that proof to index a list and proves the result agrees with optional
indexing for all inputs. Disjunction needs the opposite polarity.
Equivalence supplies neither fact.

The local resolver leaves the derivation of ordinary evidence to the
surrounding rules. Generation consumes the resolved form as described
below.

### Core replacement and plain fields

[ReplaceFlow](ReplaceFlow.lean) evaluates the new operand, then asks
for the place in the resulting context. [ReplaceGate](ReplaceGate.lean)
needs a whole, sized, nonlogical target, write access and conversion in
that context. [ReplaceCore](ReplaceCore.lean) instantiates access and
writeback with Core. This restores a selected variant before writing
its payload, rules out a dependent path and invalidates variant knowledge
even at another potentially overlapping index.

[ReplaceAgreement](ReplaceAgreement.lean) proves the exact equivalence
with the chapter 13 replacement judgment assuming agreement on this
input's operand, place and conversion premises and the ordinary write
context. It also proves uniqueness of the resulting type, term and
store. The [literal witness](ReplaceWitness.lean) supplies those local
premises for a Boolean assignment given the same-type conversion.
[Other cases](ReplaceCases.lean) exercise the independent failure modes.
[ReplaceHome](ReplaceHome.lean) transfers the old holdings to the result
without a drop. It preserves the number of occurrences of every token,
even when the terms at the two homes coincide.

[ReplaceForm](ReplaceForm.lean) compares the literal translation row
in chapter 14 with the special case for plain fields in chapter 13.
The plans disagree exactly on initialized plain locals and field paths.
[ReplaceEmpty](ReplaceEmpty.lean) shows why simply issuing `:=` on
the old whole field would fail. Establishing vacancy is an obligation.
The proof does not add a Core statement for it. See the
[open question](https://github.com/nikhilgarg28/proverb/blob/grounding-design/issues/plain-place-lowering.md)
for the existing use of `clear`. The conflict in the interaction register
concerns the shape of generated code. Both readings give the same
new cell value.

The [axiom checks](../TransformationTests.lean) audit the generic
decisions separately from the existing Core definitions. The latter
depend transitively on classical choice through ordered string lookup.
The new bridge modules may inherit it through Core, the existing
access, retention and write proofs, and the listed String instances.
Their other direct dependencies are checked. The ordinary axiom
audit on all typed bindings remains in force.

### Part writes and assignment

For a whole array `a`, which facts about `a[..]` hold after an exclusive
loan? The answer depends on which version they describe.

1. [Projection](PartProjection.lean) checks the bound proof against the
   resolved parent. [Coverage](PartCover.lean) compares the two resolved
   terms directly. A local holding the literal upper bound qualifies.
   A term with the same numerical value need not. [Substitution](PartContent.lean)
   into a contract cannot turn an ordinary range into a covering range.
   [Endpoint values](PartWidth.lean) fit the target whenever the bounds
   hold. The separate [operand width question](https://github.com/nikhilgarg28/proverb/blob/grounding-design/issues/core-index-widths.md)
   keeps the full Core element rule open.
2. [Permitted uses](PartAccess.lean) distinguish a copy from a move,
   a loan from an exchange and a borrowed enum case from a slice.
   [Stack data](PartStack.lean) additionally needs definite writes to
   every cell a read might observe. A dynamic write preserves the set
   of known initialized cells but can change values in it.
3. [Writeback](PartWrite.lean) follows fields, elements and ranges in
   order and reconstructs the parent from the inside out. A dependent
   field at any level first requires opening. The two sides of a
   [Merged place](MergedEffect.lean) invalidate one another. A
   [terminal covering range](PartReturn.lean) introduces an array
   snapshot, so the callee's final slice and the [next loan](PartLoan.lean)
   use the very same element list.
4. [Freshness](PartState.lean) and [historical facts](PartHistory.lean)
   apply across any number of writes. Extending an interpretation at
   the new name preserves old predicates for every possible value at
   that name. A sibling that was untouched still projects to the old
   term. The [example proofs](PartLoanCases.lean) distinguish lack of
   a direct term match from proof that two values differ.
5. [Exchange](PartExchange.lean) returns the old element and preserves
   all other positions. [Assignment](PartInstall.lean) installs first.
   [Cleanup](PartCleanup.lean) validates the old value's destructor in
   the updated store. A missing need rejects the assignment. An open
   record without its own destructor uses the initialized fields in
   declaration order. A written destructor needs the whole old value.
   The machine proof consumes the authorization to write for each
   possible rest of the books. Establishing that authorization and
   evaluating the source expressions precede this judgment.

These are judgments over typed places, supplied contracts and resolved
operands. The witnesses project the facts at issue in the examples.
Checker correspondence and full program execution are separate work.

### Character boundaries and text search

A [boundary](TextPoint.lean) splits valid bytes into two encodings.
All positions are byte offsets. A valid prefix within the input is
necessary and sufficient. For an offset strictly within the input,
the [first-byte theorem](TextLead.lean) gives an equivalent local test.
It excludes every continuation byte, including those of four-byte scalars.

[Text slicing](TextInterval.lean) consumes evidence for the written
endpoints and for their order when both are present. The plan has
only the region, adjusted offset and byte count. The same judgment
constructs a valid text view. [Character decoding](TextRune.lean)
starts at any nonterminal boundary. Its result is the unique character
and width satisfying the postcondition, with the subsequent boundary
and byte interval proved on the original text.

[Search](TextFind.lean) compares a logical byte interval with a scalar
encoding. The match itself implies both endpoints are boundaries.
This avoids requiring a source slice to be legal before establishing
the boundaries. The first successful occurrence is minimal among all
natural positions. Failure excludes every occurrence. The two attributed
RFC 0028 cases exercise the [quantifier syntax](TextBinder.lean) alone.
[Separate examples](TextCases.lean) include splitting at the first
equals sign after a multibyte character, decoding a four-byte character,
rejecting reversed and interior cuts and distinguishing precomposed
and combining spellings. [Comparison and hash events](TextCompare.lean)
inherit the byte slice operations, with no assumption that unequal
sequences give different traces.

### Unsized places and text

Start with [place formation and uses](ViewOrigin.lean). A slice or
text place is never a value, even when its elements are copyable.
A `Static` can yield a shared place under the [RFC 0052
amendments](../../../spec/52-proposed-static-data.md). A library
handle, once admitted, can supply a held place. The [type argument
counterexample](ViewReference.lean) concerns the earlier question
of whether that handle can be formed. Under the literal closed list in
RFCs 0052 and 0049, no admission relation permits chapter 10's
`Ref<k, [u8]>`. This leaves formation open on [the design
companion](https://github.com/nikhilgarg28/proverb/blob/grounding-design/issues/unsized-reference-arguments.md).
No reference exception has been installed.

A [snapshot](ViewSnapshot.lean) records an arbitrary list and a proof
that its element count fits the target word. Every version in a write
history has the initial length. The [range proof](ViewRange.lean)
identifies each element at its translated position, proves that
a range exists exactly at ordered endpoints within the input, and
shows that splicing back a changed range preserves the original extent.
[Length observation](ViewLength.lean) reads the same count, counts
bytes for text and uses the type bound for arrays. The separate
storage-size rule is still needed even when the element count fits.

The [UTF-8 decision](ViewDecode.lean) is proved equivalent to the image
of the standard encoder. The guessed scalar need only be correct on
canonical encodings. Re-encoding the entire candidate checks every byte.
[Scalar validity](ViewScalar.lean) connects the character domain to
the earlier [Core predicate](Character.lean) and the unconditional
[Copy leaves](CopyDepth.lean). Four base-256 digits recover every code
point, independently of how many UTF-8 bytes are needed.

[Producing text](ViewText.lean) requires evidence even for a valid
byte slice. The runtime test supplies the evidence on success. The
library byte view preserves both region and offset and only permits a
shared borrow. [Editing text](ViewEdit.lean) requires an operation
that preserves validity and byte length on its full domain. A byte
assignment is forbidden even if that particular edit would be safe.
The [cases](ViewCases.lean) include changing `é` to `ok`, a last-index
proof for any nonempty slice, writes through a subrange and the
observations of the nested-view programs. The shared packet accessor
fails on its mode before the slice operation in the negative case.
These witnesses do not decide the formation of the enclosing handle
or run the source checker.

### Generating join parameters

[JoinBridge](JoinBridge.lean) takes a source merge from resolved arms
through source availability checks and emission to admission of the
resulting Core block. Its output retains the generated declaration,
the ordered jumps and the checked state. A source rejection is distinct
from a failure checking an argument in Core.

* [JoinOrigin](JoinOrigin.lean) reads a single event history per arm.
  The same writes determine the regions to list and the facts to forget.
  [RFC 0132](../../../spec/132-proposed-loop-writes.md) excludes a path
  that returns before the merge. The kept binding clause still says
  assigned in some branch. A returning arm can mark a binding but supplies
  no jump. A merge without arriving paths has no continuation.
* [JoinCandidates](JoinCandidates.lean) proves the set of common facts
  has a finite enumeration. It includes propositions available on entry
  or introduced on an arm. Filter by exact agreement, scope and current
  versions. Emit one parameter per surviving proposition in first
  occurrence order in the input histories. This fixes the numbering
  independently of the order in which obligations are solved.
* [JoinSaved](JoinSaved.lean) finds writes since the most recent assignment
  of each kept entry, including pending writes on entry. If any arriving
  path has an intervening write to a read, pass that read's saved value on
  **every** jump. [JoinParameter](JoinParameter.lean) puts these arguments
  before the proofs that use them. Substitution gives each proof exactly
  its earlier values and the current values of its unchanged reads.
  See [M1-507](../../../issues/chapter13-migration-expectations.md) for the
  difference between an ordinary join and a loop head.
* [JoinSignature](JoinSignature.lean) emits the place, historical, named
  and anonymous slots. [JoinSource](JoinSource.lean) checks whole-local
  use histories after a mixed move and excludes inaccessible content and
  current facts. [JoinSend](JoinSend.lean) instantiates the same slots on
  every arriving edge. Core infers the same states as the source phase.
  Every common proposition has a fixed position and a checked argument there
  on every incoming edge. The proofs at that position can be different.

The input includes resolved result identities, snapshot and projection
terms, binding templates, available evidence at each site, source order,
all subsequent whole-local use histories and the layout assumptions of
[Core joins](#core-joins-and-loop-headers). The caller supplies the ordinary
argument judgment. Evidence discovery and parsing are outside this step.
[JoinHistoryCases](JoinHistoryCases.lean) exercises both phases, including
deliberately sending a stale argument.

All 66 decided files attributed to `elab.join` have witnesses at their
relevant boundaries. [JoinRepeated](JoinRepeated.lean) covers nested
and private facts. [JoinResultCases](JoinResultCases.lean) compares
resolved reconstructions, including wrong tags and wrong payloads.
[JoinPermissionCases](JoinPermissionCases.lean) checks whole-record
transfers. The helper in one negative loop case lacks `Abort`. The exit
comparison is also checked in isolation. [JoinBlockCases](JoinBlockCases.lean)
projects the proposed labeled blocks onto existing merge decisions.
The witnesses do not certify whole-file execution. The unresolved
[nested dependency](https://github.com/nikhilgarg28/proverb/blob/grounding-design/issues/join-nested-dependent-field.md)
keeps the field clause open.

### Core joins and loop headers

[Chapter 13](../../../spec/13-core.md) gives a join two kinds of
parameters. Each listed place names content. Each logical parameter has a
type that may read those names. A jump supplies the contents and arguments
at *that jump*. The continuation sees the names and types alone.

* [JoinRegion](JoinRegion.lean), [JoinCover](JoinCover.lean),
  [JoinTarget](JoinTarget.lean) and [JoinReach](JoinReach.lean) compute the
  list from resolved write paths. Exclude paths that do not reach this
  point. Use back paths for the loop top and include exit paths after the
  loop. Stop at an element, range, variant payload or Merged boundary.
  Emit the outermost requested regions in declaration order.
  [JoinCoupling](JoinCoupling.lean) and [JoinSeparation](JoinSeparation.lean)
  prove that each emitted root gets its own name and no two overlap.
* [JoinHead](JoinHead.lean) checks snapshot types, dependent prefixes and
  scope. [JoinSubstitute](JoinSubstitute.lean), [JoinArguments](JoinArguments.lean)
  and [JoinJump](JoinJump.lean) read whole contents and check exactly the
  declared arguments from left to right. A later type can read an earlier
  argument. [JoinBoundary](JoinBoundary.lean) requires all jumps to pass.
  [JoinFrame](JoinFrame.lean) compares type and access, then compares
  untouched fields at the first unaffected paths in the record tree.
* [JoinState](JoinState.lean), [JoinRows](JoinRows.lean) and
  [JoinChecked](JoinChecked.lean) infer the shape for each local from the
  incoming edges. Cleanup has already run. A remaining split between whole
  and moved is legal only for an owned unborrowed plain local, and never
  at the loop top. Identical opened shapes may meet at a join. A loop exit
  excludes them. [JoinPiece](JoinPiece.lean) gives a remaining whole piece
  a fresh symbol indexed by its path and snapshot type.
* [JoinView](JoinView.lean) and [JoinResume](JoinResume.lean) describe what
  the continuation can observe. A read below a listed place projects from
  the fresh name. A read above listed fields sees replacements in the old
  record. An untouched sibling retains its old term.
  [JoinLoop](JoinLoop.lean) checks the entry and every continue against
  the header and every break against the exit. Transfers targeting an
  enclosing loop remain pending. [JoinSynthesis](JoinSynthesis.lean)
  checks the body once on entry and uses its actual transfers. The proof
  shows that closing the loop preserves the interface used for that check.

[JoinCases](JoinCases.lean), [JoinLoopCases](JoinLoopCases.lean) and
[JoinTargetCases](JoinTargetCases.lean) include all five linked join
examples and both loop examples at their resolved boundaries. They also
exercise bad argument positions, unavailable reads, nested transfers and
an assignment that happens to restore a field's old value. Its old proof
still cannot justify the current version.

Inputs assume unique resolved names and labels, an exhaustive place
inventory, coherent projections, known field dependencies and all reaching
edges with ordinary cleanup applied. Ordinary term and statement judgments
are stage parameters. No executable checker is a premise. The loop rule
uses two unambiguous signatures. Handwritten [overlap](https://github.com/nikhilgarg28/proverb/blob/grounding-design/issues/join-overlapping-places.md)
remains a formation question for the join rule. The source listing for a
[nested dependency](https://github.com/nikhilgarg28/proverb/blob/grounding-design/issues/join-nested-dependent-field.md)
still needs a decision about the effective write and preserved outer fields.

### Contracts at block and branch exits

[RFC 0135](../../../design/rfcs/0135-contracts-as-parameters.md)
sends entries with the last expression. These judgments start with
specialized entries in declaration order, canonical earlier-binder keys,
resolved public labels and fresh result identities. At each block exit
the input supplies the active loans ending here, the local names and keys
going out of scope and the ordinary priority order of empty using places.

* [TailEntry](TailEntry.lean), [TailRefill](TailRefill.lean) and
  [TailBlock](TailBlock.lean) substitute the result, claim an exact
  vacancy before an outer name can bind it and route every entry once.
  Any entry that stays is unavailable to *all* later exports. This handles
  dependencies through other entries without a second pass. A residual
  whole linear value has no cleanup plan.
* [TailCompare](TailCompare.lean), [TailJoin](TailJoin.lean) and
  [TailColumns](TailColumns.lean) compare proofs and other entries
  separately after substitution. Each retained column agrees in order,
  multiplicity, mode and type on every reaching edge. A write overlapping
  a read prevents agreement with another arm. A sole reaching arm has
  no other arm to compare with. Visiting a branch twice or checking the
  branches out of order leaves the first source arm and its layout fixed.
* [TailBody](TailBody.lean) traces a resolved site to the enclosing
  function. The last arms give separate return obligations. A loop,
  labeled block, try block or closure interrupts that path.
  [TailBind](TailBind.lean) and [TailPipeline](TailPipeline.lean)
  feed the ordered list to ordinary positional or sparse alignment.
  [TailFact](TailFact.lean) proves that replacing a hidden local by a
  checked equal term preserves the interpretation of an anonymous fact.
  The ordinary exit table decides which propositions remain common.
* [TailCases](TailCases.lean) covers all six block and eight branch
  examples. [TailControls](TailControls.lean) varies writes, sparse
  captures, list order, access ends, vacancies and return barriers.

The branch list is a **candidate**. [TailGate](TailGate.lean) checks
that each dependency refers to an earlier surviving binder before the
candidate can count as scoped. [TailDisputes](TailDisputes.lean)
demonstrates the case where the permission lists disagree but both
proof lists mention the same permission. There is no agreed policy
for exposing the other proofs in this case or for choosing a public
label when declarations disagree. See the
[open questions](https://github.com/nikhilgarg28/proverb/blob/grounding-design/issues/contract-join-bindings.md).
The branch rule remains open. The block rule takes the resolved
branch list and label map as premises. No source checker correspondence
is assumed.

### Conditional contents of written places

[JoinValue](JoinValue.lean) captures the condition at the branch
point. The jump stores supply each place's content at the two jumps.
[JoinValuePlan](JoinValuePlan.lean) emits equations in the supplied
canonical place order. [JoinValueTruth](JoinValueTruth.lean) proves
that substitution at the taken jump satisfies all equations together
and that the equations determine the selected contents.
[JoinValueSchedule](JoinValueSchedule.lean) distinguishes a predecessor
which has yet to be examined from a branch which already left.
[JoinValueAvailable](JoinValueAvailable.lean) relates emission to the
ownership join.

[JoinValueCases](JoinValueCases.lean) follows
[M1-506](../../../issues/chapter13-migration-expectations.md) and the
[dependent pair decision](../../../issues/dependent-pairs.md).
Introducing a new result binding writes no existing place at either
jump. The maximum example has true mathematical bounds. Neither bound
is an identical fact supplied on both branches. The reversed example
also has a counterexample. The positive controls use an existing place
and explicit evidence on both edges. This checks the facts available
at that boundary, independently of later proof search.

### Availability at joins and ownership in match arms

[ArrivalShape](ArrivalShape.lean) compares the whole initialization tree
at a fixed place. [ArrivalMerge](ArrivalMerge.lean) distinguishes an
unreachable continuation, identical shapes, an owned local that needs
normalization, a linear obligation and a shape mismatch.
[ArrivalPlan](ArrivalPlan.lean) emits one static action per incoming
edge. [ArrivalCalls](ArrivalCalls.lean) checks each call in its own
permission environment. [ArrivalCleanup](ArrivalCleanup.lean) exercises
the two breaks in the [loop exit report](../../../issues/loop-exit-moved-on-one-path.md).
[ArrivalAccess](ArrivalAccess.lean) checks later uses after loss.
[ArrivalStack](ArrivalStack.lean) checks each resolved component on
each way into an assembly label.

[MatchPlan](MatchPlan.lean) separates bound payload parts from the
unbound parts dropped at arm exit. The open container for cleanup
represents just the leftover parts, with no parent destructor or
reconstruction. [MatchChoice](MatchChoice.lean) commits only after a
successful guard. [MatchLinear](MatchLinear.lean) excludes abandoning
a linear component. [MatchArrival](MatchArrival.lean) proves agreement
of constructor arms for a nonplain scrutinee with a binding arm,
assuming fallthrough with no restoration.

Both rules remain open. The [generic enum example](../../../litmus/core-case-consume/generic-enum-matched.reject.prvb)
expects rejection at the merge. Both candidate judgments accept the
merge and reject later reuse. A bare wildcard keeping a nonplain
scrutinee for a nested match is a different question. [MatchCases](MatchCases.lean)
checks both readings. The stack excerpt requires a plain head for its
comment to hold. [ArrivalModels](ArrivalModels.lean) separates three
failed postconditions from successful shape checks. The examples are
semantic projections, including explicit counterexamples to stale
expectations. Their presence in the ledger does not settle the disputes.

### Which writes make a loop forget a fact

[WrittenTrace](WrittenTrace.lean) records whole effect histories without
knowing the proposition under review. A path has a destination and can
take arbitrarily many laps of a nested loop. The
[finite analysis](WrittenBlock.lean) keeps just the destination and
whether any write overlapped a read of this particular proposition.
Every history has its projected result and every reported result has a
history. A [single dirty lap](WrittenRepeat.lean) suffices to represent
all repetitions that lose the fact. It cannot manufacture an exit.

[WrittenStatus](WrittenStatus.lean) distinguishes an unreachable point
from loss and preservation. Entry follows the head of a `for`. The top
precedes the condition or next item. A break can change the result after
a loop without affecting the top or the start of `else`.
[WrittenBridge](WrittenBridge.lean) relates actual paths to place
versions and the earlier join table. [WrittenCarry](WrittenCarry.lean)
still checks the entry of every assigned kept binding.

[WrittenLoopCases](WrittenLoopCases.lean) and
[WrittenExtra](WrittenExtra.lean) cover the 19 linked examples,
including old evidence versus fresh evidence from the false test.
Additional controls cover cleanup, propagation, labels, field paths
and divergence. These are resolved control trees with canonical places,
loan destinations, crossed scopes and transfer targets. This proof
does not extract them from source or establish a compiler correspondence.

### Elaboration of kept loop parameters

[CarryFlow](CarryFlow.lean) derives the assigned keys from the writes on
each resolved path. Select a binding precisely when it was declared outside
the loop and some path assigns it. An assignment on a path leaving the
loop still counts for selection. On a path back to the top the last write
wins. If there was none, pass the loop parameter itself.

[CarryLayout](CarryLayout.lean) emits one column per selected declaration,
in declaration order. Each column holds its type at the supplied header,
the entry term and one argument position per source edge. An edge away
from this top has an empty position. [CarrySchedule](CarrySchedule.lean)
proves that visiting the edges in any order, even with repetitions, gives
the identical columns in the original positions. Reading a header template
in a valid incoming store recovers the argument's actual type.

[CarryGate](CarryGate.lean) checks the same premises as the source loop
invariant. The model checks the entry first. This chooses a justified
diagnostic when faults coexist. Given a valid entry, a stale argument on a
back edge produces `notReestablished`. [CarryHistory](CarryHistory.lean)
derives that rejection from a write overlapping a saved read.
[CarryPermission](CarryPermission.lean) connects typed permission transfers
to the same columns without losing their identity or any index.

[CarryCases](CarryCases.lean) includes the two indexed-element examples,
two bindings with distinct terms, an untouched declaration, a repeated
inspection of an edge and a chain whose cursor changes. The stage begins
with resolved paths, stores, normalized templates and listed places. The
output is the logical parameter and argument part of the loop. Producing
the entire enclosing Core statement is a separate obligation.

### Kept proof declarations and uses

[KeptProofProgram](KeptProofProgram.lean) composes a mutable declaration,
its initializer, each path and the common continuation before a use of the
binding. An annotation is required for a proof carried across iterations,
following chapter 5. The unannotated `itself(xs[at])` example has a branch
join. For this local case [KeptProofInit](KeptProofInit.lean) recovers a
template from the typed initializer's current reads. It proves the inverse
for arbitrary resolved expression trees. Whether the declaration crosses
an iteration is supplied by loop analysis.

[KeptProofSupply](KeptProofSupply.lean) checks formation and then the
assignment, even if no later use asks for the proof. An out-of-bounds
read cannot form the proposition. A named stale proof fails even when a
hole would find a current proof. These stages take ordinary formation,
typed terms and proof search as inputs. In the examples finite tables
provide the statements justified at each point.

[KeptProofHistory](KeptProofHistory.lean) proves an exact test for using
a saved proof at the current versions. No write since its last assignment
may overlap a place read by the requested proposition. Saving the same
runtime value again still advances the version. At a branch join every
assignment must check. Only arriving paths run the continuation. A stale
proof may arrive if it is refreshed before use. If no path arrives there
is no fact to export.

[KeptProofArms](KeptProofArms.lean) checks both projections of a conjunction
after a write changes one component. The unchanged component survives on
both arms. Neither the full proof nor the overwritten part is current.
The loop back edge uses the same named-proof test. A loop postcondition
has its own obligations on exits, shown in
[KeptProofGives](KeptProofGives.lean). All 33 linked examples have witnesses
at these boundaries. Source resolution, lowering and the construction
of search evidence have their own obligations.

### Kept permissions and explicit transport

For `logic.kept.deed`, the assignment input has a declared template, current
versions of its reads, and an incoming ownership slot. The output holds
the same identity at the declared type and empties the source. Neither
a hole nor an already moved value can supply it. The general loop stage
applies this check on entry and on each path back to the top. The
`Chain<T>(cur)` witness advances the cursor and checks the remainder
against the new cursor. A stale or missing remainder fails.

The two forms of index equality have separate inputs.

- [KeptDeedIndex](KeptDeedIndex.lean) and [KeptDeedCheck](KeptDeedCheck.lean)
  model the chapter 8 permission rule cited in chapter 5. For matching
  heads and arities they submit exactly the differing index pairs to the
  local equality judgment. [KeptDeedTerms](KeptDeedTerms.lean) proves
  recovery from a common table of versioned terms, so numbering cannot
  identify different reads.
- [KeptDeedTransport](KeptDeedTransport.lean) models ordinary structs under
  chapters 80 and 120. The written `by` steps must reach the entire target.
  [KeptDeedWritten](KeptDeedWritten.lean) proves the older index check then
  needs no holes, even in an empty context. Changing the asset alone works
  with one proof. Changing the share value too takes another proof. See
  the [source diagnostic task](../../../issues/kept-permission-transport.md).

The boundary supplies resolved slots, normalized non-index types, declared
templates and the evidence for each selected position. Selecting among
repeated arguments and constructing equality evidence remain separate
questions. These are judgments over typed inputs, with no claim of
source checker parity.

### Loop exits and kept bindings

The primary rules here are [the condition-false exit and loop
induction](../../../spec/05-logic.md#proofs-that-are-kept).
The end of [chapter 40](../../../spec/40-proposed-loop-exits.md#revised-rules)
explicitly refers back to chapter 5 under RFC 0155. This supersedes the
older restriction on using the negative guard outside `else`.

* `JoinFactWhile.every_exit` gives the exact condition for having the full
  negative guard after the loop. `LoopExitUse.used` composes the live table,
  subsequent version checks and the selected proof request. Reordering
  edges cannot change the decision or its failure reason.
* `LoopExitGuard`, `LoopExitGoal` and `LoopExitOrder` give separate signed
  Boolean and comparison judgments. Each deduction in the fragment is
  sound for every valuation satisfying the available facts. No case
  enumeration over unknown atoms is needed. `LoopExitGives` checks a
  postcondition on each arriving path before the join. Thus the two
  breaks can establish different sides of one disjunction.
* `LoopExitBindings` collects assigned bindings in declaration order.
  Assignment on a path that returns still triggers the entry obligation.
  Only paths targeting this loop top have to establish the template for
  the next iteration. Assignment evidence is a parameter for each
  binding. `LoopExitKept` and `LoopExitCarry` specialize this interface
  to versioned proof values and prove exactly when a later write makes
  the last assignment stale.
* `LoopExitCases`, `LoopExitOrder`, `LoopExitPromises`, `LoopExitEarlier`,
  `LoopExitIterations`, `LoopExitLocals` and the prior join examples cover
  all 48 cases linked to `logic.facts.loop-exit` and all 33 linked to
  `logic.kept.loop`. Some exercise earlier failures or local assignments.
  In `kept-fact-not-reassigned` there is no assignment to the binding.
  The old bound fails to survive the back edge, and the remaining exit
  comparison alone cannot prove equality. This establishes the semantic
  failure without prescribing the compiler's choice of diagnostic.

These are judgments on resolved paths, targets, checked assignment sites
and evidence. The proof fragment only answers requests from its stated
sources. It does not decide every proof hole or check arbitrary raw
programs. Permission-specific evidence and general proof generation have
their own obligations.

### Facts on arriving paths

`JoinFactLoop.stage` takes resolved edges and produces either no continuation
or a table of exact propositions over the join parameters. `JoinFactWhile.through`
connects a successful lookup to membership in that very table.
`JoinFactLoop.independent` proves that reordering edges or visiting an edge
again changes neither the top of a pass as observed by any fact nor the
final result. There is no assumption about which branches actually run.

* `JoinFactFresh` and `JoinFactPath` relate availability to captured read
  versions. A condition, pattern or new assignment fact can survive an
  unrelated write. An overlapping write invalidates it until reestablished.
  Checked invariants also survive the trip back to the loop top.
* `JoinFactMerge` intersects just the arriving paths and excludes names out of
  scope. `JoinFactWhile.every_exit` includes the entire negated condition,
  accounts for subsequent writes in `else`, and requires agreement from
  every arriving break. It does no logical inference at a merge.
* `JoinFactExamples` has all seven cases of `logic.facts.exits`. The range
  example transports a branch comparison through the copy while the local
  range statement stays inside the loop.

The inputs already identify targets, names, assignment facts, implicit
writes, kept proofs and checked postconditions. Constructing those inputs
from source and using the resulting table to solve a proof goal are
separate obligations. The broader set of `logic.facts.loop-exit` examples
includes both.

### Statement results and deliberate discard

[StmtGate](StmtGate.lean) applies the replacement in accepted chapter
146 to a running `e;` before specialization. A generic `T` fails even
for a caller that instantiates it with unit. Unit, never, proof and
proof-only tuple results pass this gate. The expression still owes all
ordinary linear and cleanup checks. In logic code the older discard
rule still applies.

[StmtCheck](StmtCheck.lean) composes that choice with the [path
judgment](StmtPaths.lean). A non-tail block without a semicolon must give
unit on every normal path. A tail forwards every result. [StmtFinish](StmtFinish.lean)
checks the continuation and the absence of a required result after a
final semicolon. The statement rule takes typed paths as input. It does
not compute reachability from the source syntax.

[StmtRun](StmtRun.lean) sends the state after evaluation to cleanup and
retains the call's versioned facts. The wildcard in `let _ = x;` leaves
a variable in place. [StmtBinding](StmtBinding.lean) checks the distinct
effect of a named binding such as `_gone`. [StmtBlock](StmtBlock.lean)
checks scoped uses and exports of proof components after elaboration.
[StmtMixed](StmtMixed.lean) projects the mixed-block examples onto these
operations. Full join and loop propagation remain open.

[StmtRelay](StmtRelay.lean) proves that ignoring a proof and borrowing
the same share again leaves the permission available and passes the
erased call graph check. The accepting charter example lives on #951.
The P0300 implementation limitation is tracked separately there. These
proofs do not establish compiler parity.

### Authority on foreign entry

Start with a selected function and its complete resolved signature.
[EntryRequirements](EntryRequirements.lean) separates by-value roots from
thread loans. [EntrySignature](EntrySignature.lean) traverses the whole
parameter and result tree, including private fields. The C value layout
check has its own rule. [EntryBody](EntryBody.lean) gives the ordinary
body judgment exactly the declared context. Propositions in `gives` are
goals for the body and facts for Proverb callers. They never enter the C
prototype. An explicit guard can establish a proof for an internal call.

[EntryRoute](EntryRoute.lean) distinguishes the designated launcher and
test harness, defined externs including callbacks, and other functions.
Calling any of them from Proverb still requires ordinary discharge.
[EntryIssue](EntryIssue.lean) checks the exact grant at the private
construction site. For a foreign invocation the trust table separately
requires authority for every listed item. The model takes that premise
from the caller. It cannot check foreign code. Even after arbitrary
duplications every root in the batch has that authority.

[EntryHistory](EntryHistory.lean) indexes batches by their position in a
proof history. Repeating a call gives the same kinds in the same order
with fresh occurrences. Positions have no runtime representation.
The simulation lemma covers the five independently supplied root kinds
given their resolved identities. It excludes any roots merely lent to
the simulation by its caller.

[EntryExamples](EntryExamples.lean) covers all seven entry packages and
eight extern cases under the companion RFC 0187. These sets overlap.
The two rule reviews remain open on the base branch with its disputed
rejection. The combined audit requires the exact replacement files and
the revised text. It checks semantic projections independently of compiler
or interpreter correspondence.

### Phantom enum layout

[The owner decision](https://github.com/nikhilgarg28/proverb/blob/grounding-design/design/rfcs/0186-phantom-enums.md)
ties declaration eligibility to layout. `EnumMarker` checks every field
of every variant, the number of declared variants, the explicit
representation and the derive request. `EnumLayout` assigns the empty
layout to an admitted derive and leaves unmarked types to ordinary
layout. For any possible variant index of a marked runtime enum, any
branch selector returns the answer for index zero. An empty declaration
has no such index. `EnumExamples` covers the five new boundary cases.

The older text omits the representation and variant count restrictions.
The ledger credits whole-rule coverage only in the presence of the
accepted amendment, its exact text and all seven decided examples.

### Erased functions and Phantom values

`ElideClass` checks the field and tag conditions at a known representation.
`ElideSlots` projects the complete parameter and result lists. A direct
borrow of a Phantom value vanishes in a parameter or a needs entry. A
stored pointer remains. No new form of source-level storage is implied.
The enum premise is checked as described above.
The model proves why two variants with identical empty representations
cannot support a runtime test distinguishing them.

`ElideBody` and `ElideGraph` operate on resolved declarations. The input
contains every alternative, every implicit release including fields of a
supplied drop, and every resolved implementation. The policy supplies
the marked trait requirements and trusted allowlist. `ElideReturns`
uses strict ranks on the call graph to construct finite derivations for
all deletions. A trusted leaf needs an explicit grant. Even an empty
function with all Phantom arguments survives without the mark.

`ElideCode` projects evaluation sites, payload transfers, calls and
instructions in order. `ElideRun` proves equality of the observable
results and failures on each path for an arbitrary interpretation of
the retained operations. Its input already separates argument evaluation
and cleanup from writing a result. `ElidePipeline` composes these
judgments with the ordinary checks. At Core end, a hold or an outstanding
linear obligation still rejects. `ElideCases` contains the decided
examples, including the paper assembly example and the Share helper
whose caller requires the erased mark.

### Defining permissions from shares

`GrantSource` classifies the resolved primitive sources. `GrantLibrary`
follows a library definition through wrappers, views and combinations
back to its charters. This is a judgment about the library's explanation
of authority. The language imposes no additional permission syntax.
`GrantShare` and `GrantFamily` give a share its meaning at a particular
position in the selected charter's ledger. Holding a share requires
access to that occurrence. A stake with the same value in someone else's
holdings does not suffice.

`GrantBundle` checks the selected positions of an owned value across
arbitrary carrier types. Equal stakes at different positions can be used
together. `GrantTransfer` removes the selected positions from the original
holder. `GrantOrder` proves that two packs give the same ordered outputs
and remaining holdings in either checking order. Both orders reject a
repeated position. The `GrantRecord` judgment connects a typed wrapper to
validation of its stake and checks the wrapper's extra generic bounds.

`GrantLife` and `GrantView` illustrate a library view with no public stake
field. A sealed lifetime has a live stake behind it. Ending the lifetime
is valid in every compatible frame. The reverse update would invalidate
another holder's compatible ended stake. This example formalizes the
library interpretation of the seal. The separate rules for creating and
using references still need their own proofs.

### Root grants, duplication and waits

`RootKind` and `RootGrant` apply the table from chapters 18 and 134 and the
sealed representation of RFC 0080. The external entry policy supplies the
list of authorized kinds. Additional resolved roots are abstract. The grant
requires private construction and produces exactly the supplied list.
`RootPlace` tracks individual moves, field paths, borrows and discard.
`RootGive` checks ordinary trusted contracts at their signatures, given
the projection of roots held by their result types. The exception for
`duplicate` requires the recognized method and its exact signature.

`RootDuplicate` allocates a fresh occurrence and keeps the receiver.
`RootEffects` shows that arbitrarily many duplications preserve the original
set of root kinds and the entire ordered list of local and memory rights.
`RootHistory` proves provenance through arbitrary finite interleavings
with share calls, movement and discard. `RootFrame` checks both orders of
an independent share action and a duplication on the same state. All
successful results agree exactly. When both actions fail, the first error
can differ. `RootCases` includes witnesses for both outcomes.

`RootPower` checks the selected root loans. `RootLaunch` preserves the
whole job on either outcome of a request to start a thread. `RootWait`
distinguishes a guard that may survive another wait from a block that
requires proof of lock order. `RootOrder` rules out cycles of the modeled
mutex waits without `Deadlock`, given the resolved type links and the
order certificates. Message waits and scheduler liveness are outside
that theorem. A separate question on #951 concerns which foreign entries
receive grants and what the caller must hold.

### Sealed permissions and private fields

`SealLayout` checks the library discipline in `perm.struct` on a resolved
declaration. An ordinary struct can use a private payload field as the
barrier. Without one, it needs a private unit seal. `SealValue` separates
logical identity from ordered field state and carries the ordinary linear
obligation through a move.

`SealSite` and `SealDefault` connect interned paths to the named visibility
judgment. File placement is irrelevant. `SealAgreement` proves that on a
sealed declaration, checking the owner at the source and checking the private
fields in Core give the same answer for every action. `SealField` also
checks the path and both visibility gates. A client can read a visible public
field while still being forbidden to move it out. `SealDestruct` connects
that boundary to the ordinary linear destructor.

`SealOrigin` follows a value back to its construction through any finite
history of function arguments and results. A history ending outside the
owner's subtree must contain a handoff from within it. The proof needs the
history back to the source, including for incoming arguments. An authorized
constructor can still violate an issuance policy. The defining module and
its descendants must uphold that policy separately.

### Charter clients and proof scope

[CharterClients.realizable](CharterClients.lean) characterizes the existence
of a successful report for any carrier, resolved header table and interpretation.
It requires the exact signatures and the five laws. A valid implementation
then permits creation with the empty stake in the initial state and preserves
the invariant. A predicate that is always false fails this test for every
report.

The linked examples exercise several independent obligations.

* [CharterRecord](CharterRecord.lean) connects the asset carrier and dependent
  share field to the ordinary argument judgment. [CharterAccess](CharterAccess.lean)
  checks receiver identity, call context and passing mode. A second tag
  cannot substitute for the share's own asset.
* [CharterPaths](CharterPaths.lean) uses the ownership of an incoming
  place required again after a branch or on a loop back edge. A terminal
  path can move the share. A path reaching the next use must restore its
  shape. [CharterCapture](CharterCapture.lean) distinguishes returning a
  proof from merely having a local proof in one arm.
* [CharterResults](CharterResults.lean) proves which facts become available
  through any successful output binding. [CharterReplay](CharterReplay.lean)
  and [CharterConfirm](CharterConfirm.lean) check proof arguments, including
  unnamed facts and out-of-order labels. The fact lookup model starts
  after other hole strategies have run. [CharterCount](CharterCount.lean)
  checks both sides of a contract over a shared record.

The clause ledger checks the projection of each decided fixture on its
relevant obligations. It separately records the earlier missing import
of `exercise_charter`. On the implementation branch the old negative
Reader fixture contradicts the call judgment, so `perm.charter` stays
open. The audit reports it under `disputedExamples`. The companion
decision replaces that fixture and adds a positive one. A whole review
requires the exact corrected files, the current decision, every witness
link and the same exhaustive proofs for both clauses.

### Determining contract entries at a call

[DetermineTree](DetermineTree.lean) separates occurrences that need a
substitution from those that can supply one. A rigid application like
`Ref<k, T>` exposes both parameters. A projection like `S::Item` hides
`S` on the way in, but still needs its value during specialization.
The input is a typed occurrence tree. Ordinary matching has identified
the corresponding argument subterms. Interned identities stand for
unified types and logical terms. The judgment for this rule starts
after matching rigid constructors and aligning the sparse `#` entries.

[DetermineInputs](DetermineInputs.lean) and
[DetermineChoice](DetermineChoice.lean) retain all readings in signature
order. [DetermineAgreement](DetermineAgreement.lean) compares type identities
directly and takes the discharge of a logical equality hole as an input.
For every sound discharge report the readings of a logical parameter
have equal denotations. [DetermineSignature](DetermineSignature.lean)
proves existence exactly when every parameter in the two blocks has a
consistent reading. The full successful trees agree even if the discharge
reports differ. [DeterminePlan](DeterminePlan.lean) composes the result
with permission lookup. No candidate, reservation or expected type
can change that signature.

[DetermineScope](DetermineScope.lean) connects the two projections by
checking every free slot occurrence in order. Specialization preserves
the earlier bindings in both blocks, including named logical results.
[DetermineGives](DetermineGives.lean) contrasts a function making a
lifetime with one taking a generic lifetime that occurs in a result.
[DetermineCases](DetermineCases.lean) and [DetermineTypes](DetermineTypes.lean)
cover written arguments, ordinary values, defaults, conflicting entries,
projections and operators. These are rule-level projections of decided
examples. They do not exercise the parser or the production checker.

[DetermineReader](DetermineReader.lean) proves that the charter client's
check on the borrowed share coincides with general argument agreement
and receiver matching. The unchanged borrow succeeds with a spare
share. An explicit request for the other asset fails. The ledger adds
the two fixture links when the companion decision is present. The audit
checks their exact source because the older negative used the same path
for a different call. The English rule is unchanged.

### Charter declarations and explicit asset arguments

[CharterSurface](CharterSurface.lean) checks the logical bound and all
eight resolved headers. [CharterMeaning](CharterMeaning.lean) reads
argument positions in the five proof members. For instance, the third
argument of `valid_part` has to prove validity of the join of the two
earlier arguments. Its result proves validity of the first one.
[CharterLaws](CharterLaws.lean) interprets these signatures with the same
dependent argument judgment as generic trait laws.
[CharterAdmission](CharterAdmission.lean) proves that evidence exists
exactly when the headers match and all the laws hold. Different proofs
give the same ledger dictionary.

[CharterReader](CharterReader.lean) proves a client consequence. A
borrow of the original share still supplies its key and stake after a
second creation. Validation of every earlier live share is preserved.
The reader examples exercise four cases.

| Arguments on the second call | Result |
| --- | --- |
| Infer from `&held` | Keep the first key and stake |
| Write the first key and stake | Same result |
| Write the spare key and the first stake | Reject the key mismatch |
| Write the first key and a distinct normalized stake | Reject the stake mismatch |

The [companion decision](https://github.com/nikhilgarg28/proverb/blob/grounding-design/design/decisions/charter-spare-examples.md)
keeps the original call as an acceptance and makes the negative example
request the other asset explicitly. The theorem uses indices after
normalization and proof transport. It does not resolve arbitrary source
arguments. Review of the other charter client examples remains open.

### Shares through a complete history

A quota of one allows a stake of zero or one. Can a holder replace zero
by one? A second holder could already own one. The update would turn a
valid total into two. [StakeBoundary](StakeBoundary.lean) proves that this
update is unavailable even in a pool that happens to contain only zero.
The proof obligation quantifies over every compatible frame.

[StakeDeclaration](StakeDeclaration.lean) connects the five charter laws
to the [ledger](../../Proverb/Ledger.lean). Given the first four laws, a
proof for the identity exists exactly when some stake is valid. Admission
requires evidence. The resulting dictionary validates every empty pool
and every intermediate pool of any accepted history, including after a
last share is discarded. An uninitialized byte can have a live owner.

[StakePlan](StakePlan.lean) takes operands already bound to live
occurrences. A position is local to the current store. Joining requires
two occurrences, even for equal stakes. Two borrows can select the same
occurrence. [StakeCertificate](StakeCertificate.lean) characterizes when
there is evidence for a plan and proves uniqueness of its output.
[StakeCheck](StakeCheck.lean) judges the supplied evidence, so failure
of that application leaves the mathematical goal open.
[StakeProof](StakeProof.lean) checks normalized proof indices, including
frozen snapshots. The general proof language has its own obligations.

[StakeTrace](StakeTrace.lean) uses a private counter per charter so that
discard never makes a key available for reuse. Each owned operation refines
the [cell origin model](../../Proverb/Identity.lean). Even if a new pointer
has the same address and path, a fresh origin in that charter gives a
different cell. [StakeRename](StakeRename.lean)
proves the observations available to clients commute with every injective
renaming of those keys. [StakeHistory](StakeHistory.lean) works through
split, borrowed observations, join, update and validation with arbitrary
other shares in the pool. [StakeGhost](StakeGhost.lean) erases the ledger
events from interleaved runtime traces. As in the trust model, the
defining module must restrict changes to the six operations and affine
discard. The correspondence of concrete modules and Core programs with
these judgments remains separate.

### One tuple place or several calls

The [bound judgment](ScopeTupleDerive.lean) checks a tuple at every
depth. Every node needs at least two children. Every leaf needs
`Scope`. There is no tuple `ScopeMut` implementation.
[Substitution](ScopeTupleSubstitute.lean) proves that replacing an
abstract component with another tuple yields the same evidence as
deriving the bound directly on the expanded type.

[Expansion](ScopeTupleExpand.lean) checks a component on its actual field
path. Each call receives [its own arguments](ScopeTupleLoans.lean).
The order of the calls is flat, but the [results](ScopeTupleResults.lean)
preserve tuple boundaries. For `(a, (b, c))` the calls enter `a, b, c`
and exit `c, b, a`. The result still has type `(A, (B, C))` for
component result types `A`, `B` and `C`. The [two routes](ScopeTupleDispatch.lean)
agree on the calls, tuple bindings and remaining permissions.

Two components can have identical `Held` types. Each exit still needs
a live [payment](ScopeTupleOwned.lean). After a move that binding cannot
pay again. A helper can give back another value. The snapshot equality
law compares alternatives available at the same time, as required by
RFC 0090. It gives no equality across successive states of a resource.

Three rules remain open in the ledger pending reconciliation of older
examples. [The lending witnesses](ScopeTupleConflict.lean) distinguish
the accepted RFC 0145 cases. A tuple of lends works directly with one
lifetime. The same tuple fails an ordinary generic `Scope` bound, and
the two-name binder fails before payment. See `issues/using-key-examples.md`
on the companion design branch. The [diagnostic audit](../../../issues/retire-pre-chapter13.md)
also explains why some older shared tuple markers name the wrong call.

### Two permissions held at once

[Amended rules](../../../design/rfcs/0080-permissions-as-structs.md#interactions)
assign implementations to the standard library. A [client](ScopeTupleLaw.lean)
can use evidence for a root, Share, proof or tuple without writing its own.
An abstract associated permission still needs evidence from its interface.
[Entry checking](ScopeTupleEntries.lean) and a [call to the law](ScopeTupleSame.lean)
use the same requirement. The argument check retains both shared places in
order, even when they coincide.

A [borrowed pair](ScopeTupleShares.lean) may use one share twice.
[One unit of an exclusive asset](ScopeTupleExclusive.lean) refutes the
claim that two borrows always show that their stakes can be joined. The
proof from ledger membership moves the first occurrence to the front.
The other occurrence either is that one or appears in the tail. This
proves the disjunction without requiring decidable equality on stakes.
Two [owned occurrences](ScopeTupleJoined.lean) always give a valid join,
including at equal stakes.

The [return guarantee](ScopeTupleCoexists.lean) of an ordinary function
alone cannot establish agreement on every coexisting pair. A function
that never returns satisfies that guarantee even for counts of zero and
one. The [dependency theorem](ScopeTupleAgreement.lean) gives a sufficient
condition. If each implementation establishes totality and its return
guarantee assuming only lower-ranked dependencies, induction establishes
agreement throughout the family. Each implementation can have a different
snapshot type. The arena example combines share evidence for its state
and an independent law for its backing allocator. Neither proof equates
different states over time.

The question of which implementation bodies to admit remains open in
`issues/fungible-nonreturn.md` on the design branch. The ledger separates
this question from the use of an already established law at scope exit.

### What a hold remembers

Consider a scope with `Key = Nat` and `Held<k> = ()` for every key. Two
fresh binders can both stand for zero. A different unit value can pay for
exit, but calling the right function at one instead of zero fails even
though both permission types are unit. [Counter](EntryCases.lean) checks
all three cases.

* [Entry](EntryOpen.lean) checks the resolved member, held receiver,
  other live reservations, direction of the key and result list.
  [The record](EntryRecord.lean) keeps the instantiated exit and its key.
  [The paired judgment](EntryPair.lean) connects both calls to their
  receiver, backing place, content variables and extra operands.
* [Exit](EntryClose.lean) checks the record and [payment](EntryValue.lean)
  separately. For `During`, the component supplies `Body` and the proof
  of `over(k)`. [Two receivers](EntryPeriod.lean) use the proof from
  ending one period. The token can pass through a helper or a struct.
* [Complete paths](EntryTrace.lean) through one hold are either a bare
  release or exactly one entry, matching exit and release. This projection
  omits work on other names. A loop preserving a hold cannot change its
  phase and then change it back.
* [Jumps and continues](EntryMerge.lean) preserve the declaration's
  entire table. Two jumps that both drop an inherited hold still fail.
  A [linear permission](EntryStore.lean) missing on one path also fails,
  even if the hold records agree.
* [Returns](EntryPaths.lean) account for every acquired group. An accessor
  can [transfer](EntryReturn.lean) the groups its results need, recursively
  including parent holds. An unrelated group must already have ended.

The inputs use resolved identities and ordinary checked call arguments.
The tuple route delegates to `core.check.enter.tuple`. This work covers
the call and control rules on those inputs. General Core name resolution,
substitution and correspondence to the existing checker remain separate.

### Permissions borrowed by a using block

Suppose `A` reads a journal and `B` changes it. A caller has one mutable
journal. Can it enter both scopes?

* In `using (a, b)`, each component has a [separate call](AuxHead.lean).
  Both can use the same journal because neither keeps it in `Holds`.
* In `using t` with one tuple place, the built-in implementation needs
  a single signature. [The part and side rules](AuxSides.lean) collect
  the two lists in order. [Normalization](AuxNormalize.lean) removes
  the covered read. [The resulting types](AuxRender.lean) are
  `Needs = ()` and `NeedsMut = Journal`. A shared-only caller fails.
* If the second scope's mutable requirements are unknown, the first
  scope's read may survive. [Two specializations](AuxProjectionCases.lean)
  give different answers. [The projection proof](AuxAbstract.lean)
  rules out guessing either concrete answer and shows that resolving
  the projection later agrees with evaluating the concrete tuple.
  The generic environment supplies evidence of agreement across
  instantiations or a pair that differs. Inferring that evidence from
  arbitrary bounds belongs to the generic rules.

The [signature judgment](AuxSignature.lean) checks each associated
type and both lists of arguments. [Lookup](AuxLookup.lean) uses the
ordinary call rules once at the start. In [the waiting examples](AuxCases.lean)
a group lends `Suspend` to its body and its exit. A lock reserves
`Suspend` in `Holds` so that even local drops cannot use it.
[Two entries sharing a lifetime](AuxBody.lean) still need two
distinct `Body` slots. Each is lent exclusively to the body.

[Every crossing](AuxBlock.lean) checks the entire live prefix and
the drop effects, then checks types and modes at the original places.
[The Core check](AuxPins.lean) accepts precisely the extra arguments
generated for the fixed component schedule. It pins the `Holds`
addresses through release. This proof starts with resolved components,
call contexts, normalized type identities and the effects of ordinary
access and drop judgments. It covers the auxiliary arguments. The
callee, receiver and key checks have their own obligations.

### From a using head to its exits

For `using (a.lend(), b.lend_mut())`, the two places have separate
holds but share one lifetime. The generated calls enter the places
from left to right. On exit, local drops run first, one call ends
the lifetime, both components exit in reverse order, then the holds
are released in reverse order. [The example](PeriodExitCases.lean)
checks the exact list and every early jump kind.

* [Parsing](PeriodAs.lean) splits at the first outer `as`, preserving
  casts inside grouped expressions. [A rejected pattern](PeriodPattern.lean)
  cannot turn that marker into a cast. [Call provenance](PeriodAccess.lean)
  distinguishes the generated protocol from a direct or indirect
  reference to the same runtime function in the body.
* [Trait choice](PeriodChoice.lean) considers the written mark and
  actual authority separately. Writing `&mut` needs a mutable place
  even if the only implementation is shared. [Acquisition](PeriodHold.lean)
  reserves the place with the chosen mode. [Until exit](PeriodGuard.lean)
  both the hold name and its backing place are protected.
* [The Core receiver judgment](PeriodRun.lean) tracks symbolic variables.
  An exclusive entry exposes a fresh final variable to the entry
  contract. The [exit](PeriodCalls.lean) advances that binding again.
  [Release](PeriodStore.lean) writes the exit variable to the original
  place. This prevents relying on its old value. Runtime contents may
  still be equal.
* [Grouping](PeriodSlots.lean) uses type equalities known at definition
  time. Later substitutions retain the original distinct identities.
  Taking a permission [out of its slot](PeriodUse.lean) affects every
  component sharing it. [Cleanup](PeriodCleanup.lean) reserves a matching
  local before drops only for an empty slot. It takes the other payments
  from slots after drops, including those replenished during cleanup.
  [A missing payment](PeriodFlow.lean) at any crossing rejects the paths
  together. [Nested scopes and locals](PeriodStack.lean) unwind newest first.

The [order proof](PeriodLaws.lean) covers every permutation of distinct
period calls within the begin and end phases. Plans coincide for at
most one period. For `P, Q, P`, ending `P` first or `Q` first gives
different Core calls. The order between distinct periods remains open
in `ops.using.period.one`. The theorem for `ops.using.order` concerns
the relative order of components, drops and releases in either case.

These judgments take resolved identities, typed projections, ordinary
call evidence, exact local matches and a path-specific drop service as
inputs. They check the order and timing of cleanup. Constructing the
drop service remains a separate obligation. [The auxiliary permission
check](AuxBlock.lean) uses these same crossing and cleanup judgments.

### Using an alias as a parameter

Suppose `let x = &mut a[i];` is followed by a change to `i`, a move
out of `x`, and an assignment to `x`. Which cell gets the new value?
[The binding](AliasBind.lean) records the root, type, mode and each
index operand at entry. [The store theorem](AliasStore.lean) puts
the result back at exactly that location on ordinary release.
[Changing the index](AliasFrozen.lean) distinguishes the two cells.
The [move and replacement](AliasCases.lean) succeed together. Leaving
the slot empty at the end fails.

[The call equivalence](AliasCall.lean) compares two judgments over
a typed control path. One [executes a named binding](AliasExecute.lean).
The other passes the original argument and checks the rest of the
block as a parameter body. They accept exactly the same outputs,
including the observed values, exit action and remaining instructions.
They also agree on rejection. This comparison uses a common
[parameter judgment](AliasCell.lean) for individual actions.

* [A bare variable](AliasValue.lean) provides its value. A loan
  [fits only a place position](AliasPosition.lean). The [type
  judgment](AliasType.lean) distinguishes a parameter mode from a
  reference nested anywhere in a proposed type.
* The [live reservations](AliasBody.lean) check every current use,
  including in a proof. [Snapshots, models captured earlier and
  pointer expressions](AliasAccess.lean) do not read the current
  contents. [A new loan](AliasChild.lean) through a projection keeps
  the parent held and has the effect of a call on that projection.
  [Field examples](AliasFields.lean) distinguish a valid loan of the
  wrong field from a proof of the required value.
* In a `using` head, [the first occurrence](AliasKeys.lean) of a
  `Period` type contributes a key. Each ordinary scope contributes
  its own. [Binder checking](AliasBinder.lean) preserves that order.
  [Two lends of one period](AliasKeyCases.lean) cannot take two names.
  The older `tuple-keys-named` package still expects success. Keep
  `ops.using.key` open pending reconciliation of the examples and
  derivation of [free keys](AliasEscape.lean) from general dependent
  types.

The input supplies typed paths and storage projections, ordinary
operation prerequisites and effects, younger holds, captured terms
and the equality classes of resolved period types. Exclusion at
overlapping places assumes rechecked separation proofs sound for the
given operands. The order of serialized Core `apart` proofs remains
a separate question.

### Place tuples and the lifetime of an alias

A call such as `swap((&mut a, &mut b))` borrows two locations together.
The [argument check](BundleBorrow.lean) reads the typed places after
argument evaluation, checks that each offers the right mode and checks
the reservations against one another and against earlier loans. Erasing
proof slots leaves the original tree. [Throughout the call](BundleLive.lean)
the parts keep their paths, modes, addresses and extents. On return the
[ending values](BundleEnd.lean) go to precisely those locations.

An alias of a field mentioned by a sibling's type [opens the same
record](BundleFields.lean) as a mutable argument. Returning all the
parts initialized still leaves a separate question. Can the caller use
the record as a whole? [A swap that changes a length](BundleRepair.lean)
prevents immediate use if a proof field still speaks of the old length.
Updating that field restores access.

* [The lexical plan](BundleExit.lean) splits a path at the first event
  that leaves the owning statement or block. Last use has no effect.
  [Two readers](BundleReaders.lean) illustrate why closing the inner
  block may still leave a write forbidden.
* [Every alias exit](BundleWhole.lean) needs a whole place, including
  an early return through that place. [A handoff](BundleEdges.lean)
  checks the value now and passes the hold on. The caller supplies
  its eventual final contents. A moved-out field on just one branch
  prevents acceptance of the set of paths.
* [Index operands](BundleIndex.lean) are fixed at the binding.
  Reading them later selects exactly the cells selected then. For a
  [covering array range](BundleAlias.lean), the hold keeps the array
  and slice uses reapply the range to its name.
* A [tuple pattern](BundlePattern.lean) projects names from one group.
  [Elaboration](BundleLower.lean) binds owned parts immediately. The
  [release proof](BundleAgreement.lean) relates the emitted operations
  to the checked restoration of every child, retained part and parent.
  An unrelated return releases the group and publishes its final facts
  before leaving. A return through the group transfers it intact.

The input to these judgments includes resolved places, expression
observations, the innermost consuming statement, scopes crossed on each
path and actual return dependencies. The [examples](BundleGroups.lean)
exercise these inputs directly. Future work must derive them from the
surrounding program and check the order of cleanup with other locals.

### Restoring every borrowed parent

Suppose an accessor returns two disjoint mutable fields of an ordered
pair. The type of each field permits replacing the pair `(0, 0)` with
`(1, 0)`. That single legal mutation refutes the accessor's restoration
obligation. [The same counterexample](RestChecks.lean) applies when
only the first field is returned through an alias. Keeping it shared
or restricting the returned type to values at most the saved upper
bound admits a proof.

[The body law](RestLaw.lean) quantifies over every reachable yield
and every final store allowed by the signature. Each site starts with
the typed decomposition of the borrowed inputs at yield, including
storage retained by the accessor. Each parent supplies its required
type, permission and invariant judgments on that store. The signature
sees only result contents. [The definition check](RestDefinition.lean)
matches exposed modes and addresses against the resolved return,
checks the initial result types and uses a proof or refutation of the
body obligation. Evidence for an arbitrary proposition must already
be resolved at this boundary. Proof search is a separate question.

* [Collection](RestGather.lean) accepts the exact mutable ending
  stream. It preserves every origin, path, offset and extent. It takes
  shared and retained values from the saved frame. A moved-out piece,
  a different address or an extra ending fails.
* [Universal restoration](RestRelease.lean) holds exactly when every
  successful release recovers every required parent judgment. The
  converse matters. Each permitted store has an actual release, so
  a caller check cannot hide a counterexample. The
  [dependent-field examples](RestDependent.lean) revisit a stale
  proof field and two permissions indexed by an old length.
* A [nested release](RestTree.lean) supplies child stores to its
  continuation before the outer release. Either order of independent
  siblings gives the same stores in binding order. [Induction on the
  forest](RestNest.lean) establishes progress for complete requests
  and all parent obligations for certified definitions.
* [Access](RestAccess.lean) reverts to the previous reservations
  only on success. A [forwarded view](RestTransfer.lean) carries the
  certificate with its group. Publication uses the last write in
  that slot and requires all other final contents too.
* [A split slice](RestBacking.lean) recovers the whole view in the
  same final memory, including empty halves. Concatenation describes
  the mathematical sequence observed at the original address.
  [Erasure](RestErase.lean) removes all hold and restoration evidence
  and preserves the ordered runtime instructions and their effect.

These are local judgments over typed inputs. The [slot](RestSlots.lean)
and [group](RestCases.lean) examples formalize the obligations of
the linked programs. Extracting the frame from executable lowering,
constructing the full Core name environment and proving checker
correspondence remain separate work.

### Accessor origins and the two observation times

Consider `let x = &mut p.a` followed by a return of `(x.b, p.a.c)`.
The fields differ, but the second result uses the parent directly.
[The return check](YieldReturn.lean) rejects it. Returning
`(x.b, x.c)` through the same loan succeeds. The
[alias cases](YieldAliases.lean) also cover returning two shared
results while the earlier reservation is still exclusive.

* [Origins](YieldOrigin.lean) use resolved names and the borrowed
  operands of each call, including implicit permissions. Each argument
  must itself have a legitimate origin. [Tracing](YieldTrace.lean)
  rejects a local or by-value dependency at any depth. Every exclusive
  success exhibits a path of exclusive authority down to a root.
  Permanent storage includes the referent of a `Static<T>` handle
  under [RFC 0052](../../../spec/52-proposed-static-data.md).
* [Alignment](YieldColumns.lean) separates place and ordinary components
  without losing the signature positions. [RFC 0135](../../../design/rfcs/0135-contracts-as-parameters.md)
  admits mixed results, including a logical result beside a place. It
  explicitly changes the old `key-beside-place.reject.prvb` verdict.
  [YieldMixed.logical](YieldMixed.lean) records the current acceptance.
  The historical fixture stays in place until the compiler changes.
  [Projection](YieldPick.lean) checks that every omitted value can be
  dropped. [Whole-value uses](YieldConsumer.lean) of a place aggregate
  remain invalid.
* After the [owned operand](YieldOwned.lean) has been evaluated,
  [all schedules](YieldOrder.lean) covering origin and separation
  agree on each successful output. If both checks fail, the first
  visited error may differ. The [separation proof](YieldApart.lean)
  includes all live reservations, using existing typed name resolution
  and the established separation evidence for prior loans.
* [Handoff](YieldPass.lean) preserves the original hold. A second
  handoff retains the earlier receipt and records the new one.
  [Completed writes](YieldWrites.lean) determine the caller's last
  value. [Release](YieldEnd.lean) uses it to instantiate the final
  observation, also for a proof written in the result list.
* [Publication](YieldLife.lean) gives the caller exactly the public
  facts with no final occurrence at receipt. Those facts are
  [independent of future observations](YieldPublish.lean). Only
  successful restoration publishes the deferred batch. The
  [examples](YieldPublic.lean) distinguish an absent receipt fact
  from a claim about a different version of the place.

These judgments take ordinary typing, the resolved reservations and
the group restoration decision as inputs. They cover the origins, result
shape, handoff and observation rules. The [restoration law](RestLaw.lean)
supplies the condition under which every permitted mutation restores
the parent, including its permissions and dependent fields. No
executable checker correspondence is assumed.

### Separating fields and indexed places

The [path judgment](SepPath.lean) starts with resolved places. The
[first difference](SepTyped.lean) determines whether the two projections
need a proof, are structurally separate, or include a prefix conflict.
For example, a full view `a[..]` has a range projection even when it
covers the entire array. It can be lent exclusively alongside `a[N..N]`
with a proof that the endpoints meet. A loan of `a` itself and a loan
of its own part cannot be separated this way.

[Concrete cells](SepFootprint.lean) give an independent safety property.
A valuation assigns numbers to the index terms. Each descent through
a range adds its lower bound to a relative position. A true separation
formula rules out a shared cell at any depth. The converse would be
too strong. Two identical empty ranges still have identical paths.
[Distinct fields](SepFields.lean) allow a stronger result. Deleting
their comparison anywhere in the list preserves the exact source and
Core results, even if some other pair fails.

[Built-in indexing](SepIndex.lean) produces a single inequality obligation
for two distinct index terms in exclusive loans of the same receiver.
Even two in-bounds terms can denote the same number. The
[litmus witnesses](SepCases.lean) exhibit that valuation, justify
swapping the two ends for any length at least two, and show why the
same reasoning cannot separate two accessor calls on one vector.
The [field examples](SepRecords.lean) isolate the separation result
from independent failures such as a false postcondition.

The [plan](SepPlan.lean) preserves the multiplicity of obligations.
[Hole discharge](SepHoles.lean) returns terms in that order. When
the provider returns checked terms, the same list passes the
[explicit judgment](SepProof.lean). The term checker, the hole provider
and the valuation satisfying the proof context are parameters. The
[concrete instance](SepEvidence.lean) illustrates the interface on
known facts. [Calls and holds](SepSafety.lean) preserve compatibility
of independent loans. [Expanded tuples](SepGroups.lean) produce the
same comparisons before and after proof erasure.

[Reordering pairs](SepSchedule.lean) preserves the source verdict and
permutes inferred evidence. [Four arguments](SepOrder.lean) show why
the exact traversal matters when checking supplied evidence. In the
two enumerations the third term proves a different proposition.
`core.check.apart` stays partial pending the
[order decision](https://github.com/nikhilgarg28/proverb/blob/grounding-design/issues/apart-proof-order.md).
The proof assumes the path and operand terms have already been fixed.
The full lifetime, reborrow and evaluation rules remain separate.

### Proofs in tuples of borrowed places

[RFC 0136](../../../spec/136-proposed-places-with-proofs.md) gives a
shared tuple argument a local list of proof terms at each expanded
tuple. The [source judgment](LoanSource.lean) separates that list from
the places while retaining the order of both. An inner tuple supplied
as one place contributes no extra terms. [LoanBoundary](LoanBoundary.lean)
proves when a whole place is required, including an exclusive loan of a
tuple with proofs or a tuple with a nonproof logical component.

[LoanTime](LoanTime.lean) uses the observations after evaluating all
arguments. [LoanCheck](LoanCheck.lean) checks the components at those
observations. An inner group starts with the enclosing prefix. On return,
the continuation sees that group as one value. [LoanOrder](LoanOrder.lean)
identifies the proof term at each position. [LoanAgreement](LoanAgreement.lean)
shows that ordinary by-value construction gives the identical value.

[LoanReplay.equivalent](LoanReplay.lean) relates the two judgments at the
same resolved type. Every successful [Core argument](LoanCore.lean) can be
written in source order with explicit proofs and checked again to give the
same argument and value. For the forward direction the ordinary proof
provider must produce terms that pass the term judgment at their goals.
[LoanErase](LoanErase.lean) proves that projecting directly to the ordinary
tree of places agrees with checking and then erasing every proof list.
Every expanded node contains a place.

These are spec judgments. Ordinary name and type resolution supply the
declarations, place identities, types, access rights and tuple representation.
The [nine litmus programs](../../../litmus-packages/place-tuples) have
[semantic witnesses](LoanCases.lean) using [a small fact context](LoanFacts.lean).
For the trait example the selected associated type equality is an input.
[Additional cases](LoanGuards.lean) check whole places, permission state,
empty inner groups, misplaced terms and two individually ordered lists.
Running the programs through the existing checkers remains separate.

### Dependent tuples and stale fields

[TupleDeclaration](TupleDeclaration.lean) takes the free occurrences of each
component type, including the positions marked by `final!`. An ordinary tuple
type cannot read a mutable local or mutable parameter. In a result list
[RFC 0135](../../../spec/135-proposed-contracts-as-parameters.md) permits the
parameter and limits `final!` to direct proof and permission parts.
[TupleTimeCases](TupleTimeCases.lean) distinguishes entry and return for a
parameter from receipt and release for a yielded place.

[TupleBuild](TupleBuild.lean) proves two ways to check the components agree.
The first substitutes earlier values as it goes. The second uses the
completed tuple for substitution, keeping the same evidence prefix. Neither
can use a later component. Each explicit proof hole has a witness in the
ordinary proof judgment. [TupleProgram](TupleProgram.lean) checks every
branch against one declared type. [TupleJoinCases](TupleJoinCases.lean)
proves the maximum example under the respective branch premises and
rejects a bad arm even when other arms succeed. [TupleModel](TupleModel.lean)
keeps proofs in snapshots and omits them from the structural model.

[FieldOpening](FieldOpening.lean) decides which records on a path to open.
[FieldFreeze](FieldFreeze.lean) records their field types at that instant.
[FieldRepack](FieldRepack.lean) first checks initialization, then uses
[FieldIndices](FieldIndices.lean) to generate equalities for all mismatched
indices. [FieldClose](FieldClose.lean) reports exactly the stale positions.
In [the two-range example](FieldCases.lean) changing the length makes
both ranges stale. Replacing one still leaves the other stale.
[FieldAgreement](FieldAgreement.lean) proves that the types frozen at
opening agree with the construction judgment at every position, and
that opening and immediately closing a successful construction preserves it.

These judgments start with classified fields, an ordinary operand checker,
a proof judgment and an ordinary type view separating shape from indices.
The examples instantiate those inputs for specific obligations. Named
struct syntax, general proof search and whole-program execution have
separate obligations.

The coverage audit also looks for identical single-file litmus inputs with
opposite decisions after stripping unquoted test annotations, trailing
whitespace and empty lines. A match blocks completion of every rule tagged
by either file. This limited check does not compare packages or decide
semantic equivalence. The dependent snapshot pair affects
`types.struct.dependent` and `logic.eq.replace`. See
[the open decision on #951](https://github.com/nikhilgarg28/proverb/blob/grounding-design/issues/dependent-snapshot-verdict.md).

### Tuple fields and contract scope

[The component parser](TupleSyntax.lean) distinguishes grouping from tuple
formation at a delimited list of type subtrees. A single unnamed type needs
a comma to form a tuple. A named component is already unambiguous at a
type site. [The named result production](TupleBoundary.lean) additionally
passes its names to `gives`. The surrounding grammar selects that production.

[Changing binder names](TupleAlpha.lean) preserves the type exactly when
the corresponding occurrences still designate the same external declarations
or earlier slots, with the same rigid syntax, modes and kinds. [Packing](TupleFields.lean)
produces an anonymous record. Fields can be read only by position, and the
position always gives the corresponding input. [Examples](TupleSyntaxCases.lean)
include parenthesized function types, the argument of `Option`, a maximum
with two proofs, and a renaming that accidentally captures an outer value.
The construction and model clauses of `types.tuple.dependent` remain separate.

[Contract scope](ContractScope.lean) compares resolving the concatenated
input and output lists with resolving the body first and then the four
separate lists. Both orders yield the same resolved program or both fail.
[Occurrence proofs](ContractVisibility.lean) show which name each site
can see. Only the inputs and the outer scope supply free references in the
body. [The examples](ContractScopeCases.lean) reject a result name and an
outgoing proof used as body locals. This is a name-resolution judgment.
The type and evidence checks on the named operands are separate.

### Closure types and dependent calls

[The bar grammar](BarSyntax.lean) parses the same delimited subtrees for
closure types and the binders of prelude `Any`. [Path resolution](BarArguments.lean)
separates the two interpretations, also in expression arguments. [The cases](BarCases.lean)
cover all sixteen linked litmus programs. The semantic restrictions on the
hidden types and their witnesses belong to `gen.any.type`.

[Ordered signatures](SignatureRows.lean) resolve a type before introducing its
own parameter. [Closure results](CallbackScope.lean) start with all parameters
and extend that scope one tuple component at a time. [Substitution](SignatureValues.lean)
uses slot numbers, so even shadowing an outer value leaves the earlier reads intact.
[The two orders](CallbackCheck.lean) of specialization give identical evidence or
errors for every supplied whole-frame judgment. Ordinary type, place and proof
checking are parameters of this result.

[Repeated calls](CallbackPass.lean) may choose new logical values on every
invocation under one shared set of loans. [Examples](CallbackCases.lean)
instantiate a lifetime twice, reject a missing or mismatched `Alive`, check
a returned `Cell` against its input pointer and reverse a tuple proof dependency.
See the [rule index](TRANSFORMATIONS.md) for both directions of the links.

### Permissions captured by type

[Type admission](CaptureData.lean) separates ordinary type entries from
propositions on the original resolved list. [Parts](CaptureParts.lean)
retain the entry position and the actual mode of each access. A by-value
part needs either a read for a copy or ownership for a move.
[Lookup](CaptureSearch.lean) starts with the ordinary eligible candidates
at the literal, including active loans and explicit reservations.
[The solver](CaptureSolve.lean) groups deferred requests by mutable
`Merged` owner. On any borrowed block its result equals ordinary call
lookup, including failure.

[Acquisition](CaptureAcquire.lean) proves both directions of the mapping
between slots and providers. Each slot gets exactly its ordered parts and
every provider belongs to a slot. [Outer access](CaptureRights.lean)
gives each part the effect of naming that place. While the closure lives,
overlapping accesses to a borrowed place can only share a read. At the
end, only moves still restrict access. The ordinary place judgment provides
paths and the independent access rights of each site.

[Inside the closure](CaptureInside.lean) the permission is anonymous even
if its source has a name. A shared capture cannot supply a write. A direct
borrow rules out storage even for an empty tuple. An explicit RFC 0133
`needs` list supplies the ordinary call interface independently of the
captures. [Live histories](CaptureLive.lean) check every intervening access
and invocation footprint against the same saved identities. Reordering
these checks preserves the outcome for a fixed set of resolved footprints.
Source evaluation order and changes to contents remain with the ordinary
place and call rules.

[The combined stage](CaptureCombined.lean) parses and resolves one list.
Checking dependencies and proofs before permission acquisition, or acquiring
permissions before checking the logical entries, yields identical evidence
and providers on success and the same rejection domain. [Examples](CaptureCases.lean)
cover the permission judgments of all eleven `fn.capture.by-type` package
cases, plus mixed proofs, moves, empty borrows and repeated parts.

### Captured facts and nested scopes

For RFC 0123 the [dependency judgment](CaptureAnchor.lean) resolves
every free local read against the entries before the one being checked.
An earlier owned immutable binding or shared borrow supplies the root.
A mutable binding, exclusive borrow or unnamed provider cannot.
[The layout theorem](CaptureTypes.lean) quantifies over every split
of the list into a prefix, the current entry and the remaining suffix.
The new expression points to the selected slot and preserves the full
field path. [Transport](CaptureHistory.lean) recovers the original
statement at every live call, even after the owner of a copy changes
its source. Ordinary ownership judgments determine which events are legal.

[Evidence](CaptureEvidence.lean) for a written proposition comes from
the ordinary hole judgment at definition time. A proof captured by name
must itself supply the right versioned proposition. Proof borrowing is
rejected. [The combined judgment](CaptureFacts.lean) retains each witness
and proves its statement true under any interpretation that validates
the definition-site evidence. [Checking in reverse](CaptureSchedule.lean)
processes the tail first and searches for evidence before rebasing the
entry. Both orders succeed with identical ordered proof terms or both
reject. Runtime capture evaluation keeps its source order.

[The examples](CaptureFactCases.lean) use a [small bound solver](CaptureBounds.lean)
for facts and natural constants. The general theorem takes the ordinary
hole stage as a parameter. The missing bound has a counterexample even
without restricting the solver. A stale named proof still fails when
a fresh hole for the same written proposition could succeed.

[Scope](CaptureScope.lean) distinguishes runtime values, permissions,
proofs and other logical values. [Nested access](CaptureAccess.lean)
checks all dependencies in the immediately enclosing body. A fact can
be available without exporting its premises. [The body context](CaptureContext.lean)
also includes the method's requirements and RFC 0133 closure entries.
[Examples](CaptureScopeCases.lean) distinguish a missing intermediate
capture from a missing operand or fact at the last use. These judgments
check visibility on resolved identities. They depend on ordinary typing
and selection for the actual provider and on lexical scope for live keys.

[Versioned paths](VersionPath.lean) and [statement reads](VersionRead.lean)
cover resolved field writes along a history. Writing a child invalidates
the parent and leaves sibling reads alone. [The loop-top rule](VersionLoop.lean)
checks every supplied path back. It preserves pre-loop evidence through
arbitrary repetitions when no path overlaps its reads. `logic.version`
remains partial. Equal clock counts across different histories do not
prove the same propositions. Source footprints, aliases and joins need
further connections to this model.

### Closure syntax and invocation

The [capture grammar](CaptureSyntax.lean) and [outer name resolution](CaptureResolution.lean)
give separate answers for `[mut T]`. A single identifier parses, and
the binding succeeds only for a local. A compound type after `mut`
already fails during parsing. [Header selection](ClosureStart.lean)
commits to brackets on a complete bar header even for a bad entry.
It retains written empty brackets, all parameter annotations, generic
names and the optional result type. This covers the local productions
of RFCs 0123, 0133 and 0134. The ordinary expression, type, list,
pattern and block subgrammars supply their subtrees or a failure.

[Brace ownership](ClosureBrace.lean) scans the immediate token suffix,
tracking nested parentheses through the first matching close. An
ungrouped `match`, `if`, `while`, `for` or `using` head reserves its own
brace. Thus `match || needs(3) { ... }` still contains a call.
[Body selection](ClosureBody.lean) proves that a failed committed
contract cannot fall back to an expression. [The combined judgment](ClosureNames.lean)
gives the same capture bindings as resolving the list independently.
[Source cases](ClosureParseCases.lean) include both name interpretations,
a bracketed generic closure and nested heads.

[Requirement formation](ClosureEntries.lean) keeps key references from
before normalization. It rejects propositions and checks the size of
entries taken by value. [Storage](ClosureStorage.lean) takes the exact
operation on the capture fields as a parameter. No entry contributes
a held operand. Escape still depends on every key on the interface.
[Invocation](ClosureInvocation.lean) instantiates the existing function
contract judgment at each supplied caller context. [Body lookup](ClosureLocals.lean)
ties optional names to those same positions and projects the entry
contribution to the implicit borrow scope. The ordinary function
judgments supply access rights, reservations and the remaining context.

The [permission cases](ClosureNeedCases.lean) are projections of the
source programs. They check, among other things, that earlier supply
does not excuse a missing permission at a later call. The initial
`generic-forward` example lacks the mutable projection at `apply`.
Forwarding it through the closure also requires it at `count`. With
the missing projection supplied at both sites, or with its type fixed
to unit, both calls can get their permissions. See the
[companion decision](https://github.com/nikhilgarg28/proverb/blob/grounding-design/issues/trait-permission-pair.md).
`fn.closure.needs` remains partial pending that reconciliation and
composition with owned body moves and captured facts.

### Closure generics and permission inference

RFC 0134 distinguishes a generic argument supplied at each call from a
free key mentioned by the closure. [Prefix selection](ClosurePrefix.lean)
takes delimited captures, angle names and bar parameters. A complete
generic header takes priority over an array reading. Without brackets,
an initial angle starts a qualified path. [Header resolution](ClosureHeader.lean)
carries that choice into [binder alignment](ClosureBinders.lean). The
ordinary binder and type judgments supply distinct identities and
alpha-aligned signatures. The [call judgment](ClosureCallers.lean)
preserves the closure's free keys while substituting a new list of actual
arguments on every invocation.

For `fn.closure.needs.about`, the [name judgment](ClosureMentions.lean)
visits all resolved occurrences inside types and indices before reduction.
Parameter and local identities fail even under nested applications.
[The escape judgment](ClosureEscape.lean) requires all keys from entries
and captures to remain live at the destination. The [scope witnesses](ClosureScopeCases.lean)
include a closure with no captures that still cannot escape, and one
called at two different lifetimes.

For `fn.closure.needs.method`, the [body context](ClosureOwn.lean)
inherits the method's parameters, facts and concrete permissions.
[A repeated permission](ClosureMethod.lean) supplies a name without
adding a requirement. [The method witnesses](ClosureMethodCases.lean)
include an out-of-bounds valuation for an unguarded parameter even
when the only call in the example uses a safe index.

For `fn.closure.needs.type`, [routing](ClosureRoute.lean) requires a
unique destination per extra entry by mode. [Inference](ClosureInference.lean)
keeps each subsequence in order. [A fixed bound](ClosureFixed.lean)
supplies only its own projected permissions to ordinary simultaneous
lookup. The input supplies stable place numbers and Copy evidence.
[Library callbacks](ClosureMapper.lean) use both slots from RFC 0049.

The [trait witnesses](ClosureTraitCases.lean) isolate the closure from
the surrounding generic body. In the example with `Needs = Abort`, both
closures satisfy the fixed requirement. The earlier generic caller
cannot supply an unconstrained `F::NeedsMut`. Conversely a mutable
mapper can satisfy the two-slot interface and still conflict with the
shared requirement of `sum`. The [open issue on #951](https://github.com/nikhilgarg28/proverb/blob/grounding-design/issues/trait-permission-pair.md)
records the affected examples and the separate question of which user
traits must declare both slots. Whole-rule coverage remains open here.

### Borrowed traits, closure loans and allocators

Start with the [declarations](ModePair.lean) for the two borrowed
permissions of RFC 0049. [Methods](ModeMethod.lean) keep both positions,
even for unit. They substitute either name at every restatement and
align the resulting types and modes beside the common requirements.
[Library interfaces](ModeLibrary.lean) use those same checks. Whether
every user trait must declare this pair remains open on
[#951](https://github.com/nikhilgarg28/proverb/pull/951) because RFC 0133
also has an accepted example with a single mutable projection.

[Calls](ModeInvocation.lean) and [adapters](ModeAdapter.lean) share
the simultaneous lookup judgment. A sequential adapter can take one
mutable journal for two components, each on its own side of a Merged.
The [examples](ModeCases.lean) also exercise the failing tuple and
the conflict between a shared entry and a mutable one.

For `fn.closure.needs.lent`, [conversion](ClosureParameter.lean) keeps
the ordinal of every borrowed entry, including one with no parts.
The input has already passed ordinary callable and capture checks.
[Selection and diagnostics](ClosureBlame.lean) use the caller's frame
after explicit reservations. We read the closure as an ordinary argument,
so its loans precede the receiving function's omitted entries under
`fn.contract.sugar` and `fn.contract.find.choice`. In
[the order witness](ClosureCases.lean), only the newest journal is
writable. Taking that one for the closure's read leaves no writer.
The opposite order would succeed. Failure diagnostics inspect prefixes
only after rejection of the complete call. If the receiving call alone
could succeed, the reported argument and entry are present in the source.
[The activation](ClosureLifetime.lean) retains the same bindings across
any number of callback invocations and releases them on return.

For `mem.alloc.needs`, the [interface](AllocatorSurface.lean) checks
the fixed signature fields, with explicit holes in the English for
receipt and proof details. [Projection](AllocatorNeeds.lean) checks the
declared needs against the implementation's external dependencies.
Arenas own their backing allocator and forward its needs. [Clients](AllocatorUse.lean)
always have the same three allocator entries. With empty projections,
lookup reduces to the mutable allocator alone. The [container examples](AllocatorCases.lean)
start after element drop eligibility. Reverse element order and
storage release are separate obligations of `mem.containers.drop`.
These are witnesses at the permission checks of the linked programs.
End-to-end executable correspondence remains a separate pass.

### Merged declarations and runtime arguments

The [rule index](TRANSFORMATIONS.md#r-perm-merged) follows a borrowed
permission through the source, Core and erasure judgments. The examples
below start with the declarations in scope and the normalized types at
one call. The model takes ordinary name and place resolution, eligibility
and leaf class facts as inputs.

[The two public paths](MergedExport.lean) select the same binary type.
[MergedKind](MergedKind.lean) separates the Fungible judgment from
sizedness. A tuple with a single unsized component is unsized, even
when it requires zero slots. [Placement](MergedUse.lean) checks the
result of reducing known projections. A still opaque associated need
without a size guarantee may appear in a borrow, tuple or another
`Merged`. Both written and inferred ordinary generic arguments must
be sized.

[Scope construction](MergedShape.lean) distinguishes two kinds of
nesting. In `Merged<Merged<J, C>, A>` the alternatives are J, C and A.
In `Merged<(Merged<J, C>, A), B>` the outer choice is between a tuple
and B. The tuple contains a second choice. For that second type the
following calls exercise [recursive lookup](MergedLookup.lean).

| Mutable requests | Result |
| --- | --- |
| J and C | Neither outer side can supply the whole group. |
| `Merged<J, C>` and A | The tuple supplies both. The inner request can use J and C in turn. |
| J and C, with B specialized to `(J, C)` | The right side wins. The left contains both types but cannot lend them simultaneously. |

[MergedOperand](MergedOperand.lean) keeps a written place's reservation
root separate from its projected slots. [The origin proof](MergedOrigin.lean)
follows an omitted loan through nested owners to an eligible path that
respects every explicit reservation. [The frame](MergedFrame.lean)
checks this for the whole list.

[Passing](MergedPassing.lean) restores entry order and maps each logical
place to its physical address. [Erasure](MergedRuntime.lean) removes
references to Phantom parts. Every surviving occurrence yields one
pointer with no distinctness guarantee. In the [mixed call](MergedExamples.lean)
the addresses are 19, 10, 10, 18, 11. The Phantom reference at 18
disappears and both occurrences of 10 remain. The stream is the contract
for backend lowering. Machine code correspondence is a separate check.

### Borrowed tuple and Merged lookup

[The tuple rule](../../../spec/49-proposed-drop-contracts.md) separates
the type, the contract position and the permissions needed to fill it.
For example, `&mut (Journal, (Cache, ()))` occupies one position. A caller
can write one place of that exact type or a group containing journal and
cache places in order. Omitting the argument asks for those two permissions
individually. In the body they have separate positions.

[BorrowFields](BorrowFields.lean) exposes the components in the body.
[BorrowParts](BorrowParts.lean) gives each request an entry number and a
path. The validity judgment numbers tuple fields independently with
`zipIdx`. A repeated permission type has distinct occurrences. An exclusive
`Merged` adds side edges, while a shared one has the requests of a pair.
[BorrowExamples.agreement](BorrowExamples.lean) proves that expanding
the exposed components gives the same ordered identities as expanding
the original request, including after associated types are reduced.

[BorrowWritten](BorrowWritten.lean) checks the whole or grouped spelling.
[BorrowReserve](BorrowReserve.lean) reserves every checked explicit place,
including those in later entries. [BorrowBlock](BorrowBlock.lean) applies
the following decisions to the remaining positions.

1. [BorrowSearch](BorrowSearch.lean) agrees with ordinary permission choice
   at an exact type. [BorrowSequence](BorrowSequence.lean) processes requests
   in order. A successful selection stays fixed.
2. [BorrowSource](BorrowSource.lean) routes each remaining request to the
   newest mutable owner with an eligible occurrence on some side.
3. [BorrowGroup](BorrowGroup.lean) collects each owner's requests. If they
   all come from a single exclusive `Merged` entry, each requested side
   forms its own group. Otherwise the owner must cover them together.
4. [BorrowDispatch](BorrowDispatch.lean) picks the first side satisfying
   each entire group. [BorrowCall](BorrowCall.lean) reads the selected
   places in call order. Two positions in one group have exactly the
   same decision, including every slot of the chosen side.

| Available in the body | Requested by the call | Outcome |
| --- | --- | --- |
| `&mut Merged<J, (J, C)>` | `&mut J, &mut C` | Both come from the right. |
| `&mut Merged<J, C>` | `&mut J, &mut C` | Neither side supplies both. |
| `&mut Merged<J, C>` | `&mut Merged<C, Merged<J, C>>` | Right, left, right. |
| `&mut J, &mut Merged<J, C>` | `&mut J, &mut C` | The outside journal wins. The cache comes from the right. |

[BorrowPaths](BorrowPaths.lean) proves that requests of one entry diverge
at a tuple field or a side. [BorrowSafety](BorrowSafety.lean) uses this to
prove exclusion over the entire result. If selected sites overlap, both
are shared or they belong to opposing sides of one entry. The frame proof
also checks written arguments against each other and against every
implicitly selected place. [BorrowCases](BorrowCases.lean) includes a
failure where switching to an older owner would have supplied both parts.

The input gives the resolved scopes in order, including the available
slots of each side, ordinary place rights and typed explicit operands.
The recursive model above builds those scopes and lowers the addresses.
Integration with by-value and proof entries remains open.

### Core Merged permissions

[The Core rule](../../../spec/49-proposed-drop-contracts.md) starts
with typed ordinary arguments and resolved places. [MergedPlace](MergedPlace.lean)
uses paths in a partition of ordinary storage into disjoint slots.
The ordinary rules provide that partition, including any element or
range evidence. The logical contents of a `Merged` are a pair of views.
A side projection has its declared type, but the two sides may alias.
[The loan decision](MergedLoan.lean) checks both sides against the same
outside arguments. A `none` operand requires an empty demand and reserves
no caller place.

| Operation | What the caller or body knows afterward |
| --- | --- |
| Read `m.left` and `m.right` together | Shared reads keep both contents. |
| Assign or replace a field of `m.left` | That field has its new value. Every observation of `m.right` is fresh. |
| Join branches after one lent `m.right` exclusively | Both sides of `m` are fresh before assuming the join parameters. |
| Pass `merged(j, j)` exclusively | The final pair contains the same fresh observation of `j` twice. |
| Pass that pair and also lend `j` to another argument | Separation fails before return. |

[MergedEffect](MergedEffect.lean) proves that an arbitrary valuation of the
forgotten side is possible. A snapshot keeps its identity across the
transition, so a fact about the old value remains a fact about that value.
[MergedReturn](MergedReturn.lean) builds one post-state and then reads
`final` from it. [MergedSchedule](MergedSchedule.lean) allows any pending
address to be visited next. Each visit removes one occurrence and preserves
the exact result, including the order and multiplicity of the final tree.
The [eight Core examples](MergedCases.lean) begin after source lookup.
The source selection above precedes these cases. The runtime judgment
uses the address map provided by ordinary place resolution.

### Contract argument lists and empty entries

[ContractList](ContractList.lean) decides full positional lists and sparse
named lists. [ContractColumns](ContractColumns.lean) aligns the result with
the selected public declaration. Implementation binders may differ.
Both positional and named lists skip fixed instruction registers and
flags under [RFC 0121](../../../spec/121-proposed-asm-code.md). Their
requirements remain in the aligned list. [ContractOutputs](ContractOutputs.lean)
places all results in the caller's scope, including returned facts and
permissions left unnamed. [SparseCases](SparseCases.lean) checks that
ordinary lookup can select that unnamed result.

Given a type with no parts, [UnitOperand](UnitOperand.lean) supplies an
operand of the declared type. A supplied borrow keeps its caller place.
A generated borrow has a fresh position in this activation and an
initialized empty payload. The positions in this example are zero-based.

| Public declaration | Input after `# {right: &mut actual, value: ()}` |
| --- | --- |
| `value: ()` | The written value |
| `read: &()` | Shared temporary at position 1 |
| `left: &mut ()` | Exclusive temporary at position 2 |
| `right: &mut ()` | The caller's place `actual` |

[ContractRequest](ContractRequest.lean) proves distinctness by recovering
the generating position from each fresh identity. [ContractLifetime](ContractLifetime.lean)
shows that the frame keeps these bindings during any number of body
steps and releases them on return. This describes logical places. It
does not require runtime storage for zero-sized values. RFC 0049 extends
the rule to all well-formed entries without parts. [UnitCases](UnitCases.lean)
checks that a nested pair of units still differs in type from a unit.

[The frame judgment](ContractFrame.lean) checks ordinary caller rights
and the entire list of proof and permission obligations. [ContractPlan](ContractPlan.lean)
instantiates the latter for single permission parts, including the
reservations from explicit empty operands. The borrowed block above extends this
to tuple groups and Merged lookup. [ContractCall](ContractCall.lean) uses the
same decision for generated and written calls. Even a continuation that
erases every operand requires a valid frame.

[Boundary examples](ContractBoundary.lean) distinguish failures of an
earlier ordinary proof or expression judgment from errors in `#`
arguments. Some fixtures tagged for empty contracts have no such arguments.
For these, the ledger links only the preservation of prior checks. The
proof does not claim a source run or certify ordinary proof search.

### Permission lookup and Drop signatures

[PermissionInput](PermissionInput.lean) collects the written generic, the
values visible in passed entries, or a default. A missing explicit
parameter fails before looking in scope. Agreement proofs and analysis
of which occurrences are readable remain separate obligations. The
existing [relay example](../../../issues/generics-from-contract-entries.md)
assumes inference from scope and cannot witness this decision.

[PermissionType](PermissionType.lean) expands known members of a selected
implementation. [PermissionParts](PermissionParts.lean) projects the
ordered occurrences. [PermissionNotation](PermissionNotation.lean)
preserves enough structure to distinguish `()` from `((), ())` in a
signature even when both have no parts. Merged-side boundaries survive
in that structure. The [borrowed block](#borrowed-tuple-and-merged-lookup)
uses these boundaries during selection.

[PermissionChoice](PermissionChoice.lean) searches eligible occurrences
of the exact type, newest unnamed first, then newest named.
[PermissionPlan](PermissionPlan.lean) reserves checked explicit arguments
and fills the omissions in order. Each chosen place restricts the next
search under the ordinary compatibility rule supplied by the caller.
The [call examples](PermissionPlanCases.lean) use whole places. Consider
an older read-only permission and a newer writable one of the same type.

| Call requesting a read then a write | Outcome |
| --- | --- |
| Both omitted | Reading the newer one blocks the write. No retry. |
| Only the write is explicit, using the newer one | The read gets the older one and the write succeeds. |

Three fixtures tagged for choice concern logical name resolution.
Their links cover propagation of an earlier error or an empty list of
requests. They supply no evidence for the priority order.

[DropSignature](DropSignature.lean) checks all three definitions and
compares the method through the ordinary override judgment.
[DropHelper](DropHelper.lean) rejects a direct call of the method.
The by-value library function ends its argument via the dictionary and
preserves the selected output type. [DropSupply](DropSupply.lean)
connects a supplied method to its exact sequence of field calls.
[The examples](DropSupplyCases.lean) include a partly moved table.
Returning its name leaves the rows behind. Their destructor needs
the arena even when Malloc is available.

### Generic Drop and Discard

[Admission](DropBound.lean) and [use](DropUse.lean) are separate decisions.
An unmarked type or associated type must be Discard. A bare `?Discard`
allows a linear argument, so the generic body can transfer the value to a
lawful destination but cannot silently lose it. Even a caller passing a
number cannot change that body check. A `Drop` bound supplies a dictionary.
The [generic obligation](DropGeneric.lean) checks every admitted contract,
including when other independent constraints narrow the substitutions.
The [member check](DropMember.lean) rejects conflicting Copy and
`?Discard` marks at declaration and checks selected outputs separately.
It preserves the surrounding context, including any Try information.

[Header checking](DropHeader.lean) assumes resolved, individually valid
bounds. It checks the type slots, receiver and every bound added or omitted.
The only additions are Drop and the unit result restriction on a marked
parameter. All other requirements, including equalities on either kind of
need, are compared by normalized identity. The [instance decision](DropInstance.lean)
uses just these extra obligations once the owner type is well formed.
[Ending a value](WrittenEnd.lean) then distinguishes two failures.

* An inapplicable written method leaves a linear parent. An otherwise
  authorized consuming pattern can transfer its fields. A later
  specialization cannot revoke that permission.
* Where a method applies, losing a required permission blocks its call.
  It still prevents taking the value apart.

[Container examples](DropCases.lean) include a Socket with only plain
fields, generic `first` with an arbitrary allocator identity and both
outcomes of taking a Shelf apart. [Member and parameter examples](MemberCases.lean)
isolate the class obligations. The earlier `VecIn` example illustrates
element transfer. The current Vec permits linear elements and the old
unmarked-Vec error no longer follows. The unmarked Maybe example already
fails at instantiation. These proofs distinguish those boundaries and
leave the decided fixtures intact. The [migration log](https://github.com/nikhilgarg28/proverb/blob/grounding-design/issues/assurance-arithmetic.md#2026-12-28-checking-generic-discard-obligations-for-pr-933)
records the differences. The correspondence passes still need to establish
resolution, access, effects and diagnostic sites from actual programs.

### Declaring and invoking Drop

[Chapter 49](../../../spec/49-proposed-drop-contracts.md) changes how
`Drop` interacts with `Discard`. The declaration, the applicable
implementation at the current types and the availability of a permission
at a particular call are three separate decisions.

* [DropDeclaration](DropDeclaration.lean) checks the declaration part of
  `values.drop.fields` on all resolved fields. A direct `?Discard`
  parameter is deferred. A non-Discard field requires exactly one
  choice among explicit linearity, writing a destructor and deriving one.
  Explicit linearity forbids either implementation even on an empty type.
* [DropStatus](DropStatus.lean) checks the revised classification in
  `values.drop.discharges`. No shared or mutable parts and exact unit
  `Gives` make an applicable destructor unconditional. An applicable
  destructor with requirements still has a call. An inapplicable
  written destructor leaves its enclosing linear obligation. An
  inapplicable derive leaves the obligations of its fields.
* [DropPayload](DropPayload.lean) compares resolved roots and paths for
  a consuming enum arm. Only the receiver itself can use the exception
  in its written destructor. This moves the individual obligations to
  the new locals. [DropDischarge](DropDischarge.lean) excludes exposed
  linear fields at every depth. Whole and opened presentations of the
  same fields agree on all successful call lists and final states.
* [CoreDrop](CoreDrop.lean) checks `core.ctx.drop` for a whole operand.
  Its route includes the concrete contract or the resolved dictionary
  and its contract. [DropTransfer](DropTransfer.lean) accounts for
  every holding on a move into a call, result or authorized pattern.
  [DropAgreement](DropAgreement.lean) proves the ordered source
  judgment equivalent to sequences of these Core primitives, for any
  checked call stage at each resolved site.
* [DropExamples](DropExamples.lean) exercises the two Session cases,
  the recursive Tree, the Seat payload, an ordinary guard and a
  linear ticket. Permission numbers label distinct entries in these
  examples. The general proof leaves the lookup of permissions and
  the construction of implementation evidence to their own rules.

This covers the source duties and Core primitive. It leaves the
[final Core destructor return](../../../issues/drop-final-state.md)
question open. The examples instantiate the formal judgments directly.

### Closing a place and ending its scope

Five rules connect a source use, the drop calls it requires and the
Core state left behind. The input is a resolved tree of places with
current terms, whole-value classifications and any enclosing duty.
RFC 0114 applies the Core check recursively. Under RFC 0049 only an
applicable **written** destructor demands the whole value on exit.

* [ImplicitPack](ImplicitPack.lean) proves `values.open.close` by
  rebuilding every field in declaration order for each whole use.
  A missing descendant is necessary and sufficient for failure of
  this initialization test. Dependent index equalities are a separate
  check. [LoanRestore](LoanRestore.lean) proves `values.open.borrowed`.
  Ordinary release uses the same reconstruction. RFC 0121 allows
  a writable memory operand to start with an empty frame place and
  still requires a final value.
* [FieldCleanup](FieldCleanup.lean) and [OpenedHome](OpenedHome.lean)
  give `values.open.owned` its two paths. An open ordinary value can
  leave its remaining fields to be dropped separately. An explicit
  linear duty survives ordinary opening even with no remaining fields.
  A whole supplied destructor has one call. A written destructor needs
  the complete value, including when overwriting it.
* [DropFields](DropFields.lean) handles `values.drop.fields-out` after
  the written method body. Only the outer receiver loses its own call.
  The remaining fields obey the ordinary rules. [FieldVisits](FieldVisits.lean)
  preserves every field position, including equal values.
  [CleanupRun](CleanupRun.lean) takes a certified ordinary call stage
  per destructor. It checks each site in the permission environment
  left by the preceding one. Full permission search and the final
  Core encoding at a destructor return remain separate obligations.
  See [the open decision](../../../issues/drop-final-state.md).
* [ScopeEnd](ScopeEnd.lean) proves `core.check.end`. Removal changes
  only the selected local. A hold anywhere on it prevents removal.
  Any open written destructor or outstanding linear duty blocks
  success at every depth. [ScopeReturn](ScopeReturn.lean) equates
  the owned-local return test with individual ends and checks the
  mutable, linear and hold premises. The rest of return is open.
* [CleanupEnd](CleanupEnd.lean) proves that the residual tree of every
  successful plan passes the content check. A tree that already passes
  it admits a plan with no runtime calls and no permission changes.
  [ExitExamples](ExitExamples.lean) covers the direct Core examples,
  nested partial moves, a permission needed by a later drop and other
  litmus projections. These are judgments on the relevant inputs.
  Checker correspondence and differential execution are later passes.

### Zero-sized values and foreign layouts

One useful test is an empty `Ticket` declared `!Discard`. Its size is
zero, its alignment is one, and it still has to be consumed. A C entry
point cannot take it as a parameter. A function returning unit can use
a C `void` result. Those decisions use different information.

* [ForeignValue](ForeignValue.lean) and
  [ForeignDeclaration](ForeignDeclaration.lean) check `trust.abi.values`
  and `trust.abi.type` on the resolved field tree **before erasure**.
  They take integer compatibility, runtime kind and the class judgments
  as inputs. Qualification checks private fields and unused declarations.
  An alias cannot qualify its target. The signature test covers value
  types. Checking contracts and publishing names are separate operations.
* [RecordLayout](RecordLayout.lean) characterizes the complete sequence
  of offsets by the least aligned position at each field and a final
  rounding step. [ForeignRecord](ForeignRecord.lean) specializes this
  calculation to qualified records and rules out zero-byte C values
  other than the void convention. [ForeignCases](ForeignCases.lean)
  includes the two-field litmus record and a record with both internal
  and trailing padding. [TargetLayout](TargetLayout.lean) relates
  `trust.layout` to `mem.layout` for a fixed target. Imports arrive
  with checked header layouts. The primitive table, target C layout
  inputs and ordinary implementation plans are explicit parameters.
* [EmptyLayout](EmptyLayout.lean) gives the exact zero-payload test for
  a record. [CellLayout](CellLayout.lean) places a cell and specifies
  every byte it covers. [EmptyProgram](EmptyProgram.lean) carries
  `types.zero-size` through target selection, indexing, transfer and
  erasure. Two distinct zero-sized slots have distinct identities
  and cover no bytes. A proof-facing size of zero due to overflow
  remains subject to the separate machine buildability check.
* [LinearHome](LinearHome.lean) checks `core.check.destruct` on the
  resolved whole place, taking the authority to open and the field
  projections from the place judgment. Ordinary unpack keeps the
  enclosing obligation. Explicit destruction transfers every field
  and consumes the enclosing duty. [HomeHistory](HomeHistory.lean)
  proves conservation and uniqueness for the `core.ghost.linear`
  inventory through any finite sequence of these changes.
  [Reassembly](Reassembly.lean) constructs a new duty distinct from
  the active and retired ones. The inventory constrains a checked
  operation. Permission to perform it comes from the place rules.
* [EmptyTicket](EmptyTicket.lean) checks moves, destruction and the
  enclosing obligation premise of scope exit. The [scope exit proofs](#closing-a-place-and-ending-its-scope)
  connect it to holds, field cleanup and open `Drop` checks. [PayloadEffects](PayloadEffects.lean)
  removes empty writes from a checked sequence while preserving the
  result or error for any state, byte writer and effect handler.
  Constructor, destructor and call effects stay in order.

These proofs concern the specification. The concrete compiler's type
resolution, target ABI tables and generated code need their own
correspondence checks.

### Blocks and pointer representations

For `mem.model`, [BlockMemory](BlockMemory.lean) relates the internal
block and byte offset to the raw machine. A span must be contained in a
single live allocation. A raw read with alignment one gives an equivalent
bounds test. Typed access still needs its own rights and alignment.
[BlockHistory](BlockHistory.lean) follows a birth, a retirement and
another birth. The new allocation can have the old address while the old
pointer remains out of bounds.

For `ptr.offset`, [ClaimOffset](ClaimOffset.lean) accepts evidence about
**every memory compatible with the stake**. In the extent example the
second eight-byte cell fits a sixteen-byte allocation. A stake promising
eight bytes still leaves open an eight-byte allocation where the cell
does not fit. [CorpOffset](CorpOffset.lean) specializes this judgment to
each machine Corp and uses its world invariant to find the remainder of
the stake, including the holdings of stored values. The result keeps
the stake and fixes the exact location. To represent that location as
a pointer, an actual world needs a placement that keeps the cell away
from zero. [OffsetRun](OffsetRun.lean) gives a sufficient placement
condition and proves range containment for every element size.

[RunPosition](RunPosition.lean) distinguishes choosing a slot in a
region from moving within its run. The path ends in the absolute slot.
Offset zero preserves the location. Starting at slot 3 and moving four
slots reaches slot 7, even at zero stride. Appending each relative
index to the path would break both laws. Direct and successive offsets
agree on the entire location and their proof obligations. The numerical
slot in the typed machine distinguishes locations within a fixed region.
The proof does not identify locations across regions by their numbers.

[PointerValue](PointerValue.lean) covers copying and access for
`types.ptr`. The caller supplies the usable rights per type and operation.
[PointerABI](PointerABI.lean) takes the C pointer width and alignment as
inputs and represents the immediate option in one word. Only absence
maps to zero. [PlacedOrder](PlacedOrder.lean) proves that comparing
the encoded words agrees with both logical equality and order. Failure
to fit a word on a narrow target identifies a bad placement. It gives
no new source diagnostic or permission to truncate.

RFC 0121 qualifies the chapter 2 and 9 cast prohibition. Chapter 149
distinguishes a block address from the numerical observation. For
`core.rval.addr`, [CoreAddress](CoreAddress.lean) starts with a resolved
source and writes the word to exactly one register at a permitted asm
input. [AddressExamples](AddressExamples.lean) checks signature roots
and the address and bounds obligations of the slice loop. For
`core.asm.mem.ptr`, [PointerOperand](PointerOperand.lean) composes
with the ordinary checked read for the requested addressing form and
access mode. Any failure there survives. The pointer rule requires a
64-bit target address and a read of a `u64`. [OperandCases](OperandCases.lean)
links the shared read to a named register exit and checks that the
pointer slot and the referent require separate rights. This leaves the
ordinary place rules, general enum layout and machine instruction
selection to their respective judgments.

### Pointer comparisons and logical identity

[PointerSpace](PointerSpace.lean) uses the existing
[ghost model](../../Proverb/Identity.lean) for a cell's origin and path.
A location also carries a block and a byte offset. In one execution,
each block has a base word. Add the offset modulo 2⁶⁴ to obtain the
observable address from chapter 149. A pointer has a positive address.
A bare logical location can have address zero. This interpretation also
covers zero-sized elements and old allocations whose storage has since
been reused.

[PointerOrder](PointerOrder.lean) gives the four comparison entries
of `gen.std.pointer` and proves the model laws on all pointers in that
execution. [PointerCall](PointerCall.lean) admits same-type data pointer
operands and borrows the pointers. No pointee operation or permission
is required. [PointerCases](PointerCases.lean) compares two different
allocations, exhibits equal addresses at a block boundary with different
bounds and reverses the order by changing only the placement.

[PointerIdentity](PointerIdentity.lean) covers `mem.cell.identity`.
A copy retains the full location. Distinct slot paths survive even at
stride zero. The issuance history prevents a fresh origin from colliding
with a previous one. Transport cannot substitute one cell for a different
cell that compares equal. Access here tests an exact location against
the rights already available for the requested type and operation.
Erasure commutes with any encoding of the underlying block addresses.
The proof preserves list length and arbitrary surrounding state.

[AddressUse](AddressUse.lean) checks the contexts for `mem.addr` after
method resolution. A block address is logical. The word of a pointer or
nullable pointer can also be an asm input outside a closure. The fact
that a location has a positive address comes directly from a grant at
that location. This leaves ordinary reasoning by equality available.

[AddressWitness](AddressWitness.lean) and [PointerReturn](PointerReturn.lean)
give the exact outcome of `core.rval.ptr` at a resolved exit. The input
includes the register's word, class and readability for a copy, the
requested and supplied snapshot types, and the result of checking the
address proof. An unnamed value cannot be recovered even when some
pointer has those bits. [ReturnCases](ReturnCases.lean) proves that
returning a named pointer leaves the word and caller state unchanged.
If the word came from one pointer and the program names a second pointer
at that address, the returned value is the second one.

The fixture witnesses cover these projections of the programs. Claims
about entering asm, correct grant creation, memory instructions, optimizer
constraints and physical layout remain with their respective rules.
The numeric comparison and register results here are semantic judgments.
The endpoints that prove agreement with emitted code remain open.

### Compiling tuple comparisons

[TupleCatalog](TupleCatalog.lean) describes the comparison declarations of
`gen.std.tuple-impl`. The catalog has one entry per head. It includes the
four runtime and four model classes at arities zero through twelve, with
`PartialOrder` from chapter 60. It also includes the four runtime classes
on arrays, slices, options and results. A separate judgment supplies the
model relations for their carriers.

[LibraryBuild](LibraryBuild.lean) sends each supplied declaration through
the ordinary declaration stage. A missing or invalid entry prevents the
build even if no client uses it. [LibraryUse](LibraryUse.lean) looks up
an entry and checks the requested class at every component. This starts
after ordinary resolution, so a request for a parent class uses the
already resolved parent dictionary. [TupleLinks](TupleLinks.lean)
proves agreement on admission with typed equality, typed order and
visible logical evidence. Even an empty value needs the full set of
component dictionaries.

[LibraryProgram.possible](LibraryProgram.lean) characterizes successful
builds and uses together. Each listed declaration must check and each
request must have a listed key and all its evidence. Repeating a use
or adding clients cannot change the checked library or a common result.
The [client tests](../TransformationTests.lean) instantiate this with
prechecked templates, a check on imported keys, repeated tuple calls
and a missing unused slice declaration.

[LibraryLink](LibraryLink.lean) erases model operations. For a runtime
instance, [LibraryCode](LibraryCode.lean) either keeps a table of
component methods or replaces each slot with its target. For every
finite call tree and interpretation of those methods both choices
preserve the result, failures and state. The declaration, signature,
ABI and proof dependencies are unchanged. [TupleCode](TupleCode.lean)
instantiates this language of calls with fieldwise equality and
lexicographic order. The latter returns exactly the direction and number
of fields inspected by the typed scan, including an unordered result.
[LibraryCases](LibraryCases.lean) checks the calls in order.

This covers a fixed instance at a supplied concrete interface. The rest
of `gen.compile` still needs the general instance selection, layout,
adapter and proof visibility rules. Checking actual source declarations
and emitted code belongs to the later correspondence passes.

### Lifting logical relations

The [logical hierarchy](LogicalLift.lean) interprets `gen.std.logical`
with the accepted partial order amendment in chapter 60. The same
logical carrier and predicates are used at all levels. For every carrier,
[LogicalMembers.characterized](LogicalMembers.lean) proves both directions
between the laws and the proof signatures of the requested level. The
`TotalOrder` case includes both parents and the proof by cases from
RFC 0179. It uses the same law judgment as [trait calls](LawTotalOrder.lean).

[LogicalPlan](LogicalPlan.lean) checks a tree of resolved declarations.
The output preserves each key and the position of each component.
A missing declaration or a hidden key at any depth blocks selection.
The proof builds a finite witness to the failure. A successful lookup
continues to return the same tree when more of its environment becomes
visible. The inputs already identify the heads and their required
children. Finding those candidates in source is a separate obligation.

[LogicalEntry](LogicalEntry.lean) composes the checked entries for sums,
options, sequences and products. [LogicalFields](LogicalFields.lean)
connects these judgments to recursive equality derives and set membership.
The rules for individual types determine which of these implementations
exist. For example, `product_laws` proves closure at every arity, while
tuple lookup stops at twelve. [LogicalUse](LogicalUse.lean) checks that
any two successful paths yield exactly the same logical term. In the
sequence case a true equivalence comparison is characterized by visible
evidence, equal lengths and related elements at every position.

[Examples](LogicalExamples.lean) include sequences of options whose keys
ignore one field, a partial relation that fails on a singleton sequence,
and a hidden declaration reached through an empty payload. The float
fixture uses [the IEEE clamp proof](IeeeClamp.lean). The rejection of
`std::boards` occurs during name resolution and provides no evidence
about logical traits. The combined review with #951 checks the additional
generic order call and both member examples.

### Declaring and calling laws

For `gen.trait.laws`, start at [LawProgram](LawProgram.lean). Its input
lists every resolved law slot of the implementations, including omitted
definitions. Its successful output contains the checked declarations and
the selected dictionary, member, arguments and exact fact. The proof of
`sound` follows the same witness route as the invocation. The theorem
`unused_law` rules out success if *any* declaration has a counterexample.

* [LawSurface](LawSurface.lean) classifies the proof-returning logical
  members. A trait may have none. The input to [LawInstall](LawInstall.lean)
  is the aligned signature and the ordinary proof judgment. An omitted
  definition can use a checked default. A failed override cannot.
  [LawDictionary](LawDictionary.lean) checks the whole list before use.
* [LawApply](LawApply.lean) describes a signature as a sequence of
  binders. Each step substitutes the actual argument into the remaining
  signature. [LawMeaning](LawMeaning.lean) proves that a universal proof
  justifies every legal application and conversely. This works without
  deciding the propositions. [LawInvoke](LawInvoke.lean) commutes with
  evidence substitution, including when the call fails.
* [LawTotalOrder](LawTotalOrder.lean) interprets the example over an
  arbitrary carrier. Given the parent equivalence, the six proofs are
  jointly equivalent to [Total](ModelOrder.lean). The two directions of
  a tie use `le_antisym` and `le_of_equiv`. RFC 0179 requires the proof
  by cases. Both `cmp` guarantees follow for ordered runtime types.
  The `u32` instance also checks the concrete comparator at every pair.

[LawApplications](LawApplications.lean), [LawExamples](LawExamples.lean)
and [LawUses](LawUses.lean) isolate the law judgments of the 28 attributed
fixtures. The companion review adds the two [OrderMember](OrderMember.lean)
fixtures with the amended example when RFC 0179 is present and accepted.
The same proofs are indexed in both trees. Where a fixture also exercises
permission or runtime rules, the link covers the law portion only. For
example, the client of a default law has valid forwarding even though an
unrelated assertion needs `Abort`. The unused standalone false proof and
the two weakening lemmas exercise universal proof obligations outside a
trait. These judgments assume resolved, well-formed signatures, a coherent
evidence environment, and the ordinary argument and proof judgments. They
do not establish that the checker recovers these inputs from source.

### Logical arguments after trait selection

In `impl<a: AllocId> Tagged<a> for Owned<a>`, applying the bound
`Tagged<b>` to `Owned<a>` leaves an obligation about `a` and `b`.
The ordinary head has already determined the implementation.
[Chapter 44](../../../spec/44-proposed-impl-termination.md#sizes)
specifies this ordering. [Chapter 138](../../../spec/138-proposed-constants.md#const-parameters)
allows all logical domains. The allocator in the original chapter 7
example illustrates the identity parameter. The current allocator
interface is specified separately by the memory rules.

[IndexRequest](IndexRequest.lean) checks declared and actual domains
and preserves every typed variable, named constant or literal.
[IndexProof](IndexProof.lean) requires a proof at each corresponding
position, including repeated occurrences. The proof judgment is a
parameter. Logical values need no general equality algorithm.
[IndexUse](IndexUse.lean) composes the ordinary selection judgment
with those obligations. Success preserves the witness, its original
substitution and the actual requested terms. Changing the request or
the available proofs cannot select another implementation. Any sound
interpretation must equate the two lists of values on success.

[IndexRoute](IndexRoute.lean) follows written evidence through its
specialized dictionaries. Substituting the path and using the caller's
evidence commute even on errors. [IndexNormal](IndexNormal.lean) gives
the exact normal-form instance for the Core comparison. It assumes
already normalized inputs or a supplied normalization function.
Constructing the table of well-formed evidence and deriving the
normalization belong to the surrounding rules.

Of 25 attributed fixtures, two test `Tagged` directly and one tests
a non-opaque parameter. [IndexCases](IndexCases.lean) covers these.
The other 22 use logical members, models or observer expressions.
[IndexViews](IndexViews.lean) isolates those distinctions, including
two receivers modeled by `Nat`. These examples give no extra evidence
about nonempty trait indices. The nullary member applied to `7` fails
arity. Its current translation diagnostic P0300 is outside this claim.

### Aligning trait signatures

A trait and its implementation can give their parameters different
names. The selected implementation may also spell out a logic member
where the trait invokes it. [RFC 0041](../../../design/rfcs/0041-range-loops.md#revised-rules)
changes both the comparison and the contract seen at a concrete call.
[RFC 0148](../../../design/rfcs/0148-deref.md#accepted-rules-that-change)
adds the implementations of the receiver's supertraits. The coverage
audit reads the Rule and Revision or Change columns by name. This
keeps amendments distinct from example lists and decision logs.

[ContractAlign](ContractAlign.lean) takes resolved binder identities
in order on each side and gives each occurrence its position. Free
locals have a disjoint representation. Self has a fixed substitution.
Projection lookup takes the associated member and the full aligned
application. The names in the two signatures can change independently
by any injective renaming. [ContractBody.invariant](ContractBody.lean)
proves that the entire result stays the same, including any error.

[RestateTerm](RestateTerm.lean) gives two definitions of an authorized
spelling. The inductive judgment permits a single layer at each original
application. A finite search enumerates these spellings and compares
the submission against them. Lean proves each direction. Newly inserted
bodies are never searched. Arguments already present in the declaration
can have their own expansions. A provider must be the selected
implementation or a selected supertrait implementation for the full
receiver. The ordinary opening check still applies.

[ContractCheck](ContractCheck.lean) retains both published signatures
and constructs the exact body goal. [ContractBody](ContractBody.lean)
submits the original body under this goal to any ordinary body stage.
An invalid signature prevents that call. A concrete caller sees the goal,
while a bound exposes the original. [ContractPublish](ContractPublish.lean)
shows that each published binding is visible throughout its audience
and importing it requires no local opening evidence. Resolution, type
formation, choice of provider and ordinary checking of the body itself
are inputs to this comparison.

The 61 attributed fixtures include five that fail during resolution.
The ledger pins their diagnostics separately. The other 56 map to
semantic examples, including a written-out `DerefMut` guarantee and
the equivalent `unfold!` in [RestateExamples](RestateExamples.lean).
Changing the receiver, substituting the old value for the final value
or using an unrelated provider fails. [RestateLaws](RestateLaws.lean)
also rejects taking a second step inside a newly inserted body.

### What a method call reveals

The [legacy contract rule](../../../spec/07-generics.md) names a
proposed revision. [RFC 0046](../../../design/rfcs/0046-unfold-term.md)
explicitly retains the access rules of RFC 0008. [RFC 0041](../../../design/rfcs/0041-range-loops.md)
changes the signature a concrete call sees when the implementation
legally restates the contract. These are the authorities used here.

[MemberKnowledge](MemberKnowledge.lean) computes the visible bindings
of an already resolved call. A regular call returns the signature alone,
even when code is available. Explicit access requires a checked logical
definition and the chapter 22 judgment. [MemberAccess](MemberAccess.lean)
shows that every returned equation has an authorized, supplied source.
An inherited method or a call available solely by parameter evidence
remains opaque in either build. A successful override exposes exactly
the concrete signature used to check its body.

[MemberExamples](MemberExamples.lean) projects the nine linked fixtures
onto the use of declared facts and the explicit opening decision.
An output of type `u32` alone permits the counterexample `1` to a claimed
guarantee of zero. A declared `gives` is available through recursion and
bounds. These claims concern what the caller may use. Runtime execution
and general proof search have their own obligations.

### Checking and inheriting a default

[MethodDefault](MethodDefault.lean) builds a check at the declaration
site, with a rigid Self, a declared goal and the interfaces of the
other methods. Changing their bodies leaves the check unchanged.
[MethodSchedule](MethodSchedule.lean) starts from the trait declarations
in scope. Every successful trace checks each runtime and logical default
once. A failing trace identifies a real rejection at that original site.
Imports can repeat a key. Receivers and overrides cannot remove a job.

[MethodInstance](MethodInstance.lean) proves that the same saved result
serves every inherited call. It replaces Self throughout the body and
interface and agrees with the omission branch of override selection.
[MethodReuse](MethodReuse.lean) proves that consulting a complete result
table preserves the dependency verdict, even when the graph has a cycle.
An incomplete table stops the review. The library and ordinary body
judgment are inputs to this rule.

The thirty attributed examples include three free functions in
`types-param/logical-generic-modifiers*`. Their projection to this stage
is empty. [MethodCases.no_methods](MethodCases.lean) records that fact
only. These fixtures cannot establish a syntax verdict here. The cycle
through unused values in `mutual-defaults-rejected-variant-2` still has
two readings under `core.check.generic-logic`.
[MethodDependencies](MethodDependencies.lean) checks both. The guarantee
of one check per declaration holds under either policy.

### Replacing a default method

[OverrideContract](OverrideContract.lean) compares aligned runtime or
logical declarations after substitution and consistent renaming.
Permitted one-layer restatements enter via the same expanded bindings
used for signatures. Modes and generic binders and bounds must also
match. The alignment and choice of permitted openings are separate
obligations under `gen.trait.contract` and `gen.trait.contract.restate`.

[OverrideMember](OverrideMember.lean) takes an arbitrary ordinary body
judgment. A supplied method has exactly the same outcome with and without
a default. On success the body has the declared goal, the proof
dependency points at that implementation, and clients see the view
required by RFC 0041. A mismatch or a failed body remains an error even
if a valid default exists. An omitted method needs a specialized key
for an already checked default.

Both positive fixtures for `gen.trait.default.override` omit the first
method and define a required second method. [OverrideCases](OverrideCases.lean)
adds direct successful replacements in both modes and negative controls
for the signature, missing method and body.

### Ordering generic logical evidence

Which proof does a call through a helper need? Start with the written
evidence, follow requirements, supertraits and associated bounds, and
substitute the caller's arguments into the helper's environment. A proof
job is identified by **both** a declaration and its inputs. Combining two
uses of a helper at different inputs can invent a cycle. Default bodies
and overrides can also have different dependencies. See
[WitnessRoute](WitnessRoute.lean), [LawTarget](LawTarget.lean) and
[ProjectedCases](ProjectedCases.lean).

[LawTrace](LawTrace.lean) accounts for every reference in a prepared
finite plan. A helper may share its caller's rank. A dependency on
previously established evidence must strictly decrease it.
[LawOrder](LawOrder.lean) relates freedom from strict cycles to existence
of such ranks. [LawClosure](LawClosure.lean) justifies discharge from
earlier results. [LawRecursion](LawRecursion.lean) retains ordinary
termination obligations even for an unused template.
[LawReport](LawReport.lean) identifies a single representative per cyclic
component and relates the report to witness chains.

[LawReview](LawReview.lean) distinguishes an incomplete plan, a rejected
plan and admission. The rules operate on resolved inputs. Constructing a
finite symbolic plan for arbitrary expressions, including growing
wrappers, remains open. Ordinary kernel and termination checks are inputs.
[CycleCases](CycleCases.lean) keeps the two readings of unused function
references separate pending an owner decision. A tool's P0300 limitation
does not settle those examples.

### Diagnosing an opening

RFC 0046 retains `logic.unfold.diagnostic` and extends access diagnostics
to written signatures. `OpeningFault` defines each failed condition
on the same resolved caller, owner and checked declaration used for
access. `OpeningAdvice` gives ordinary visibility priority. Any order
of the remaining reasons yields identical successes. `OpeningReport`
proves that the selected condition actually failed and preserves the
location, opening form, callee and both contexts in the diagnostic.
A typed list limits advice to the available remedies. A suggested
destination must itself have authority to open the definition.

`ReportedUse` connects this decision to ordinary lookup, strategy
names and signature applications after independent call obligations
are met. `OpaqueProof` passes only the unexpanded goal and declared
facts to ordinary proof checking. Changing a body cannot change the
successful result. Failure identifies the exact application in the
goal and suggests opening it only in an authorized context.

The inputs include the highlighted occurrence and the ordinary
resolver's available declared lemmas, legal explicit implementations
and reachable relocation sites. `ReportCases` exercises the three
package judgments, including their required message fragments.
The rule leaves presentation and numeric diagnostic codes open.

### Requiring checked logical definitions

`logic.unfold.checked` starts at a resolved source declaration. Its
component supplies ordinary typing and totality judgments, the graph
of resolved dependencies and the results of earlier evidence checks.
A bodyless trusted declaration contributes no equation. Runtime code,
permission steps and incomplete definitions also fail at this boundary.

* `EvidenceOrder` distinguishes ordinary dependencies from demands for
  an earlier body, proof, name or strategy result. Rank cannot increase
  along a dependency and must decrease along each such demand. Counting
  reachable sources, including duplicates, constructs a rank whenever
  no path leads back across a strict edge. This accounts for arbitrary
  helper chains. `EvidenceGraph` relates this order to the signature,
  strategy and proof dependency graphs.
* `EvidencePrior` requires all reachable strict prerequisites to have
  passed their earlier checks. `CheckedBody` also requires successful
  typing and totality of the actual declaration. A cycle of ordinary
  calls alone passes the ordering test. `CheckedRecursion` instantiates
  the separate totality test for self-recursion and recovers the
  well-founded call relation under the existing projection condition.
* `CheckedUse` checks the ordinary application and access. `CheckedReplay`
  recovers the arguments from the full application and reconstructs
  the equation from the unique checked definition. Two successful
  derivations for the same application agree on the entire receipt.
  Altering the right side fails even with the current revision number.
* `CheckedEquation` checks every leaf used in written conversion. It
  proves the resulting equality using congruence and substitution into
  checked sources. Named definitions and generic openings share the
  same reconstruction judgment.

`CheckedCases` and `EvidenceCases` cover the opening, computation and
cycle decisions of the eleven linked fixtures. The computation examples
isolate fact visibility, opacity and the indicated arithmetic results.
Full source elaboration and execution remain separate. In particular,
`core.check.generic-logic` still needs graph construction from dispatch,
including inherited defaults, and the ordinary checking judgments.

### Opening generic members and trait defaults

[`logic.unfold.defaults` and `logic.unfold.generic`](../../../spec/22-logical-unfolding.md)
govern two different ways to use a member. A default can rely on the
declared contract and laws of another member. Opening a body also
requires a concrete source declaration available in the environment
where the call was checked.

[DefaultBody](DefaultBody.lean) checks the declaration interface at
a fresh, rigid Self. Replacing all the member bodies leaves the input
to the default check unchanged. [DefaultSchedule](DefaultSchedule.lean)
labels paths of the signature scheduler with the actual jobs fired.
Every successful path checks each requested declaration key exactly
once, even when that key occurs repeatedly. A failed path identifies
a rejection by the ordinary abstract body judgment. The latter is a
stage parameter. These results cover every finite batch with a
feasible dependency order.

[DefaultAccess](DefaultAccess.lean) separates the instantiated
interface from the optional body owner. An explicit override uses
its own implementation context. Inherited and bound-only slots
supply no body. [GenericBody](GenericBody.lean) checks the assigned
head at the declaration's abstract parameters and requires every
residual evidence assumption to come from the declared bounds.
[GenericAccess](GenericAccess.lean) retains every ordinary candidate
slot through lookup. Dropping one because it has no body could make
an ambiguous request appear unique. Every successful receipt fixes
the full argument vector. Development and release decisions agree
even on the exact equation.

[DefaultCases](DefaultCases.lean) and [GenericCases](GenericCases.lean)
exercise the relevant subjudgments of six default and four generic
fixtures. They include a nested inherited call, an explicit override,
a trait signature, a captured model argument and a concrete-only
implementation at abstract and concrete receivers. These judgments
consume resolved candidate lists, declared assumptions, normalized
types and the residual obligations of ordinary entailment. They do
not perform inference, discharge the obligations of the original
body or prove correspondence with either compiler.

### Who can open a logical body

An alias of `Wrap<u32>` and `Wrap<bool>` can share a receiver
context. An equation about one application still carries its own
arguments. Even two implementations that share a context cannot use
that fact to settle an ambiguity in ordinary lookup.

[BodyContext](BodyContext.lean) implements
[`logic.unfold.context`](../../../spec/22-logical-unfolding.md)
at resolved, instantiated receiver types. Placement must already
succeed. Context equality reduces to equality of the compilation
tree, module path and outer constructor. [BodyDirection](BodyDirection.lean)
proves that permission passes down to authorized descendants and
that mutual access forces identical contexts. This covers arbitrarily
deep aliases and subtrees, including divergent paths and shared files.

For `logic.unfold.lookup`, [BodyLookup](BodyLookup.lean) consumes
the ordinary distinct candidates, effective path visibility, coherence
and the application test on the actual arguments. An applicable
candidate without a body still counts for uniqueness. Selection
precedes permission. If two callers can open the same resolved
application, both obtain the same equation. The named strategy path
agrees on permission for that checked supply.

[BodySite](BodySite.lean) derives the caller from the declaration.
A lexical proof block keeps the enclosing context. A nested named
helper starts its own. Neither a client nor release specialization
can supply a missing receiver. For a checked free helper,
`logic.unfold.helpers` requires only the directional home test
after ordinary admission. A signature with the same supply and
arguments gives the same receipt or the same absence of a receipt.
An introduced call remains opaque until separately opened.

[BodyCases](BodyCases.lean) and [HelperCases](HelperCases.lean)
cover the access decisions in the 15 context, 18 lookup and 14
helper examples, some of which appear in several sets. The examples
start after ordinary resolution and stop at the resulting equation
or strategy goal. They do not establish the upstream candidate set,
implementation placement, body checking or the final solver verdict.

### Retaining an unfolding equation

Consider a proof that `wrapper(n) === next(n)` followed by one that
`next(n) === n + 1`. If a block returns their composition, the caller
can reverse it to prove `n + 1 === wrapper(n)`. Neither intermediate
statement enters the caller's context. The bodies the caller can open
remain exactly the same.

This is the boundary between
[`logic.unfold.scope`](../../../spec/22-logical-unfolding.md) and
[`logic.eq.use`](../../../spec/05-logic.md).
[EquationValue](EquationValue.lean) checks the arguments of `sym`,
`trans`, `congr` and `subst` at their instantiated types.
[ProofBlock](ProofBlock.lean) checks ordinary proof terms against a stack
of statements. A proof by written unfolding produces the equation of the
expanded sides. [ProofBoundary](ProofBoundary.lean) checks its result
against the expected type, live captures and audience.
[ProofUse](ProofUse.lean) proves by induction that each successful
binding adds exactly one true statement when the starting facts and
the particular opening equations used are valid. The proof works for
any congruence respecting the meaning of propositions. At fixed ordinary
argument obligations, retaining proofs preserves comparison and access.

[ScopeReduction](ScopeReduction.lean) distinguishes beta, let and
known match arms from ordinary calls. Further openings need the
separate permissions of [RFC 0101](../../../spec/101-proposed-proof-strategies.md).
The automatic decision exception of
[RFC 0113](../../../spec/113-proposed-deciding-propositions.md)
uses the ground decider test. [ScopeSearch](ScopeSearch.lean)
proves that plain solvers see the same goal as if the expanded term
had been written directly. Compute sees no extra facts.
[ScopeLinear](ScopeLinear.lean) separates the identity of a normalized
atom from an equation constraining its arithmetic value.

[HolePolicy](HolePolicy.lean) gives the automatic equality steps of
[RFC 0104](../../../spec/104-proposed-proof-holes.md) a common
interpretation. For every successful stack history and valid branch
inputs, `preserved` proves the following consequences.

* [HoleEquation](HoleEquation.lean) can use an equation in either
  direction or join two facts once.
* [HoleArm](HoleArm.lean) instantiates a match fact at a known arm.
  At most one equation links the known value to the match subject.
* [HoleArguments](HoleArguments.lean) leaves exactly the differing
  arguments as goals after earlier alternatives fail. A dependency on
  a differing argument blocks this step. Proving the remaining goals
  justifies the original application equation.
* [HoleValue](HoleValue.lean) reads the goal and facts again at a known
  value. This preserves their meaning. It is the only automatic step
  that can replace occurrences throughout both.
* Linear comparison identifies identical atom keys. Other replacements
  require an explicit request under
  [RFC 0120](../../../spec/120-proposed-without-rewrite.md).

[ProofExampleModel](ProofExampleModel.lean) interprets two openings
while distinguishing unrelated calls and different arguments.
`HolePolicy.composed` uses that model to separate a true local equation
from a fact available to the caller. [ScopeCases](ScopeCases.lean),
[ScopeNames](ScopeNames.lean) and [HoleEqualityCases](HoleEqualityCases.lean)
exercise the decisions behind the 27 scope and 12 equality fixtures.
Those links cover the relevant subjudgment. For instance the inference
examples supply an equality goal and the witnesses check whether the
given facts establish it. This leaves the inference policy in RFC 0088
separate. The model takes resolved types, captured identities,
normalized atom keys, arm evidence and the outcome of earlier search
as inputs. Full proof search and checker correspondence remain separate.

### Converting proofs across written openings

The additional expected-type conversion in
[`logic.unfold.open`](../../../spec/22-logical-unfolding.md)
uses two views of a resolved type. In `unfold!(small(i))`, removing the
marker leaves `small(i)`, while expanding it might give `i < 10`.
[WrittenEquality](WrittenEquality.lean) compares the two sides with
their markers removed. [WrittenCheck](WrittenCheck.lean) checks the
actual openings in the declaration before allowing this comparison.
The body can use its own signature as written. Other declarations see
only its expanded bindings. A mismatch rules out this additional
conversion. Ordinary equality and ordinary evaluation are separate.

[WrittenEquation](WrittenEquation.lean) constructs an equation from each
marker-free side to its expansion. It reverses the first and composes
with the second, using congruence for applications. The ordered list of
premises is precisely the checked instances on both sides. This works
when there are openings at several depths and when substituting an
argument drops a nested call. [WrittenEvidence](WrittenEvidence.lean)
proves each premise is licensed and proves soundness for any congruence
validating the instances. [WrittenConversion](WrittenConversion.lean)
distinguishes equality holes (U1) from transporting an existing proof
(U2). The transparent kernel uses reflexivity or conversion. With sealed
bodies, it receives the explicit equation proof or transport along it.
Both modes have identical source decisions, endpoints and dependencies.

The [RFC 0101 amendment](../../../spec/101-proposed-proof-strategies.md)
allows a strategy to use equations from `names!`.
[WrittenStrategy](WrittenStrategy.lean) connects the ordinary access and
equation judgments to ordered opening. Every applied definition traces
back to a permitted path, even in a forwarded subset. A proof of the
resulting goal justifies the original goal. Grants do not change U2.
[WrittenCases](WrittenCases.lean) and [WrittenExamples](WrittenExamples.lean)
exercise the relevant decisions in 33 fixtures. For a fixture that ends
with a search or arithmetic check, the witness covers which applications
can open and what proposition reaches that check.

[RFC 0120](../../../spec/120-proposed-without-rewrite.md) removes the
earlier reference to the `rewrite` statement. The internal
equation proof for sealed bodies remains applicable.

### Checking openings in signatures

[`logic.unfold.signature`](../../../spec/22-logical-unfolding.md)
has two separate obligations. First, a written opening in the signature
must succeed in its declaration. Second, the declaration must be
checkable without assuming its own result.

[SignatureCall](SignatureCall.lean) matches a resolved application and
checks the path, declaration context and ordinary call obligations.
[SignatureTree](SignatureTree.lean) checks written children before
substitution. An argument that disappears during substitution still
contributes its receipt. A call inserted by substitution stays a call.
[SignatureEntry](SignatureEntry.lean) checks the resulting type against
the audience. [SignatureFields.cut](SignatureFields.lean) identifies
the entire environment at any position in a successful signature.
A proof parameter or earlier requirement may discharge an obligation.
A later requirement or another postcondition cannot.

[SignatureView](SignatureView.lean) exports only the expanded bindings.
Any client can consume that view with no opening records. Restatement
compares the resolved expansions at aligned binder identities. A concrete
call selects the checked implementation signature and a call through a
bound selects the original trait signature. Computing the aligned trait
applications belongs to the broader restatement rule.

[SignatureProgram](SignatureProgram.lean) derives ordering constraints
from the local jobs, their written sites and their resolved body uses.
A body waits for the signatures it uses, including its own. An opening
waits for the body it names. [SignatureOrder](SignatureOrder.lean)
constructs a rank from finite reachability and proves that a rank exists
exactly when no opening closes a path. [SignatureCycles](SignatureCycles.lean)
reports the first such occurrence in input order. Ordinary recursion by
itself imposes no circular dependency.

[SignatureSchedule](SignatureSchedule.lean) and
[SignatureJobs](SignatureJobs.lean) allow any ready job to go first.
Every schedule terminates and agrees on the exact result table or on
failure. Each failure names an original job with a justified diagnostic.
[SignatureBatch](SignatureBatch.lean) applies this to signature checking
and any fixed body stage on the same resolved input. Already checked
imports and the body supplies, ordinary binding order, audiences and
call obligations come from their respective stages.

[SignatureCases](SignatureCases.lean) and
[SignatureExamples](SignatureExamples.lean) cover the signature
judgments of all eleven attributed fixtures. For example, the countdown
contract accepts `step(self, item, final!(self))` and rejects the version
that passes `self` twice because the expanded after-state differs.
These proofs concern the formal judgments. Running clients, type
inference, proof search and the choice of diagnostic wording are separate.

### Privacy after opening a definition

[OpeningIdentity](OpeningIdentity.lean) works on resolved identities
and fresh binders. Every atom in the instantiated body came from the
definition or from an argument substituted at an occurring slot.
Changing the caller cannot change a successful equation.

[OpeningScope](OpeningScope.lean) checks written paths against the
caller, the member and its container. Each successful acquisition
retains all earlier facts and adds one equation or statement. No
sequence of acquisitions changes a written permission or eligibility
for a strategy name. In particular, a visible wrapper may reveal a
fact about a helper that the caller cannot open independently.

[OpeningAudience](OpeningAudience.lean) represents an effective
audience by a union of regions over resolved module identities.
Containment of regions agrees with inclusion at every possible site.
[VisibleOpening](VisibleOpening.lean) checks every occurrence in the
expanded signature, including fields and helpers inside a definition.
A restricted container can narrow the audience of a public field.
The calculation of reachable paths and effective audiences through
re-exports and semantic exposure remains a module-resolution obligation.

[PrivacyCases](PrivacyCases.lean) and [PrivateAccess](PrivateAccess.lean)
cover the privacy judgments in all 18 attributed fixtures. The client
example that lacks an `Abort` value witnesses access to declared laws
only. Its later diagnostic belongs to a separate rule. Two older
field fixtures need reconciliation with RFC 0006 as recorded in
[the field issue](../../../issues/litmus-field-other-file.md).

### Rechecking after an opening

[OpeningRecord](OpeningRecord.lean) takes a checked supply, its
resolved context and its captured arguments. The receipt identifies
the definition, its exact version and the instantiated equation.
Every successful equation from a named definition gives the same
receipt at its instance. Ordinary resolution, typing, totality and
the application obligations are inputs to this judgment.

[PublishedOpening](PublishedOpening.lean) expands checked signature
fragments, keeping the structural fingerprint separate from the
opening receipts. The interface carries only the expansion. A version
edit still reaches users if the expansion itself stays the same.
[DeclarationInputs](DeclarationInputs.lean) gives each body a use of
its own signature. A supplied runtime body never becomes an input to
another body, including in a pair of mutually referring modules.

[ProofInputs](ProofInputs.lean) distinguishes calls, explicit
openings and grants. [ProofRecheck](ProofRecheck.lean) proves the
finite traversal agrees with unrestricted paths for all edits.
[ProofUpdate](ProofUpdate.lean) locates changed and removed versions
in reachable records. A strategy also reruns on a changed dynamic
read. Its read set belongs only to the declaration that ran it.
[OpeningErasure](OpeningErasure.lean) proves that removing opening
annotations preserves the entire residual runtime tree.

[DependencyCases](DependencyCases.lean) covers the dependency
judgments in all seven attributed examples. The scope is the inventory
of checked uses. Deriving those uses from source and proving that each
item can be checked from the recorded inputs remain separate work.

### Strategy names and body permissions

[NameList](NameList.lean) checks one literal `names!` at a resolved
proof site. It accepts the empty list, preserves order and repeated
uses, caps the list at 32 and reports the first unavailable path.
[NameGrant](NameGrant.lean) uses a lemma's statement even when its body
is unavailable. A definition needs a checked body and permission to
open it. [OpeningAccess](OpeningAccess.lean) checks the unit, module
path and canonical receiver. Ordinary path resolution, callability,
selection of a supplied body and its totality are inputs.

[NameGraph](NameGraph.lean) projects calls, openings, names and runs
from declarations, including both sides of suspended alternatives.
[NameSite](NameSite.lean) connects the list to execution. Its projection
theorem checks the graph against the other uses of this declaration,
the granted identities in order and the remaining declarations.
Rejection for a cycle at this stage means there is a return path
through a name or run. Ordinary call recursion has its own checks.

[NameEffect](NameEffect.lean) records a definition's version even when
the step never uses it. A match additionally records the instantiated
equation. Its semantic proof takes a valid template and a sound premise
checker. The recursion position is supplied by the equation rule.
[NameCases](NameCases.lean) and [NameExamples](NameExamples.lean)
cover the relevant judgments for all fourteen package examples,
including passing a list to a logical function and skipping a name
that cannot rewrite the goal. These witnesses start after resolution.

### Filling a proof slot

[ProofDue](ProofDue.lean) expands `prove!(_) by e` at the expected
type. The proposition and ordered facts are exactly the ones given to
a hole. With no proof due the request fails. Omitting the argument or
writing `by _` here asks for the shorter spelling `_`. If both faults
occur, choosing either diagnostic first preserves the verdict.
[DueUse](DueUse.lean) proves that writing the expected proposition by
hand gives the same term or downstream error. This holds for both
ordinary proofs and strategies, including in a signature.

[ByArgument](ByArgument.lean) uses the resolved type. A closure over
a `Goal` can prove a universal. To be a strategy it must return
`Option<Proof>`. An expression that needs the expected type takes the
ordinary proof route. After an operation a closure requires parentheses.
[ByLookup](ByLookup.lean) uses the visible declaration first, even if
its type is unsuitable. [ByDispatch](ByDispatch.lean) proves that
unshadowed `by search` agrees with the closure supplying no names.
Implicit checking always uses the standard checker. Unshadowed written
`check` admits precisely the same entries when the graph is acyclic
and the explicit step fits the budget.

[DueCases](DueCases.lean), [ByCases](ByCases.lean),
[ByClosures](ByClosures.lean) and [BySearch](BySearch.lean) illustrate
these judgments at the obligations from the package programs. The
inputs include the expectation, visible binding and evaluated goal.
The logical examples prove the underlying propositions separately.
The algorithm that finds a proof is a parameter here. For example,
the search test distinguishes empty and nonempty name lists using a
small method that reports different answers for each.

[Retirements](retirements.json) records the accepted passages removing
entire rules while their old markers remain. In particular RFC 0101
replaced the closed procedure list. RFC 0120 removed the statement
`rewrite` and its four rules. The two proof slot rules above also cite
the exact RFC 0120 changes to their earlier wording.

### Running and storing proof strategies

[StrategyRun](StrategyRun.lean) takes a resolved strategy site and a
total logical computation of its goal and names. The computation
suspends after each demand. [StrategyDemand](StrategyDemand.lean)
runs only the portion it needs. A proof from the first argument of
`or_else` skips the second. An absent result continues with the
remaining budget, reads and last attempted goal. An error stops the run.
[StrategyCycle](StrategyCycle.lean) separately checks the static
graph for a cycle containing a name or run, including unused branches.

[StrategyTrace](StrategyTrace.lean) characterizes a run by the path
of charged events or a paid prefix followed by the first fault.
[StrategyReport](StrategyReport.lean) recovers the goal and facts of
the last finishing attempt, or the goal due at the site.
[RunDepth](RunDepth.lean) proves that the doubling example at depth
64 exhausts any budget below `2^64` when demanded. A successful first
alternative avoids it entirely. The limit and charging schedule are
compiler parameters. The work bound assumes faithful reporting of
steps, terms read and search work. This is a specification of execution
at that interface. The actual evaluator and its costs remain to verify.

[StrategyBody](StrategyBody.lean) distinguishes reading a body from
opening it. [StrategyReads](StrategyReads.lean) and
[RunSchedule](RunSchedule.lean) identify the bodies that contribute
to waiting and rechecking. [RunAttempts](RunAttempts.lean) follows the
two branches of the maximum proof in `steps-in-order` and the repeated
local call in `a-few-tries`, with a small model of the std helpers.

[StrategyStore](StrategyStore.lean) composes running, reconstruction
and checking. Only the resulting term goes into the declaration.
[StoredProof](StoredProof.lean) rules out a procedure or strategy at
any depth. [StoreCases](StoreCases.lean) checks replay in signatures
and bodies and rejection at a different goal. The kernel and proof
builder are parameters. Soundness assumes a sound kernel. Formation
of the names and graph, resolution of `by` and the individual finishing
algorithms have separate obligations.

### Introducing and applying universal proofs

The boundary for `logic.prop.forall` is a resolved proof obligation.
[ForallIntro](ForallIntro.lean) checks the parameters of a closure at
the expected proposition. For `forall |x: T| P ==> Q`, the two parameters
give a local of type `T` and a fact of `P`. The body owes exactly `Q`.
An omitted annotation uses that expected domain. A written one has to
agree. The typing and fact contexts are local to the body.

[ForallUse](ForallUse.lean) consumes the written arguments. A value
uses the ordinary typed reader. A premise uses evidence in the calling
context, which can include a hole. `h(i, b)` and `h(i)(b)` have the
same result even on failure. [ForallProof](ForallProof.lean) proves
that without arguments only the original proposition is available.
The expected result cannot supply an instance. Explicit strategies can
choose an argument. The closure and application proofs compose under
freshness, sound typing and premise checks, and agreement on the
input and output propositions in each world.

[StrategySpecialize](StrategySpecialize.lean) returns exactly the same
proposition for one value argument. The underlying fact distinguishes
a universal from an implication even though both have the public
`Forall` tag. [SpecializeTerm](SpecializeTerm.lean) relates replacement
on resolved variables to removing the correct bound index, counting
intervening implications. [BoundValue](BoundValue.lean) proves the
substitution lemma by induction under binders. Fresh resolved identities
exclude capture. The inserted term can have free locals.

[SpecializeCases](SpecializeCases.lean) and
[SpecializeModel](SpecializeModel.lean) follow `fact-at-a-value` from
the newest fact to `f(3) === 0` for an arbitrary function satisfying
the universal. [ForallCases](ForallCases.lean) covers returned proofs,
partial application, missing evidence and mismatched parameters.
These are judgments on the relevant obligations. They do not run the
source programs. The [existing implementation issue](../../../issues/generic-proof-completion.md)
identifies the `P0300` proof-domain rejection in
[quantified-not-instantiated](../../../litmus/logic-hole/quantified-not-instantiated.reject.prvb)
as a translation gap. It cannot establish a language restriction. The
rule inventory therefore does not claim a complete mapping of decided
source verdicts for this rule. Ordinary proposition formation, including
the rejection of a non-proposition body, precedes these judgments.

### Simplifying goals and learning facts

[StrategyDecided](StrategyDecided.lean) converts a decision from the
current facts into a Boolean equation. [DirectDecision](DirectDecision.lean)
proves this interface for a bare test and the two signed facts produced
by a split. Other ways of deciding a test from facts remain open.

[SimplifyChoice](SimplifyChoice.lean) uses ordinary preorder and resolves
overlapping candidates at the same position. If eligible answers agree,
their order makes no difference. The [open question on #951](https://github.com/nikhilgarg28/proverb/blob/e1174168da103c15b1e1c93f869e06d610666dc1/issues/strategy-simplification-order.md)
concerns the remaining cases. For example, both a branch and a lemma
can rewrite the same conditional, yielding different final terms.
The priority and identity policies are inputs to the judgments.

[RewriteBudget](RewriteBudget.lean) charges one step for applying an
equation to all copies. For that interpretation, the permitted traces
are exactly the paths that stay within budget and stop only at the
bound or when no eligible match remains. [StrategySimplify](StrategySimplify.lean)
uses 100 steps on the goal. [StrategyLearn](StrategyLearn.lean) processes
each original fact once with its own 20 steps. New facts precede the
originals. Their internal order, visibility while learning and treatment
of a nonempty cycle are explicit parameters pending the same decision.

[LearnSound](LearnSound.lean) proves that each new fact follows from
the originals, even when earlier results can discharge later premises.
The proof assumes sound equations in each context. It preserves unique
fact keys given an unused range above the original keys. Learning and
then simplifying preserves and reflects provability in every world of
the introduction and split model.

[SimplifyCases](SimplifyCases.lean) covers the strategy steps of
`decided-by-a-fact`, `simplify-a-fact` and `step-that-does-not-apply`.
Changing the priority, order or visibility can change the result.
[BudgetCases](BudgetCases.lean) checks both limits and cycles, including
a reflexive lemma that can use the entire budget. The counter exercises
the limit without assuming numeric values are equal.

### Splitting a goal and composing proofs

[SplitOrder](SplitOrder.lean) gives `split` its own search order.
For `if c { x } else { y }`, any conditional in `c` comes first,
then the enclosing conditional, then the arms from left to right.
Failure to find a test is equivalent to absence of an `if` anywhere
in the goal. [BranchReduce](BranchReduce.lean) selects every branch
on the same test, including inside a retained arm.

[BranchGoals](BranchGoals.lean) proves that automatic and explicit
splits on the selected test give identical goals. Each side has one
new fact, the corresponding boolean equation. That equation agrees
with the context for an ordinary logical conditional and, for a
certified decision, gives the positive or negative proposition.

[StrategyParts](StrategyParts.lean) checks the results of both
continuations of a split or conjunction. Introduction puts a new
local in the typing context for a universal, or adds a fact for an
implication. [PartSound](PartSound.lean) proves that sound continuations
give a sound result. The universal case uses every assignment to
the new variable and assumes that its fresh identity preserves the old
facts and local types.

[SplitCases](SplitCases.lean) opens `max(max(a, b), c)` twice and
computes the four remaining goals and their facts. [PartCases](PartCases.lean)
composes opening, conjunction, introduction and splitting. Its
arithmetic lemmas prove the leaf inequalities over all natural numbers.
The examples record leaf goals in place of running an arithmetic tactic.
The strategy result still has to be reconstructed and kernel checked.

### What a proof strategy sees

[StrategyGoal](StrategyGoal.lean) starts with the context of a hole.
Its goal has the proposition due there and the same whole facts, newest
first. Each fact keeps its identity. The [chapter 120 amendment](../../../spec/120-proposed-without-rewrite.md)
removed the old sentence about statement rewrites. A substitution inside
a strategy still changes only its own goal.

[StrategyTerm](StrategyTerm.lean) describes the evaluated syntax behind
`want` and `says`. References use the nearest enclosing binder, counting
an implication even though it binds no named variable. Free references
keep their resolved identities. Comparing two descriptions tests their
syntax. For instance, commuting a conjunction can change its description
while preserving its meaning.

[TermArms](TermArms.lean) uses an unlisted form to prove the need for
an unguarded rest arm. Listing every public tag leaves that form
uncovered. [StrategyAccess](StrategyAccess.lean) checks the private type
boundary. Seeing a function's symbol grants no opening permission.
The only way a strategy description yields evidence is through proof
reconstruction and a kernel check at the actual goal.
[TermCases](TermCases.lean) includes a description that passes the
example kernel at one goal and fails at another. The general law
assumes a sound kernel and makes no assumption about the strategy.

### Rewriting a goal or a fact

[StrategyFind](StrategyFind.lean) characterizes the first result by
preorder, with absence exactly when every part fails.
[StrategySwap](StrategySwap.lean) visits the original goal once,
replacing all occurrences of the chosen left side. If the replacement
contains that same side, it stays intact. The proof uses congruence at
all surrounding binders and assumes resolved, capture-free identities.

[StrategyOpen](StrategyOpen.lean) repeats this operation once per name
in the given order. [StrategyEncoding](StrategyEncoding.lean) connects
real subterms to the equation matcher below. The conversion back succeeds
exactly on complete encodings. A partial application of a function is a
term. Half of the internal encoding of an `if` is not a term.

[StrategyFacts](StrategyFacts.lean) applies identity facts from newest
to oldest, keeping the original fact list. A separate operation rewrites
a fact and adds the result alongside the original. [StrategyCases](StrategyCases.lean)
checks the two orders of substitution, repeated occurrences, opening
`max` inside an inequality, and the known and unknown list arguments of
`append`. The list match is one of the forms without a public tag.
Proof reconstruction and the complete strategy run remain open.

### Finding an equation for a name

[EquationPattern](EquationPattern.lean) matches a resolved left side
against one subterm. The match reads the first occurrence of each slot
and substitutes those arguments back into the entire tree. This second
check rejects a repeated slot that would need two different terms.
Every non-proof parameter must occur, even one used only on the right.
The proof gives uniqueness of all recovered arguments at once.

[StrategyEquation](StrategyEquation.lean) supplies a stage for
`g.equation(name, term)`. It returns the exact equation or `None`.
Absence lets a strategy try another name. Definitions give one
instantiated body and lemmas use only their result and premises.
Each premise, including a proof parameter, must pass the original
goal's check. Names are already authorized and specialized. Scope,
fresh local identities, ordinary application checks, constructor
knowledge and the goal check are inputs.

[EquationLaw](EquationLaw.lean) proves that a valid declaration and
a sound premise check suffice to transport a proof of a semantic
goal back through this equation. [EquationPremise](EquationPremise.lean)
uses `a < 5` to rewrite `at_most(a, 9)` inside any function on naturals.
Without that fact the step gives no equation, and `a = 10` witnesses
why the unconditional equation would be false.

[EquationCases](EquationCases.lean) covers the lookup step in the
remaining RFC 0101 equation fixtures. In `dot`, two
parameters decrease on every call. If both have the same constructor
status, either termination witness gives the identical lookup. For
`dot(xs, Nil)` with unknown `xs`, the two choices disagree. The
[position question](https://github.com/nikhilgarg28/proverb/blob/8f5c644b8baf8d27d8688e743db28ba292f92a20/issues/strategy-structural-position.md)
keeps the equation rule partial.

### Generating and opening recursive decisions

[GeneratedBody](GeneratedBody.lean) identifies self calls by resolved
owner and checks a predicate's body in the scope of its bounds and
`needs`. [GeneratedPlan](GeneratedPlan.lean) preserves its termination
method, including the expression in a written measure, and the exact
sequence of recursive sites. [GeneratedRun](GeneratedRun.lean) constructs
the boolean and its proof together by well-founded recursion. Each call
must supply the original premises at a smaller argument tuple.
[GeneratedExport](GeneratedExport.lean) connects that result to the
signature available to callers and the check on classical dependencies.

The inputs here are typed operands, a relation interpreting the source
measure or structural descent, and the equation of the predicate under
its premises. [GeneratedCases](GeneratedCases.lean) exercises bounds,
placement, guarded indexing and recursion by two.
[GeneratedGuards](GeneratedGuards.lean) uses the left operand in
`0 < n && f(n - 1)` to prove descent. A reachable call at the unchanged
measure fails with P0312. [GeneratedBranches](GeneratedBranches.lean)
proves the results of three guarded definitions for all naturals,
including a body that calls itself at both `n - 1` and `n / 2`.
[GeneratedList](GeneratedList.lean) proves agreement with the separate
structural definition of `all_even` on every list.

[DecisionOpening](DecisionOpening.lean) handles one occurrence after
ordinary application and access checks. Explicit permission matches the
exact instance. A strategy naming a structurally recursive predicate
also needs a known constructor. Expansion leaves recursive calls intact.
A stated decision agrees with the opened body when a body decision is
available. Otherwise the call stays opaque. [OpeningCases](OpeningCases.lean)
distinguishes one opening from two and checks what the facts available
at each step actually imply. Ordered selection for `open` is covered
above. Executing the whole strategy remains open.

[KnownIdentity](KnownIdentity.lean) compares numeric and boolean values
and reduces library and derived constructor comparisons. Distinct tags
give false. Equal tags retain any opaque field comparisons. A handwritten
method stays closed under this rule. Reduction preserves meaning for
every interpretation of the remaining calls. [KnownValues](KnownValues.lean)
connects the resulting bits to the typed derive and covers lists,
tuples and handwritten methods.

### From a decision plan to a boolean function

[DecisionInput](DecisionInput.lean) gives the operands and the proposition
they express at an invocation. The active arm carries its values. An
abstract comparison supplies the interpretation of the visible entry,
and an application supplies the law of the resolved method. There is no
input decision for the entire formula. [DecisionRun](DecisionRun.lean)
builds that decision by structural recursion, passing proofs to guarded
operands and visiting the bounded indices of a universal.

A range plan fixes the occurrence of the first eligible comparison.
Evaluating the operands can change the upper limit. The list of eligible
positions must stay the same. [FunctionCases](FunctionCases.lean) uses
one plan for all `n` and `k` to decide whether every `j < i < n` differs
from `k`. At `k = 1` it returns true for `n = 2` and false for `n = 3`.
The same module checks the Color and Plain fixtures and a universal
whose body indexes a boolean list with the proof of the bound.

[DecisionFunction](DecisionFunction.lean) proves both directions of
the function contract. Successful generation retains the exact tree
and selections and returns a function true exactly on the specified
proposition for every argument. Any function satisfying that law is
extensionally equal to the generated function. This is equality of the
denotation. The plan itself has structural equality. A generation error
retains the particular failing site.

[DecisionUse](DecisionUse.lean) admits the call in a logical position
and gives the resulting guard to the existing conditional judgment.
[UseCases](UseCases.lean) checks that deciding equality with zero gives
a boolean condition. It also proves that two guarded list reads agree
with chaining two optional lookups. [DecisionPrelude](DecisionPrelude.lean)
keeps the original chapter 5 fragment visible alongside the accepted
amendment in RFC 0113. On that fragment only primitive tests are selected.

These are judgments on interpreted operands. Connecting ordinary source
evaluation to those operands and proving the executable checker
conforms are independent tasks.

### Dependencies of a recursive decision

[DecisionUses](DecisionUses.lean) works over resolved decision requests,
additional dependencies and the expansions actually opened at a site.
Identity at a particular type and a named proposition have separate keys.
Opening an expression retains every recursive call in that expansion.
[DecisionRecursion](DecisionRecursion.lean) checks descent for uses of
the current key. In the boolean body the call needs the decision. In
the correctness proof it needs the induction hypothesis. Only the latter
can use structural induction on a proof parameter.

[DecisionEquation](DecisionEquation.lean) checks both definitions
together. A circular dependency introduced by decision lookup is P0326.
Ordinary recursive calls in the original predicate are checked earlier,
so failure to prove a written decrease remains P0312. The two invocation
relations can differ. Recursion on the first constructs the boolean
function. Induction on the second proves its law using only a local
proof step, also under the original premises of a generated predicate.

[SelfCases](SelfCases.lean) checks the Color cycle both directly and
through an opening. For all_even both derivation trees follow the tail,
and the boolean function returns true exactly when every element is even.
The generated case above supplies the local proof step from typed
operands. General strategy execution remains a separate obligation.

### Recursion through matched parts

[Smaller](Smaller.lean) follows an argument back through the actual
sequence of resolved pattern bindings. A proof step must name one
self-reference and apply the arguments of its positive route in order.
A matched whole condition with several parts, a computed proof or a
proof found by search cannot be the smaller name. A proof can drive
recursion only for a proof result. A data step uses the declared field
head and its original parameters before substitution.

[StructuralCalls](StructuralCalls.lean) finds every position that
decreases at every call, in declaration order. A recursive definition
needs at least one. [RecursiveCall](RecursiveCall.lean) combines this
judgment with [CallMeasure](CallMeasure.lean) for a single function.
An explicit measure over data parameters needs a checked decrease at
every call and, for an integer, a nonnegative callee. The order of call
sites cannot affect the decision or change the successful result.

[CallTree](CallTree.lean) proves well-foundedness for each of these
methods on the same invocation relation. A direct projection must follow
one branch of the interpreted data or proof derivation. This is a local
premise on the interpretation of resolved bindings. Arbitrary branching
allows universally quantified proof premises. The resulting equations
have a unique solution for the same body and actual invocations.
This semantic argument does not prescribe a Core implementation.

[InductionCases](InductionCases.lean) covers all six induction fixtures
and the failure of independently choosing a different position at each
call. [NestedCases](NestedCases.lean) supplies the projection argument
for recursion on two lists. Both positions qualify. The actual recursive
call takes both tails, giving 6 for the dot product of [2] and [3, 4].
The nested-data rule remains partial pending the
[flag decision](https://github.com/nikhilgarg28/proverb/blob/3a313bcc2b3d71878235c8c516cd7e8cb7c295fd/issues/recursion-changing-another-argument.md).
The accepted group amendment in chapter 127 governs mutual cycles.
Chapter 14's fuel translation is separate from these source judgments.

### Constructing and eliminating propositions

[ArmParts](ArmParts.lean) splits the final, ungrouped conjunction of an
arm. Each operand is checked with exactly its predecessors. The resolved
input distinguishes references to other operand binders from ambient
names. The local expression judgment is a parameter. A grouped
conjunction is one part even when its interior mentions the proposition.

[PropOccurrence](PropOccurrence.lean) inspects every resolved region
individually. Only a final part can have an exposed head. Opaque regions
include the declarations mentioned anywhere within that region, including
its types. A recursive premise is a self call under zero or more
quantifiers or implications with independent premises. Its route records
the value and proof arguments needed to reach that call. A violation
carries P0239, the arm, the position and the suggested forms.

[PartUse](PartUse.lean) aligns both proofs and pattern slots. Every
successful multiple-slot alignment projects to the original slots and
the original parts in order. A single slot targets the whole, so only
a singleton arm can supply an individual recursive premise in this form.
[PartEvidence](PartEvidence.lean) interprets a resolved arm with its
actual witnesses. Each later proposition can depend on the earlier proofs.
The individual evidence judgments are inputs. An accepted construction
supplies the proof needed by every aligned pattern, including one with
anonymous slots. Wrong counts produce P0293 before any proof check.

[ProofExit](ProofExit.lean) checks witness scope and the result of a
covered match. Empty elimination handles an impossible case. A nonempty
match can only return a proof. RFC 0131 permits a witness-free single-arm
let before a runtime value by projecting proofs. A witness-bearing let
retains the match restriction. A pair of indistinguishable proofs for
different occurrences of 5 rules out extracting the original index.

[ArmCases](ArmCases.lean) includes nested Reachable constructions,
reversed proof terms, bounds used in an actual list access and rejections
across these six rules. These are judgments on resolved inputs. Parsing,
expression typing, finding evidence and checking the executable pipeline
remain separate. The proof-only checks require no classical choice.

### Declaring a decision with a proof

[DecisionHeader](DecisionHeader.lean) checks the target, proof module,
ordered parameters and preconditions. The statement must be the
biconditional about that target and the named boolean function, with
every argument in order. Names, binder positions, type keys and
precondition keys are resolved inputs. Ordinary typing checks any calls
inside the proof. The helper names may be private.

[NamedDecision](NamedDecision.lean) requires a checked proof in addition
to its statement and the helper's signature check. [DecisionCall](DecisionCall.lean)
selects the exported method from the owner's signature. It needs the
owner's original bounds and preconditions and every additional bound of
both helpers. Only the original requirements apply to the proposition
itself. The call supplies a decision and its signed fact without an
unfolding equation. Where a separate opening and a body decision are
available, that bit agrees with the stated method. See
[DecisionOpening](DecisionOpening.lean) for the permission check.

[NamedCases](NamedCases.lean) covers all four stated-decision fixtures.
They include a generic singleton-list predicate that can be stated
without a DecidableEq bound and decided at Nat. Transformation tests
also exercise private helpers with different bounds, permuted parameters
and preconditions, wrong arguments, and an invalid proof of the right
statement. The choice audit covers these modules as well.

### Bounded universal decisions

[RangeBound](RangeBound.lean) starts with a resolved premise. The input
identifies the binder, comparison orientation, scope of each endpoint
and whether the endpoint is well formed in the outer context. The first
usable upper bound determines a position and exclusive limit. Reversing
a comparison preserves that limit. An inclusive bound adds one in Nat.
Other conjuncts retain their meaning. [RangePlan](RangePlan.lean)
proves that removing just the chosen occurrence gives an equivalent
bounded proposition. A lower bound in a chain stays in the premise.

[RangeRun](RangeRun.lean) requires a decision of the residual proposition
under the selected bound, even when the range is empty. If it is missing,
selection cannot retry a later bound. The semantic run records a visit
at every index, using increasing order for a deterministic trace. A false
answer is a successful computation. Limits on the resources available
to a strategy are separate. [RangeCases](RangeCases.lean) composes two
bounded decisions. The outer choice is stable under changes to later
values that leave the outer candidates unchanged. The inner bound may
depend on the outer index. All four decided fixtures have witnesses,
including a call whose index precondition follows from the range itself.

### Transport of logical arguments

[TransportStep](TransportStep.lean) starts with a chosen position among
the direct logical arguments of a value's type. The keys of two arguments
can differ even when their logical values coincide. A checked identity
allows one position to change. An unrelated relation, inequality or
missing proof fails. The older Token example uses Nat equivalence,
which proves identity by the scalar definition.

[TransportPlan](TransportPlan.lean) composes resolved steps. A successful
plan preserves the vector of logical values, so it can transport a value
of any dependent family. The move empties the source. Erasing its type
indices leaves precisely the input payload in the result.
[TransportOrder](TransportOrder.lean) proves that any permutation of a
plan on distinct positions has the same outcome, including rejection.

[TransportCases](TransportCases.lean) also exhibits a boundary for
source inference. One identity can apply at either position in a type
with a repeated argument. The two outputs preserve every denotation but
have different argument keys. The
[open question on #951](https://github.com/nikhilgarg28/proverb/blob/grounding-design/issues/transport-repeated-arguments.md)
keeps the choice separate from execution of a resolved step.
The two loop label examples illustrate just the index distinction.
RFC 0097 is proposed and supplies no additional rule here.

### Comparing floats

[IeeeOrder](IeeeOrder.lean) separates the sign and magnitude of the
encoding and collapses every NaN payload to one model. The sign of zero
survives in that model. The order uses the signed magnitude as a key.
It identifies both zeros in the relation and leaves NaN unrelated to
every value, including itself. The equality theorem relates that model
to the earlier snapshot predicate for all binary32 and binary64 pairs.
The partial laws also hold after pulling the predicates back through any
encoding function. The model here addresses comparisons. Arithmetic,
general capture and the complete prelude encoding remain open.

[IeeeMethod](IeeeMethod.lean) relates runtime comparisons to the same
logical operators and rules out Eq and Ord. [IeeeClamp](IeeeClamp.lean)
checks the branch results against the closed interval from zero to one.
Omitting the self-disequality branch violates the contract exactly on
NaNs. Adding that branch satisfies it for every binary32 input. The
tests also cover the sign of zero and the clamped positive infinity.

### Aggregate order

[OrderRelation](OrderRelation.lean) uses the hierarchy in
[chapter 60](../../../spec/60-proposed-floats.md). A partial order is
transitive and its two-way case is the given partial equivalence.
It can leave a value unordered with itself. A total order rules out
that observation. Methods that describe the same model order agree on
every result, even across the two grades.

[OrderEntry](OrderEntry.lean) requires all the component methods before
examining any operands. [OrderCall](OrderCall.lean) combines lookup with
the same shared arguments as equality. For the same pair of operands, a
missing method rejects the call and an unordered observation returns
successfully. A tie agrees with runtime equality. Both operands remain
available in the original store.

[OrderScan](OrderScan.lean) records exactly how many comparisons ran.
A delayed comparison can return less, greater, equal or unordered. Only
equal continues. Appending anything after a decisive prefix preserves
the entire report. [TupleComparison](TupleComparison.lean) relates that
scan to a model that groups the prefix with the last component.
[SequenceOrder](SequenceOrder.lean) relates it to a recursive list order.
The last comparison of lengths runs only after a tied common prefix.
[VariantOrder](VariantOrder.lean) orders the tags of Option and Result
without using declaration positions. Matching payloads inherit the
component answer, including unordered.

[OrderCases](OrderCases.lean) checks the following resolved obligations.

| Fixture | Checked result |
|---|---|
| `lexicographic.accept` and `.reject` | The same pair compares less. The result contract requiring greater fails. |
| `unreached-unordered.accept` | The first field decides after one comparison for every possible later observation. |
| `variant-order.accept` | Both generic calls use the payload methods and both concrete comparisons return less. |
| `tuple-one.accept` | The ordering half of the singleton example complements the equality witness. |
| `tuple-arity.accept` and `.reject` | Twelve equal words compare equal. A missing equality method prevents comparison even for a singleton. |

Four more files tagged `gen.std.ordering` in
[gen-trait](../../../litmus/gen-trait) use a private trait named
`Order` on booleans. None compares aggregates. The four `generic-max*`
proof obligations are outside this rule, so the ledger does not claim
a full mapping of its fixture tags. These proofs concern resolved calls.
They do not establish the source checker's diagnostics or search behavior.

### Standard library equality

[Equality](Equality.lean) lifts the ordinary comparison contract over
products, sequences, Option and Result. PartialEq needs symmetry and
transitivity of the model relation. Only Eq needs reflexivity. An
[implementation lookup](EqualityEntry.lean) uses the requested level
for every component before a method sees the values. In particular
`None == None` at `Option<T>` still needs `T: PartialEq`, as does a
comparison of empty arrays of T. Tuple lookup includes unit and stops
after arity twelve.

[EqualityCall](EqualityCall.lean) starts with resolved type identities
and projections of readable operands. It requires the same type, uses
two shared arguments and preserves the entire store. Equal models give
the same result even when unrelated representation data differs. The
proof leaves the evaluation of operand expressions and establishment
of readable places to the rules for those inputs.

[EqualityCases](EqualityCases.lean) covers the equality obligations of
seven fixtures, including the equality half of the singleton comparison.
Five other files tagged `gen.std.equality` have earlier resolution errors.
One imports a missing module and four refer to a missing trait member.
The ledger records their expected diagnostics under `resolutionRejections`
and excludes them from semantic witnesses. The coverage audit checks
that each such case still expects exactly the recorded resolution error.

### Structural equality and checked derives

[Structural](Structural.lean) separates runtime values, snapshots and
model values. The ordinary equality method must agree with the model
relation. The additional law says that related model images imply
identical snapshots. Reflexivity gives the converse. Together these
determine every call result and coincide with closed const identity.
Exactness follows on snapshots. The model may still have distinct
equivalent elements outside the image.

[CheckedDerive](CheckedDerive.lean) routes written and generated
implementations through the same stage. A structural model obtains
its relations from the requested derives. A written model uses the
implementations of its model type. For a vector whose model drops
capacity, comparing every field fails the PartialEq contract. Comparing
the payload alone satisfies Eq but cannot establish Structural.

[StructuralDerive](StructuralDerive.lean) projects a single resolved
schema into snapshots and models. The proof covers sums, products and
finite recursive values. [StructuralRequest](StructuralRequest.lean)
computes the bounds on parameters used by fields. A separate step
resolves the bounds and installs the law. The composed comparison stage
requires this even for a variant with no payload.
[StructuralLibrary](StructuralLibrary.lean) proves the scalar, sequence,
tuple and handle cases. The library tuple lookup stops at twelve and
a handle comparison uses the referenced values.

[StructuralCases](StructuralCases.lean) checks the four directly linked
litmus obligations and the Point example. Tag can use a written comparison
on a derived model. Giving it a faithful written model instead requires
a written proof. The f64 witness compares 1.5 equal to itself and still
fails the generic bound because the signed zeros preclude the law.

These are judgments on resolved operations, fields, trait evidence and
submitted proof bodies. Translation from the source files is manual.
The proofs leave source resolution, proof search and production checker
correspondence to their separate obligations.

### Literal types and proofs in constants

[LiteralClass](LiteralClass.lean) checks derive requests and then the
fields of each instantiation. Generic declarations can mention a direct
type parameter without demanding a bound. A specific instantiation still
needs Literal for every payload. [RFC 0128](../../../design/rfcs/0128-static-mut-for-every-type.md#rules-revised-when-built)
extends the rule to unions. [RFC 0138](../../../spec/138-proposed-constants.md)
admits proof fields. Both amendments are linked to the old exclusions
in the clause ledger. The coverage script checks their continued authority.

[LiteralImage](LiteralImage.lean) proves that the structural image of a
typed value reads back with the same leaves, tags and field order, given
lossless encodings for primitive leaves and parameters with a Literal
bound. Active variant selection comes from ordinary typing. This theorem
leaves machine layout, loading and target byte encodings to other rules.

[ProofConstant](ProofConstant.lean) receives the proof positions of the
chosen initializer and checks them in order at the declaration. A written
proof and a hole each need evidence of the proposition at that position.
No later use can supply a missing proof. A type containing a proof can
qualify for a constant while failing the const parameter check. The
NonZero example checks both outcomes on the same type.

### Generic parameter declarations and uses

[ConstParameter](ConstParameter.lean) takes the resolved parameter type,
class evidence, paths to proof components and occurrences of generic
names. It checks all nine declaration kinds. Its argument stage passes
the exact declared type to [ConstForm](ConstForm.lean). The worked
profiles assume the class facts, including the absence of Structural
for floats. Deriving those facts and collecting the occurrences in a
source type remain obligations of their respective rules.

[ConstRead](ConstRead.lean) models a substitution with a different value
type and model type for each binder. No read consumes the parameter.
A sequence of reads fails exactly when one of the uses demands a place.
The capacity example uses the same length in the body and in the result
contract for every instantiation. The earlier [Core operand](Parameter.lean)
covers the existing usize representation.

[LogicalIndex](LogicalIndex.lean) follows the accepted amendments in
[RFC 0080](../../../spec/80-proposed-permissions-as-structs.md) for data
types and [RFC 0138](../../../spec/138-proposed-constants.md) for traits.
A logical index can be a variable, named constant or literal. For
`Token<m + 1>` the direct expression fails. Using `Token<k>` with a
logical field or parameter works given a proof about that exact binder
that `k === m + 1`. The equality is separate from index formation.
The [clause ledger](clauses.json) records the older words and checks
the accepted passages that replace them.

### From const arguments to array layout

[ConstForm](ConstForm.lean) decides which typed constant expressions
can appear as arguments, lengths and counts. Its input records resolved
names and the written expression shape. A signature is checked before
configuration selection. A reference to a constant does not pull its
initializer into the signature. The expression typing and name resolution
rules must supply the type and the resolved dependencies.

[ConstInference](ConstInference.lean) starts where ordinary matching has
aligned formal and actual types. For each omitted binder, every matching
position in an argument or expected result must give the same const
identity. A proposition never supplies an argument. In the two
[concat cases](../../../litmus-packages/constants/infer-from-result.accept.json)
the result supplies K or inference fails. Even an expected length of eight
for arguments of lengths three and four gives K = 8. The call then fails
the separate precondition from [ConstOnce](ConstOnce.lean).

[InferredArray](InferredArray.lean) composes inference and concrete
instantiation with [ArrayLayout](ArrayLayout.lean). Its success theorem
relates the returned layout to the exact inferred identity. Failure
distinguishes missing or conflicting type information from an oversized
instantiation. A proof sees the specified zero-byte layout on overflow.
Building a program still requires every nested dimension to fit, even for
a zero-length outer array or a pointer to the array. The element's layout
and the status of its parts are inputs. The machine layout of other types
and reachability from a whole program remain separate obligations.

### Checking a const-generic body once

[ConstOnce](ConstOnce.lean) formalizes `gen.const.once` at the boundary
where ordinary typing has supplied the obligations in a body. It emits
one declaration task and one task per use. A declaration must be valid
even when there are no callers. Each caller gets just the interface,
substitutes its arguments into the bounds and `needs`, and leaves the
declaration task unchanged. Both arms of a branch must be well formed.
Proof obligations in each arm can use the guard. The equivalence with
safety under all permitted substitutions holds in every task order.

Both decided packages call the function with three elements. The
unguarded version fails at the possible length zero. The version with
`needs(@(N > 0))` works at every positive length. The `read_zero` theorem
connects that proof to the interpreter's actual address calculation,
assuming the element layout succeeds. The stage constructs the logical
obligations and leaves proof search to the separate checker pass.

### Const identity and implementation heads

[ConstIdentity](ConstIdentity.lean) covers every clause of
`types.arg.const.same` at the boundary of well-typed arguments. A closed
argument has its structural value as key. Text compares byte for byte.
An open parameter keeps its declaration identity. An open application
keeps the declaration and resolved arguments until its value is known.
Adding propositional hypotheses cannot change any answer. Supplying more
evaluation results preserves every equality already established. The four
[package examples](../../../litmus-packages/constants) have semantic witnesses
in the clause index, including the two examples awaiting grammar support.

[ConstDispatch](ConstDispatch.lean) relates written sites to const binders
of this implementation. A qualified path such as `Self::HALF` fails
regardless of its value. Ordinary functions bypass the gate. The original
RFC 0138 checker above additionally requires distinct binders. The
[companion amendment](https://github.com/nikhilgarg28/proverb/pull/951)
allows repetitions and checks equality after selection. Its proposed
behavior is modeled separately from the original checker.

1. [ConstAlias](ConstAlias.lean) substitutes resolved arguments and proves
   that expansion preserves ordinary structure and the ordered occurrence
   trace. [ConstPattern](ConstPattern.lean) checks both the written and
   expanded heads. A literal fails even when an alias drops or introduces
   it. Both `Square<N>` and `Grid<N, N>` give the same two occurrences.
2. Registration checks pairwise disjointness on the ordinary projections.
   A ground query can match at most one registered declaration. Changing
   const or logical arguments leaves the ordered candidates unchanged.
   A general grid implementation overlaps a square one.
3. [ConstApplication](ConstApplication.lean) binds each parameter at its
   first occurrence. [ConstUses](ConstUses.lean) proves this is equivalent
   to comparing every pair of occurrences by const identity, for any
   number of binders with possibly different types. Distinct binders
   accept any well-typed tuple. A disagreement rejects the use, including
   when an accessible inherent method has hidden a trait method.

The model takes resolved, kinded heads and typed arguments at each use.
Deriving all such inputs from source, including omitted arguments, aliases
and separate value-index suffixes, and proving correspondence for Core
remain open. [Source tests](../ConstDispatchTests.lean) parse and resolve
the array package examples and check actual binder identities and overlap.

The earlier [array chapter](../../../spec/array.md#const-lengths-in-implementation-heads)
distinguishes fixed array types and discusses overlap with a fixed length.
For source declarations, [RFC 0138](../../../spec/138-proposed-constants.md#const-parameters)
explicitly rejects an implementation for a literal length. An ordinary
function can still take an array of that length.

For omitted trait arguments,
the generic-defaults decision records “infer first, then defaults.” A full
rule for the expansion of defaults in an impl head, such as `impl Mix for
Fast` with `trait Mix<R = Self>`, is missing. The compiler and Lean both
contain behavior here. [Frontend audit FE-4](../../../issues/consistency-audit.md)
records the gap. Head completeness for such declarations is open. [RFC 0044](../../../spec/44-proposed-impl-termination.md)
forbids ordinary associated projections in implementation heads. The exception
is the structural model of a qualifying runtime struct or enum (RFC 0072).
The source admission and diagnostic theorems above cover the projection gate. Core admission remains open. The table and its skipped list
are characterized from the top-level nodes of every selected file. Every
resolved written head enters the table; an unresolved one is reported as
unsupported at its actual file and node.
[CoreOverlap](CoreOverlap.lean) follows the separate Core algorithm through
the receiver and all ordinary arguments, with the substitution from each
step passed to the next. For a nominal head, its name and arguments enter
that trace and its logical indices and evidence do not. An array first
checks its count and carries the resulting substitution to its element.
A parameter-free declaration enters the check unchanged, even when its
head contains a nested binder. [NominalOverlap](NominalOverlap.lean)
connects both actual unifiers on entire forests of ground nominal constructors.
Their results agree at every nesting depth. Core admission rejects duplicate
nominal heads with the same trait, even when their indices and evidence differ
at every constructor. Source extraction, Core variable binding and agreement
with concrete evidence remain open. The binder lists that Core supplies to the
unifier are provably disjoint for all names. The earlier rule of appending
one apostrophe allowed a binder from one declaration to coincide with one
from the other. [Standalone fix and regression](https://github.com/nikhilgarg28/proverb/pull/944).

## Reading a claim

For each proof, the [clause index](clauses.json) quotes the part of a rule
under review, explains the scope and records remaining work. A reviewer can
open the cited module and search for the theorem after the dot. The names
in the index use file names, since one Lean namespace can span several
files. Several proofs may support a single claim. The same proof can
justify parts of several rules. The claims describe local results awaiting
independent review. There is no inference of completeness from a citation.

Consider `core.dyn.steps`. The table says that the overflow flag tells
whether the wrapped result differs from the exact result. In
[Runtime](Runtime.lean), the `Cells.pair` premise compares those two
integers. The implementation tests the exact result for fit. The proof
`different` connects these by the uniqueness of the in-range representative.
`execution_iff` checks the actual interpreter's entire outcome for that
family of inputs. It rules out a swapped pair, an extra cell, a changed
heap or a failed step. The range premise applies only in proved mode.
This still leaves the proof that calls have this shape and that every
proved call supplies a valid range argument.

Also check revisions outside the original paragraph. For example,
[Chapter 19](../../../spec/19-configuration-and-tests.md) still prints
`#[ignore]`. The accepted [Chapter 30 revision](../../../spec/30-proposed-surface-grammar.md#revised-rules)
explicitly replaces it with `#[test(ignore)]`. That spelling also appears
in `syntax.attr`. The [filter theorem](Testing.lean) starts with an ignore
bit. It says nothing about which source tokens produce that bit.

### Following a constant

The shared payload checker accepts `str` for a static initializer. A string
is unsized, so the operand checker rejects it with `core.ctx.unsized`.
[Constant](Constant.lean) separates those judgments. The stage keeps the
rule ID of failures and checks both states on success, including the
counter used for fresh names. [Operands](Operands.lean) instantiates the
list theorem with this stage's single-step guarantees.

[Literal](Literal.lean) relates `literalFits` to the actual operand
checker on the expected annotation. For example `-0u32` has a
representable mathematical value. The comparison separately requires
permission to negate, which fails here. The proof would fail if that
condition were dropped. The domain requires resolved widths, so a
malformed annotation still needs a separate target validation theorem.

### Following a proof obligation

For unsigned subtraction the source table says `b <= a`. In
[Primitive](Primitive.lean), `generated_arithmetic` proves the result of
`Kernel.primBound` denotes that inequality on named snapshots. The
interpretation reads the kernel term, checking the projection, operand
name, sign and width. Reversing the generated arguments breaks the proof.
[Obligation](Obligation.lean) connects the inequality to the range of
mathematical subtraction. The theorem `arithmetic` joins these results to
the interpreter, without assuming that natural subtraction reflects
underflow. Checking an actual argument of the proof type is a separate
kernel obligation.

For a cast, the absence of an obligation has its own meaning. On the
chosen target the whole source range fits in the destination. The
interpreter then uses the no-proof wrapping mode and preserves the value.
For a narrowing conversion, truth of the supplied bound implies fit and
the proved mode preserves the value. Neither case establishes which
instruction the source compiler emits.

### Superseded arithmetic behavior

The [revisions in Chapter 18](../../../spec/18-proposed-fungible-contracts.md)
withdraw the checked column of `ops.split`, withdraw `ops.checked.elide`
and restate integer casts through `ops.as.value`. The old checked mode is
still a useful control for the mathematical range. The three corresponding
claims have `revisedBy` in the clause index and are separated from the
current evidence. No permission to insert a runtime test follows from
them. `proved_result` and `cast_value` cover the successful interpreter
step given fit. They leave open the exact choice of obligations in the
frontend and the instruction sequence produced by a backend.

An RFC row alone cannot settle a rule. For instance the unnumbered
[accepted record for literal checking](../../../design/core-semantics.md)
covers `types.literal.range`. Also check
[provisional rules](../../../issues/provisional-rules.md) and later
decisions before claiming a rule is fully specified.

## Review boundaries

| Module | Checked claim | Outside the claim |
| --- | --- | --- |
| [Integer](Integer.lean) | All integer spellings, target width, signedness, literal admission and the body range diagnostic condition | Parsing the magnitude, inferring its type, collecting all literals and rendering diagnostics |
| [Constant](Constant.lean) and [Literal](Literal.lean) | For resolved constants the real operand checker and `OperandOk` agree, including state, generator and rejection rule. For expected annotations on 32- and 64-bit targets the two integer literal checks agree subject to the source operator restriction | Malformed widths, generating annotations in the actual compiler and checking kernel proofs |
| [Operands](Operands.lean) | Soundness and completeness for the real traversal against `OperandsOk` with a correct single step preserving the generator. Rejection records a successful prefix and the first failure. Used by Read on lists mixing constants, const parameters, copies and moves | Other operand forms, generator changes, call sites and any requirement to prefer one diagnostic |
| [Access](Access.lean) and [Apart](Apart.lean) | Resolved paths, hold access and yielded component modes. On hole-free proofs, exact consumption in pair order, generator preservation and the rule label for failure | Establishing the set of uses, typing the paths, permission to open, proof search and the underlying kernel judgment |
| [Write](Write.lean) | Traversal of nested places and replacement in symbolic contents. Single and sequential writes, including arm payloads, exact final state and the first failure label | Authorization, symbolic update semantics and state invariants. The kernel adapter requires unique names in the enum and union table. Program admission must establish that premise |
| [Place](Place.lean) and [Read](Read.lean) | Lookup for locals and statics. Actual checker agreement on mixed lists of copies, moves, resolved constants and usize const parameters, with exact state, generator and first error label | Indexed places, function addresses, initialization and class derivation |
| [Subscript](Subscript.lean) | Exact Core checker result for element and half-open range places on a resolved whole collection, with typed unsigned operands and explicit bounds evidence | Source elaboration, holes, earlier operand failures, type equality on range endpoints and kernel proof semantics |
| [Parameter](Parameter.lean) | The Core usize parameter operand and its kernel snapshot. Repeated reads, exact diagnostics, generator and store preservation, and the variable returned by the index model | Source scoping, other RFC 0138 parameter types and runtime specialization |
| [Projection](Projection.lean) and [FieldMove](FieldMove.lean) | Exact success, generator preservation and error labels for arbitrary field, known variant and open trait payload paths. Moving an open local field empties it and preserves every sibling lookup | Formation of open stores, substitution semantics, source elaboration and runtime effects |
| [Symbolic](Symbolic.lean) and [Retention](Retention.lean) | After a local move the other locals and logical context are preserved. Immediate reuse fails. Writes retain exactly the known variants and payloads permitted by the path test. The first matching payload entry supplies a variant read, with a fallback to the whole value | Reachability of the stores, order of nested payload entries, and the connection to arm checking and run-time contents |
| [Arithmetic](Arithmetic.lean) | Exact conversion and truncation, including the unique in-range representative of the low bits at any positive width. Selected arithmetic and comparison results | Selection of operations, discharge of the source preconditions and the rest of the interpreter |
| [Conversion](Conversion.lean) and [CastSlot](CastSlot.lean) | All five cast propositions, containment and interpreter result at a selected width. The frontend classifier for distinct integer names and fixed-width identities across targets | Word-sized identity casts, resolution of operands, generating the proof terms and connecting portable slot selection to target-dependent obligations |
| [Obligation](Obligation.lean) and [Arithmetic](Arithmetic.lean) | Exact arithmetic proof conditions, quotient and remainder bounds, division identity, sign and the signed exceptional pair | Proof checking and source coverage |
| [Formula](Formula.lean) and [Primitive](Primitive.lean) | Unique interpretation of the actual Core proof obligations for the seven arithmetic and five conversion rows. Truth agrees with the mathematical condition and suffices for exact execution | Matching named snapshots are given. Operand evaluation, symbolic widths, proof checking and the source path to Core remain open |
| [Signature](Signature.lean) | The real signature checker on integer operations with the expected arity and result type, and both character conversions. Passing modes, proof counts, generic and return contracts and erasure flags are arbitrary | Other shapes, declaration checks and validity of the supplied proofs |
| [Character](Character.lean) | Character snapshot predicate and constructor obligation admit exactly Unicode scalars. Core snapshot fields and execution of both conversions agree on the code point | Derivation of the proof fields, type checking the terms, layout and the source API |
| [Runtime](Runtime.lean) | Exact interpreter steps for addition, subtraction, multiplication, negation and conversion, plus comparisons, Boolean results and signed and unsigned division and remainder | Already evaluated operands and the stated domain. Calls, snapshots, remaining primitives, recursion, termination and whole-program execution remain open |
| [Shift](Shift.lean) | For every natural count, right shift by floor division and all three left-shift results through width 256. The implementation cap is unobservable on this domain | Count types, source translation, library methods and compound assignments |
| [Index](Index.lean) | Element, half-open range and length results at the actual interpreter helpers. Equivalence of all five source bounds and their corresponding Core conditions | Evaluating the base, checking layouts and metadata, selecting endpoints, checking content terms and enforcing access restrictions |
| [Storage](Storage.lean) | Fresh allocation, block release, read and write bounds, unchanged cells outside the updated span and subsequent reads | The supplied layout, evaluation order and the [active-cell read decision](../../../issues/core-empty-read.md) |
| [Testing](Testing.lean) | Family facts, slot admission, test filtering, numeric report payloads, child success and failure and the fail-fast policy | Input facts and names, typed report creation, process and wire implementation, cleanup and launching targets |
| [Configuration](Configuration.lean) | Evaluation, nested attribute expansion, placement tests and recursive selection of loaded forms, including inactive children | Parsing, establishing the target facts, loading files, validating supplied test metadata and enforcing selection in the rest of the pipeline |
| [Resolution](Resolution.lean) | Scope and visibility queries, requests in arbitrary import trees, glob detection and membership of each method candidate | Building the correct scopes, diagnosing ambiguity, binding every use and inferring call arguments |
| [Orphan](Orphan.lean) | The ordered ownership test on normalized ordinary heads | Normalization, identifying every applicable implementation and coherence beyond ownership |

These proofs cover scoped parts of the corresponding rules. No stage of
the whole compiler has been certified here. In particular, the configuration
and orphan models operate on structured inputs. A proof about a helper does
not show the source pipeline calls it. The [traversal theorem](Traversal.lean)
lets a successful list computation account for every input in order, even
when an individual output is empty.

## Which Core programs belong to a simulation theorem?

For a reproduction, run the existing Lean harness from `lean/` after
building its imports.

```sh
lake env lean --run CoreRunMain.lean ../litmus-chapter13 32
```

The [harness](../../CoreRunMain.lean) reads accepted fixtures. It needs an
unerased `main` with no ordinary or type parameters, and reports Core plus
three policies for translating generic function bodies. In the review
against `6537054ed` on 2026-12-27, 574 of 822 accepted fixtures met that
entry condition. Every direct Core outcome was unchanged by the refactoring
of the primitive and projection steps. The breakdown was the same for
each translation policy.

| Direct Core outcome | Count | What the comparison establishes |
| --- | ---: | --- |
| Returned a value, translation succeeded | 497 | All three translated executions reported the same observable result |
| Returned a value, translation refused | 10 | All refusals concern invalid alignment. A translation theorem needs an admissible layout |
| Stuck on a missing body | 60 | The fixture lacks code for a call. A theorem for closed programs must discharge this premise |
| Stuck on a reached absurd statement | 1 | The logic and assumptions justifying unreachable paths matter |
| Stuck in a memory operation | 5 | Four also got stuck after translation. A store requiring eight-byte alignment on a block promising four returned zero after translation |
| Fuel exhausted | 1 | The observation does not establish divergence |

The [memory fixtures](../../Proverb/CoreSpec/MemRunLitmus.lean) explicitly
omit the trusted preconditions of their primitives. The misaligned store
illustrates why checking the runtime signature alone does not justify
the assumptions of [Core soundness](../../../spec/13-core.md#soundness).
The current [runtime comparison](../../../compiler/xtask/src/runtime.rs)
skips Core runs that get stuck or exhaust fuel. A future simulation proof
needs to identify the exact domain of lawful calls and show that admitted
programs satisfy its premises. Keep the behavior on raw faulting inputs
separate. In particular the [fault decision](../../../issues/core-faults-after-erasure.md)
asks whether a lower-level interpreter must diagnose the same fault on
those inputs.

## Reproducing the checks

Run `lake build Reference.Validity` in `lean/`. The model test target
`lake build ElabTests` also imports [the audit](../Validity.lean). The audit
checks named declarations in `Reference.Validity` for transitive axiom
dependencies beyond Lean's `propext`, `Classical.choice` and `Quot.sound`.
This includes private helper theorems and the proofs inside each stage
record. Each cited theorem must actually exist in its compiled module.
After an edit only to the JSON, run `lake env lean Reference/Validity.lean`
as CI does to check the new citations even with a cached build.

From the repository root, run

```sh
python3 .github/scripts/test_lean_coverage.py
(cd compiler && cargo xtask rfcs --rules-json >/tmp/provenance.json)
python3 .github/scripts/lean_coverage.py --base origin/main \
  --provenance /tmp/provenance.json --surrounding /tmp/surrounding.json \
  --out /tmp/rules.json --declarations /tmp/declarations.json
```

The [inventory](../../../.github/scripts/README.md#lean-coverage) separates
proof citations, ordinary definitions and executable examples. It includes
unlinked rules and untagged helpers. Whole-rule status measures the first pass. Stage agreement and composition
are tracked separately. Existing differential tests continue independently
while the judgments and checker proofs are developed.
