# Explicit proof terms

Logical Boolean expressions elaborate to existing Bool elimination with checked
branch equations. A branch's equation is a lambda-bound premise, discharged by
the recursor and reflexivity before its result leaves the expression. The
result model/proposition is shared; neither a selected tag nor an unproved
branch-local fact becomes a global assumption. Native `LogicalIfTests.lean`
checks generic selection, concrete branch computation, wrong-tag premises and
invalid evidence export. Source-generated definitions and runtime contracts are
also submitted to the independent kernel comparison. This adds no primitive,
trusted definition or source-preservation claim.

`proof_kernel` checks typed dependent expressions independently of the frontend.
`CheckedLogicEnv` admits a sequence of definitions only after checking each type
and body. `CheckedTerm` owns the checked term and type and identifies that exact
immutable environment. A copied or changed request is unchecked input. `CheckedProof` additionally
requires that its expected type has sort Prop. Consumers must still match the
exact expected proposition and local context, not only environment identity.
Consuming `with_definition` admits one new definition without rechecking the
prefix. Certificates keep their old declaration snapshot; extension cannot
retroactively change what an existing certificate proves.

Terms use de Bruijn binders. Universe levels in a term are numerals,
parameters of the enclosing declaration, successors or maxima (RFC 0159).
A parameter stands for a positive `Sort` level. A declaration with
`levelParams` equal to two, for example, may use parameters 0 and 1.
The kernel checks the declaration once with both parameters open. At a use,
the constant supplies exactly two levels, and the kernel substitutes them
in its type and, when unfolding, its body. A proof request has its own scope.

In the term store a concrete level occupies one word. A symbolic level
refers to a list containing a lower bound and sorted parameter-offset pairs.
The list retains only the largest offset for each parameter. Since parameters
are positive, `max(1, p)` and `p` have the same normal form. Copying a term
between stores translates these references, including references in constant
arguments. The stored format version occupies a previously unused header word.

The current vocabulary
contains sorts, dependent functions, lambdas, applications, lets, unbounded
natural literals and a fixed logical prelude. The prelude includes Nat/Bool
constructors and recursors, mathematical Int constructors, their represented operations, propositional
constructors/eliminators, natural order, dependent pairs and equality transport.
A request may also admit inductive types (RFC 0031), before its definitions:
the kernel checks strict positivity and compares each data field's level
with the result level for all values of the parameters. A constructor takes
the same levels as its type. A data recursor takes those followed by the
motive level, which can be zero. The Lean bridge moves that last argument
to the front for Lean's recursor. For example, `List.rec` at levels `[2, 1]`
eliminates a list of large values into an ordinary type. A single-constructor
non-recursive type (a structure) is admitted without Lean's structure eta and
projections, so this kernel accepts fewer conversions on it than Lean's.
The bit operations (`Nat.land`, `Nat.lor`, `Nat.xor`) compute on numerals
only, as Lean's kernel does. Natural division and remainder are not
primitives: `Nat.div` and `Nat.mod` are prelude definitions, by recursion on
a fuel with the divisor doubled at each step (`Nat.divGo`, `Nat.modGo`),
with `n / 0 = 0` and `n % 0 = n`, and the prelude proves `Nat.mod_lt` and
`Nat.div_mod_eq` about them. When the admitted definitions are exactly the
prelude's (`prelude::quotient_definitions`), weak-head reduction computes a
quotient whose arguments reduce to numerals natively, before unfolding; the
Lean model has no such fast path and unfolds, and a test checks that the two
agree. The deciders
`Nat.beq` and `Nat.ble` (`Nat -> Nat -> Bool`) compute on numerals and take
Lean's defining equations on constructors (`beq (n+1) (m+1) = beq n m`,
`ble 0 m = true`, and so on), which is what the prelude's reflection lemmas
need. User constants require bodies;
there are no user axioms, metavariables or unchecked recursive declarations.
Opaque definitions are checked before their bodies become unavailable to
conversion. Definitions must be supplied in dependency order; recursion must
already be represented by a checked eliminator.

Conversion includes beta, let and transparent-definition reduction, the modeled
constructor/recursor equations, function/record eta and proof irrelevance at the same
proposition. Inference and context-dependent normalization keys identify the
complete interned binder telescope, term and reduction mode. Interning each
telescope prefix reuses the identity of scopes with identical binder types.
Context-independent normalization can reuse a result across telescopes.
All caches are private to an environment. The required binder count of each
interned term also lets lifting and substitution skip unaffected subterms.
Changing a declaration requires another environment. Natural literals serialize
as decimal strings, avoiding a machine-width limit on the logical domain.

`cargo xtask diff-proof --fuzz 2000` sends exactly the same definition sequence,
term and claimed type to Lean's actual kernel. Build its executable with
`cd lean && lake build proof-kernel`. The adapter admits only the fixed prelude
names and uses checked declaration admission, `Lean.Kernel.check` and definitional
equality. It does not introduce `sorry`, call a tactic or accept a search verdict.
The comparison includes positive dependent derivations, targeted negative cases
and arbitrary small syntax; every Rust-accepted case is checked again by Lean.

Programs carry `logical_definitions`. Core admission checks every type and
body, including unused definitions, before runtime functions. The Lean core
entry requires an actual kernel environment when this field is nonempty; it
fails closed when one was not supplied. Runtime erasure reuses normal core
admission and gives logical definitions no runtime entry.

The untrusted `seal` builder groups a file's definitions by dependencies in
their types and bodies, packaging each connected group into a checked opaque
pair. Unrelated definitions do not inflate one another's dependent interfaces.
Exports are transparent projections of that
opaque value. An exported law retains its exact relationship to the exported
function without making the function's body available to clients. Neither
field order nor a supplied universe annotation grants authority. Checked
transparent suffix abbreviations share projection chains between exports;
they still end at the same opaque root. Suffix type annotations still grow
with the dependent interface, so this is not a linear-size guarantee.

Source elaboration currently uses this path for standalone pure logical
definitions, including explicit `Logical + Copy` parameters at `Sort 1`,
in the represented vocabulary. Source universe-polymorphic declarations and
general trait evidence are not implemented by that slice. The comparison includes the
exact environment emitted from a source fixture with a dependent exported law
and a client in another file. Source calls and body typing are not independently
elaborated by the Lean frontend reference yet; kernel rechecking is not a
source-to-core preservation proof.

Runtime functions can carry a typed postcondition predicate and an explicit
certificate. A separate symbolic pass derives the obligation from the actual
represented body: entry snapshots stay fixed across assignment, Boolean branches
add only the actual test's equality, and direct calls introduce a fresh result
and the callee's exact typed guarantee. Every callee's body certificate is also
checked. The existing ownership/type checker still validates the runtime body.
The predicate's type and the certificate's proposition are checked independently;
an arbitrary well-typed value cannot serve as a certificate. These guarantees
also preserve the existing ban on taking a contracted function's address.

This fragment supports unsigned/signed integer, Boolean and nonrecursive
struct/enum models, value/shared parameters, abstract generic model parameters,
straight-line statements, Boolean branches, enum matches (with explicit arm transport in loop-bearing source)
and ordinary/direct generic/trait-member typed calls.
It rejects mutable/charter contracts, mixed legacy contracts,
unsupported statements and missing bodies. Source elaboration currently selects
it for a guarantee containing a resolved pure logical call or a deferred trait
member call. The latter's actual logical declaration is resolved on this path. The complete
selected guarantee must check; failure never falls back to legacy search.
Source definitions become opaque before subsequent source checking. The untrusted
`unfold` builder pairs each supplied definition with its pointwise equality to
the body; ordinary kernel admission checks the pair constructor and all universe
annotations. For proof-valued definitions, elaboration builds that equation
only for declarations that source might explicitly open. Other proof-valued
bodies are admitted directly as ordinary checked opaque definitions. Explicit
source unfolding expressions return the pointwise equality as an ordinary proof.
Standard equality helpers and explicit rewrites use checked `Eq.rec` transport. No reduction rule, assumed equation or runtime state is added.

For equality of record snapshots, an explicit rewrite can change the
proposition stored in a neighboring proof field. Elaboration generalizes
the affected visible proof fields, checks reflexivity in the rewritten
telescope, and uses `Eq.rec` to recover the original goal. The original
field witnesses discharge the generalized premises in the reflexive
case. Proof irrelevance still applies only at the same proposition.
The internal equation is unavailable to ordinary source naming or automatic law
enumeration. Core kernel acceptance establishes mathematical validity, not
source module authority; that policy is separately checked in the frontend.
These runtime certificates express partial correctness at returns. They do
not establish termination and cannot be used as total logical definitions.
Source trait contracts support value/shared receivers and recursive runtime
calls. Checked predicate declarations are scheduled before body certificates;
every present runtime body must still prove its declared guarantee. Pure logical
bodies cannot use that scheduling to justify a cycle. Generic implementation certificates instantiate their own checked model/evidence arguments.
The legacy `Term`/`Search` path remains a
separate scaffold, and its successes are not certificates from this kernel.
Structural/measured source recursion requires
checked elaboration into eliminators, not a self-assumed logical constant.


Logical trait interfaces carry a checked type or a family of types. Explicit
`logical_models` binders name Self or ordinary trait parameters; each concrete
implementation witness is checked against that family's application to the
corresponding models. Both core checkers validate unused declarations, missing
or extraneous evidence, model binder identity and order, and the actual dependent
proof. This evidence is erased and is not a runtime dictionary field. Model
types do not identify implementations: unsigned integers share Nat models while
retaining distinct declaration/application identities.

The source fragment supports Self-dependent models for unsigned/signed integers and
Boolean values, dependent logical member signatures, checked defaults, and
explicit model/evidence parameters on logical helpers. Signature dependencies
determine member order, independent of source declaration order. Defaults bind
the members their signatures and bodies require, including transitive signature
dependencies; their checked templates instantiate without reopening private
helper bodies. Exact implementation signatures substitute Self's model and prior
members while preserving declaration structure. Concrete and generic callers
still see opaque trait operations, including in the implementation file. The owner-authorized RFC 0008 access rule permits explicit equations in the
matching implementation/module context; obtaining one does not make the body
transparent.

The generated comparison corpus includes dependent operation/law pairs, concrete
receiver and ordinary trait-argument models, and independent value, proof, family
and metadata mutations. A two-model Bool/Nat fixture rejects swapped binders.
Exact source-emitted definitions and witnesses are also rechecked by Lean's actual
kernel. These comparisons are not a source-to-core preservation proof.

Trait/member ordinary or logical parameters in source logical interfaces,
associated/indexed/recursive models, general source
type aliases and charter inputs remain integration work. A source type parameter with
both a pure logical carrier and trait evidence remains outside this fragment.
The default demand scan conservatively requires a full witness when an ordinary
helper takes abstract Self as an argument; ModelOf<Self> consumes no witness.
Selecting a cyclic implementation witness rejects independently of source
checking. Direct unchanged self-calls without a measure, direct mutual calls,
and represented cycles through generic helpers reject at default declarations,
including unused or overridden defaults. Helper arguments retain source type
identity through permutations and imported names; another nominal type with
the same model, or a type containing Self, does not become Self. A required member can break the declaration cycle but
must still be proved by each implementation. Declared measures, changed-input
recursion and higher-order self references remain explicit P0300 gaps. Cycles involving stored logical-default function values remain P0300 until
higher-order call provenance is checked. The helper graph scans reachable bodies
once and composes formal-parameter identity edges without specialization.
Associated/indexed argument forms, higher-order provenance, and complete
source totality remain unfinished; the owner
boundary is recorded in `issues/unused-logical-default-recursion.md`. Native
graph/reference checks do not establish preservation of source graph extraction.

Generic runtime certificates quantify one abstract Sort 1 model for every ordinary
type parameter. Explicit `models` arguments apply the closed predicate and
certificate; type substitution retains them through specialization. Abstract
models are not assigned Nat, Bool or a shared layout identity. The current
concrete model bridge covers unsigned integers, signed integers, Bool, Unit and
nonrecursive structs/enums. Every typed generic
body is checked before dictionary compilation, and specialized certificates are
checked again. Generic calls instantiate checked declarations, with fresh result
and guarantee binders; call and branch binders shift model terms as well as value
terms. Explicit whole-local disposal empties its model value without changing
entry captures; the ownership checker still requires Discard evidence.

The generated certificate corpus varies model telescopes, model positions and
which input is promised/returned. These are additional planted checks, not a
source-to-core theorem. Recursive, indexed and associated models, mutable/charter
contracts, generic runtime implementation proof adaptation and totality remain separate work.

Enum models encode a finite tagged payload sum with the existing Boolean and
dependent-product primitives. Tags remain distinct even when their payload types
and values agree. Construction reads the actual declaration's payload models;
specialization retains nominal origin and phantom model arguments. Every retained
argument is checked as a closed Sort 1 type, even in unused declarations with no
proof-bearing function. Generic templates cannot override the origin. These
checks add no axiom or runtime storage. The enum source fixture forwards values
through generic contracts, logical trait defaults and retained loop proofs, then
uses ordinary runtime matches in both profiles and all backends. A separate
proof-bearing match fixture reconstructs concrete and generic variants, transfers
non-Copy payloads, and continues after a match. Each arm introduces the actual
declared payload models and an equation with its selected constructor. Coverage,
arity and binder uniqueness are checked independently of candidate proofs.
Payload cleanup follows explicit core end statements; source block facts remain
lexical. The comparison checks terminal enum-arm contexts and actual emitted
certificates. Loop derivation and its independent trace also support enum payload binders.
Source loop replay explicitly enters actual arms and checks their payloads,
constructor premise, backedges, returns and shared loop exits. Terminal matches
and matches whose arms jump through break/continue are covered, including a
match after a loop. Continuing enum joins bind one checked current model value
for every changed capture; each actual edge supplies its own value. Reconstructing
the input constructor can retain equality to the common scrutinee, using only
checked constructor premises. Other result values remain abstract. No unexecuted
payload, default inhabitant or private callee fact is invented. Named proof
transport uses the existing checked substitutions. A bare `===` contract on a
whole generic or aggregate parameter, shared/value receiver or named result
selects the typed path without extra proof syntax. The frontend identifies these
captures by their resolved declarations. Explicit proof/logical-call selection
is still available; neither route falls back after a failed typed check.
Automatic routing for contracts mentioning only calculated or projected
aggregate values remains separate work.

Logical Boolean and structural-enum expressions produce checked elimination
terms, including generic payloads, dependent proof results and empty enums.
Enum arms are exhaustive by resolved variant identity; explicit variants with
simple payload bindings and a final wildcard are represented. Constructors
preserve actual tags, payload models and nominal origin. Generic constructors
require explicit enum type arguments and checked class evidence. Each arm has
its own checked condition/constructor equation; branch facts and rewrite
scopes end at the block. Explicitly returned proofs can escape. Runtime callers
use ordinary unfolding equations and explicit rewrites to connect logical
selection to actual runtime branches. Runtime type parameters enter pure logic
through abstract model parameters, including transitive model requirements of
logical helpers; this does not make a runtime value a logical value or waive
Copy/Discard evidence.

Logical matching does not yet handle guarded, overlapping or nested patterns,
indexed/custom/recursive enum models, constructors with unrepresented trait bounds,
or branch-dependent inferred result types. Proposition-valued conditions,
existential expressions and changes to outer logical proof bindings also remain
explicitly unsupported. The native elimination model and actual source-certificate
comparisons validate emitted terms, not source-to-core preservation.

Runtime certificates may request logical witnesses by full trait application.
The generic scope quantifies witnesses only from its declared bounds, then
applies the closed predicate and certificate to the requested models/evidence.
An exact declared bound takes precedence over a concrete implementation even
when its receiver is concrete. Missing, unknown or exchanged evidence rejects;
equal model types never identify distinct witnesses. Concrete calls select an
independently checked implementation witness. Calls and branches shift evidence
binders alongside models and values. Release specialization applies concrete
models and witnesses before dropping generic metadata, then rechecks the result.

Source ordinary generic certificates support receiver bounds without trait
arguments, including direct/qualified logical member guarantees and logical
helper calls. Proof search can project a declared law or apply a one-argument
law to an available value, checking every candidate in the kernel. Runtime call
dependencies include their instantiated concrete witnesses even for inferred
type arguments and when no source guarantee names that witness. The concrete
source forwarding fixture checks and runs through both profiles/backends.
Logical implementation-body opacity is unchanged. General trait-argument bounds,
aggregate/indexed runtime implementation contracts and arbitrary law-application search remain work.

Core trait members may declare typed predicates. Required declarations check
that predicate's type; their `proof` field is inert because there is no body to
certify. Every supplied implementation and default must separately prove its
predicate against its actual body, including unused members. Exact conformance
compares model arguments, evidence applications and predicate structure after
substitution and binder renaming; certificate terms are private implementation
artifacts. A trait call exposes the declared predicate, including on a concrete
receiver. The source bridge supports closed implementations and ordinary generic
callers with value/shared receivers, including declared logical operations.
A certificate may supply separate `proof_arguments`; these are substituted and
selected in the implementation/member scope, then kernel-checked against the
obligation of the unchanged public predicate and actual body. They do not become
caller assumptions. Release discharges these arguments before removing generic
declarations. Source static generic implementations and member-owned parameters
use this path; recursive models and indexed evidence remain gaps.

Unused model parameters may be removed from a source predicate only when its
complete remaining term and binder domains do not mention them. A certificate
parameter is removed only when both its checked value and independently derived
obligation omit it. The rebuilt declaration is checked normally. This permits
static inherited defaults on aggregate receivers without inventing a dummy model;
it does not require a represented value model for an unused receiver.

Source proof search also builds checked conjunction projections, applications of
declared implications, and Boolean constructor discrimination from Bool.rec and
Eq.rec. Non-rigid candidate types still undergo conversion, including proof
irrelevance. The source generic max uses the comparison's branch guarantees and
the trait's reflexivity law; Bool and u32 instances execute through both profiles
and backends. Primitive u32/Bool eq, ne and lt contribute exact true/false
relations over their actual captured operands. Static local types are retained
separately from model values; a later write cannot change an earlier fact or
reuse the entry value for a new comparison. Existing runtime type/ownership
checks still apply. Signed and other-width comparison certificates remain work.

Natural strict-order weakening is an ordinary proof built with Nat.le.rec,
rechecked by both kernels. It can be used after a declared implication and before
or after an explicit equation rewrite. Search filters use only incompatible fixed
constructor heads; they never require syntactic equality of arguments or levels.
The comparison-certificate generator independently varies operation, type,
operands, overwrite order, returned result, call continuation and proof validity.
These checks do not complete the remaining generic model bridge.

Generic logical witnesses quantify one model for each ordinary implementation
parameter, then one evidence value for each distinct declared logical bound.
Deduplication precedes instantiation: two declaration slots remain distinct when
their actual applications coincide. Witness validation, selection and runtime
certificates share that scope builder. Model-dependent interfaces retain exact
model/evidence order, and every implementation witness checks even if unused.

Selection validates coherence and size-change termination before recursive
queries, checks the unique candidate's class/bound/index requirements, and uses
exact declared evidence first. An inherited or normalized bound without a
represented proof path reports a gap; it never falls back to a concrete witness.
Associated equality and indexed witness telescopes remain unsupported. Ordinary
trait arguments are represented in core; the source logical interface still has
its separately documented parameter limitations.

Witness selection constructs a checked let DAG. Completed evidence queries cache
by full application and declared scope; in-progress and failed results never
become evidence. This avoids expanding an acyclic diamond into an exponential
proof tree. The independent Lean model constructs and checks the same logical
obligation without trusting Rust's caches. Differential agreement remains a test,
not a preservation theorem.

Actual scalar/generic core loops now derive a Church-encoded existential
invariant obligation. The certificate must establish entry and every backedge;
breaks continue with their actual current values, and returns establish the
function predicate. Only places that can change contents/availability receive
fresh head models; read-only captures retain identity. Nested jump targets,
moves, ended places and unreachable suffixes participate in carry analysis.
No arbitrary inhabitant, assumed invariant or runtime proof state is added.
Ordinary ownership/type checks and all callee certificates remain mandatory.

Kept proof families form a checked conjunction of templates. Entry/backedge
values must inhabit those templates at current captures. Rust and independent
Lean source/trace helpers enforce lexical scope, explicit kept reassignment and
checked shared-exit transport. Invariant specialization substitutes every
dependent domain, current value and frozen capture together. Backedges pass the
stored named proofs, without searching for an omitted source update. A shared
exit checks its source continuation once under fresh values and explicit kept
evidence, then transports it to actual breaks; iteration-private facts remain
hidden. Rust/Lean generic helper tests reconstruct certificates admitted by the
ordinary whole-program checker. Source traversal invokes the shared head/exit
helpers for represented loops, including nested control, kept-proof updates and
mixed proof blocks; their generic fixtures execute in both profiles through C,
Cranelift and LLVM. Projected/mutable/charter effects, linear logical loop values
and changing availability of carried places at a jump remain representation gaps.

Named proof joins preserve immutable historical captures even after their source
places change or leave scope. Common proposition structure stays visible; missing
values and dependent model types become explicit, erased join arguments checked
on every predecessor. Compound expressions may meet literals or differently
shaped expressions. Their types are inferred under the actual predecessor
context, with beta/let structure normalized while preserving named definitions.
Malformed unused domains and invalid witnesses reject. Different universe
numerals reject without creating an increasing chain of inferred universes.
Lean's independent helper obtains inferred types from its native kernel and
re-encodes only the admitted vocabulary; the Rust helper uses its own kernel.
Neither adapter adds an axiom or makes a certificate from unchecked inference.

Mixed proof-valued blocks execute their runtime prefix before checking the final
value. Only an explicitly exported proof survives the initializer's lexical
scope; anonymous facts and rewrites do not. Pure logical blocks keep their own
logical evaluator. Conditional proof values may run a runtime prefix in each
arm, return early, nest, or update a kept proof. A branch join admits the named
result only from all continuing predecessors. Coverage maps every explicit value
leaf to exactly one source boundary; omitted, duplicate or misdirected exports
reject even if their result is unused. New joined bindings retain their recorded
lexical owner, while anonymous facts and rewrites still end with their blocks.
Proof-valued alias tails without frontend metadata, further condition-fact forms
and divergence propagation from let initializers retain the gaps tracked in
`issues/generic-proof-completion.md`.


Failed while conditions include Boolean conjunction/disjunction, negation and
represented scalar comparisons. The implicit exit predicate is checked before
cleanup and exported only if every continuing exit supplies it; explicit breaks
suppress it. Short-circuit comparison facts can be private to intermediate
control paths. In that case, each actual predecessor proves only the implicit
condition predicate, and the join checks its common proposition over current
values. This does not reopen user proof holes, export arbitrary branch facts or
re-run effectful calls as logical expressions. Ordinary Or constructors supply
disjunction introductions; final certificates use no extra kernel assumptions.

Signed fixed-width and target-width integers use unbounded `Int` models. Their
ordinary runtime types and source implementation identities remain distinct.
Nonnegative values encode as `Int.ofNat n`; negative values encode as
`Int.negSucc (abs(n)-1)`, using arbitrary-precision magnitudes. Runtime range
checking is independent and cannot be discharged by a logical certificate.
Signed values flow through typed calls, joins, loops, explicit unfolding and
logical trait models in the represented whole-place fragment. Signed arithmetic,
order reasoning and general source Int literal/operator elaboration are separate
coverage gaps; this bridge does not implement those operations.


Nonrecursive struct models use checked `PSigma` products of actual field models
and an ordinary nominal marker built from `Eq`, functions and `PUnit`. There are
no added axioms or runtime fields. Constructor models derive from actual operands;
field reads project the parent model. Concrete layout metadata retains source
constructor identity and model arguments, including phantom arguments, across
both compilation profiles. Model-only certificate applications close before
removing generic declarations. The ordinary type/ownership checker remains in
force; a projected move makes the whole parent unavailable to this proof slice.

Source `ModelOf<Wrap<T>>`, generic field-return contracts, concrete struct logical
trait implementations/defaults, branch joins and carried whole-struct loops are
covered. Runtime field expressions obey source field visibility. Source helper
points recover an aggregate's type by kernel inference on its actual captured
value under the complete telescope; final admission still derives it from the
runtime declaration. This introduces no assumption from helper metadata.
Explicit logical `ModelOf<Struct>` parameters, locals, annotated closures and
named free-function results retain their source receiver. Nested field observers
substitute the declaration's actual type arguments. The source declaration's
visibility applies at every projection, including through aliases and returned
models. This metadata carries neither values nor proof facts; all generated
projections still check against their actual model types. Unfolding an observer
produces an ordinary equality usable by the existing rewrite helpers.
Indexed/associated/recursive models, custom `Model` implementations,
general logical carrier values and mutable/projected charter effects remain
explicit integration work. Model-returning trait members and arbitrary
higher-order calls still need source provenance beyond the represented named
free-function path.


Universal logical propositions over represented logical carriers use dependent
function types. Proof closures can obtain their parameter domains from the
expected type, including later proof parameters of an implication. Explicit
applications such as `h(n, premise)` check every dependent argument and retain
lexical captures. Named type/term binders may be renamed without changing a
signature; changing a quantified predicate still changes it. Quantified facts
are not silently instantiated, including a quantified result returned by a
zero-argument trait member. Ordinary declared member parameters remain distinct
from binders inside their results.

Universals over propositions (`forall |p: Prop| ...`) are represented. A universal
over a proof value (`forall |h: @P| ...`) can use the evidence in its
codomain, for example as the bounds argument of a read. A constant
codomain remains unsupported because the resulting kernel term alone
cannot distinguish the quantifier from an implication. Existential library propositions remain work. An unannotated proof
closure has mathematical parameter types, but reading a structural model field
inside it still needs an explicit `ModelOf<...>` annotation for source provenance.
The native tests and actual-kernel corpus check dependent typing and emitted
proofs, not an independent source proof-search policy.
