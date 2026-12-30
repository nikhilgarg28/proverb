# Reconcile the accepted generic-core decisions end to end

- **Kind:** task
- **Status:** open
- **Blocks:** runnable proof-capable generic source through development dictionaries and release specialization
- **Rules:** `core.syntax.decls`, `core.check.trait`, `gen.compile`, `elab.dict`, `gen.assoc`, `gen.impl.coherence`, `mod.std.trusted`, `fn.pointer.from`, `logic.eq.replace`, `perm.index-eq`

## Goal

Reconcile [core-generics-choices](core-generics-choices.md), G1-G11 and G7a,
across the specification, Rust, independent Lean references/model, the
entire compiler pipeline, standard library and litmus. The closed choice
record means decisions are complete, not that this work is done. Preserve
the accepted fast-runtime, fast-compilation and signature-guarantee
priorities, with explicit boilerplate where needed.

Foreground discussion records decisions only in one amended commit. The
owner authorized the specification PR followed by separate background
implementation. Do not edit or switch the foreground worktree while
carrying out the reconciliation; use isolated design and build checkouts.

## Specification PR

Inspect current main and PR #44 before editing. At handoff #44 remains
open on core-generics-design at 95141ee37774b73d53c5feef0881bb646eaeed7f,
with merge conflicts and an outdated draft RFC. Prefer reconciling that
existing proposal rather than duplicating it, preserving its history in
issue logs and all accepted decisions. Inspect a remote head before a
rewrite and use a lease. Keep one commit for this design section.

Read the RFC process, playbooks and template. Resolve RFC number collisions
against main and other open PRs. Reconcile rules, accepted records,
accepted/rejected boundary examples, CHANGELOG and applicable generated
indexes. QUESTIONS.md is generated locally and is no longer committed.
New qualified syntax may need explicitly reported paper fixtures until
the build stream supports parsing; do not claim those verdicts executed.

G2 supersedes source contract-refinement/adapters from the old proposal.
G3 requires development dictionaries, not temporary always-specialize.
G6 permits Copy evidence for associated types. G8 rejects the old rule's
unnecessary rejection of fixed-argument wrappers. G11 adds explicit source
qualification. Reconcile the whole proposal, not just these examples.

Retain existing trust boundaries. G9 authorizes explicit validated binding
metadata for approved operations, not new trusted operations or unchecked
contracts. Obtain the required fresh adversarial review, fix findings,
run applicable artifact/pr-check checks, publish the design PR against
main and attach it to the task. Do not merge or push to main.

## Implementation and completion requirements

Follow the model-first workflow on a separate build branch stacked on the
design as AGENTS requires. Completion requires source programs to check,
elaborate, validate in core and execute through C and Cranelift under both
development dictionaries and release specialization. Include:

- Generic functions, structs/enums, trait calls, associated types and
  qualified paths, preserving visibility and original declaration identity.
- Checked generic contracts, logical trait members, laws and default
  method bodies. A generic max must use checked comparison contracts/laws
  to establish its promised result, not merely execute a comparison.
- Exact source/core trait-member signatures after substitution and
  renaming; uniform public contracts even on concrete trait-method calls.
- Copy and Discard guarantees, linear associated values, lawfully held and
  transferred permissions, and no implicit clone or runtime move flags.
- Independent frontend and core coherence checks. Overlap ignores logical
  indices, distinct bounds and associated outputs; application still checks
  all indices and bounds. Ordinary type arguments retain their identity.
- A validated conservative G4 finite-instantiation criterion covering
  direct/indirect calls, trait arguments and member-owned type arguments.
  The later relaxation issue does not authorize relaxing G4 now.
- A precise validated G8 structural termination criterion admitting
  unchanged arguments with well-founded progress. Cover mutual cycles and
  growth/reset across arguments, not only a local decrease on one edge.
- Full trait-application identity for associated types, including receiver,
  trait type/logical arguments and the associated type's own logical
  arguments. Preserve relationships among repeated indices and a
  declaration's own logical parameters across both compilation strategies.
- Existing equality/explicit-rewrite and permission-index obligations.
  Do not silently equate distinct keys, discard equality evidence, infer
  freshness from names, or replace accepted behavior with the old draft's
  unvalidated syntactic-equality assumption.
- Function addresses under existing eligibility and one-pointer rules;
  generic memory/reference operations for distinct layouts; safe erasure,
  runtime IR and both backends; validated intrinsic bindings preserved
  through aliases, dictionaries and specialization.
- Diagnostics and meaningful source/core/backend/Lean comparisons. Include
  rejection tests that fail when the new rule is weakened, and source runs
  for both profiles/backends. A green comparison that omits an unsupported
  construct is not evidence of support. Differential tests and rechecking
  specialized core are not proofs of source-to-core preservation.

Const generics and derive generation remain follow-ups under G1. Preserve
their language status without claiming they are built. Do not silently
drop other G1/G10 requirements to declare completion. Keep this task open
until the requirements are actually met; partial PRs report precise gaps.

## Dependencies and limits

Inspect current PRs and accepted owner logs, including #35, #46/#50 and
#57/#58. The accepted contract/assurance stream owns its machinery; do not
duplicate it or accept all proposed semantics merely because a build
exists. Preserve accepted using trust-marking/mut decisions and generic-
core-first ordering. Proposed code-organization/Scope changes and RFC
0002 Try semantics remain outside this task unless separately accepted.
The G6 cross-record does not adopt the Try protocol.

Keep unrelated type/numeric reconciliation gaps open unless actually
completed. If a genuine semantic boundary remains unspecified, record a
precise owner question and finish independent work rather than guessing.

## Verification and delivery

Run required Rust/Lean/litmus/integration checks appropriate to changed
stages and report exclusions explicitly. Measure affected compilation
stages against the base on the same machine, optimize reasonable hotspots
and report necessary regressions honestly with compile-time-change when
applicable. Necessary compiler slowdown is authorized; unmeasured claims
are not. Publish and attach a separate build PR with dependency order and
actual validation. No merging, main pushes, or messages/review comments to
others are authorized by this task.

## Log

### 2026-12-02, generic-core foreground decisions complete

The owner accepted G11 A, completing G1-G11 and G7a. Created the background
reconciliation task and retained the closed decision record separately.
PR #44 is the existing design proposal to inspect and reconcile; no
specification or implementation completion is claimed at handoff.

### 2026-12-02, design reconciliation and review

Reconciled PR #44 as RFC 0007 against current main and obtained fresh
adversarial review. G8's further material criterion boundary is recorded
in generic-termination-criterion.md; no algorithm was silently accepted.
New litmus remains paper coverage. The full implementation remains open.
A first full xtask benchmark build exhausted this workspace's disk; only
this task's failed generated target directory was removed. No baseline
performance number or implementation completion is claimed.

### 2026-12-02, compiler comparison of the paper fixtures

The first build comparison exposed incidental borrowed-temporary and
call-mode errors in the old draft's new examples. Bound their computed
values to locals and wrote explicit borrow markers, preserving each
intended verdict and generic boundary. This corrects the new design
fixtures; it does not waive values.place or claim generic execution.

### 2026-12-02, owner requests completion in PR #59 and selects G8

The owner explicitly requested extending PR #59 across parsing, resolution,
typing, elaboration, core and lowering until generics work end to end.
Selected size-change analysis for G8's additional boundary, recorded in
its closed decision issue. The implementation and formal validation remain
open; this removes the owner-choice blocker, not the work itself.

### 2026-12-03, partial frontend foundation

The build branch adds G7a structural implementation-head overlap checking
in Rust and an independent Lean reference. It removes logical index
positions, preserves ordinary declaration identity through aliases, keeps
repeated parameters related and rejects infinite-tree unifiers. Bounds and
associated outputs do not distinguish heads. Supported receiver shapes
include tuples, arrays and slices. Duplicate ordinary methods still fail;
distinct trait applications may declare the same member name, with ambiguous
short calls rejected and incompatible concrete receiver heads filtered out.
Field access on an abstract parameter now reports P0203.

This is a partial frontend foundation, not completed generic core. Core
declaration coherence, instance applicability and logical-index agreement,
G2 exact contracts, G4 finite instantiation, G8 termination, associated
normalization, qualified member calls, checked generic laws/defaults,
dictionaries, specialization and source-to-execution generic coverage all
remain. So do the generic intrinsic/memory/function-pointer pipeline and
the proved generic max. Existing runtime regression tests do not supply
those missing cases. The G8 owner question blocks its acceptance algorithm;
it is not the reason all the other implementation work is unfinished.

The Lean head unifier is executable, with boundary guards, not a proved
termination or preservation theorem. Unsupported head representations are
reported by comparison. Ambiguous/default method dispatch, logical index
identity and generic comparison-bound availability remain explicitly
omitted. The source parameter-overlap test does not establish the additional
distinct-opaque-constant boundary: that core-input test and its targeted
mutation remain outstanding. Review rejected attempted numeric/constant
probes because they violated the language's opaque-index/plain-data rules;
they were removed, not counted as coverage.

Validation: the Rust workspace tests, types tests, formatting and clippy
passed; the Lean reference, litmus and exporter built. Lean litmus rejected
1,234 unsafe cases and accepted no undefined case. Core comparison agreed
on 225 litmus programs and 20,000 random programs; search comparison agreed
on 20,000 questions. Runtime comparison checked 200 programs and executed
140 through C with sanitizers and Cranelift, with zero disagreements.
Frontend type comparison at each target width agreed on 553 programs,
6,938 types and 160 errors within its reported subset. Overlap mutations in
Rust and Lean were detected by their tests and reverted. Fresh adversarial
review found and helped repair receiver selection, missing structural
receivers and overly broad default fallback. New elaboration/mark goldens
record unsupported generic fixtures as left out/not yet, not accepted.

Measured against the design base on the same machine, standard package
type-checking instructions rose from 1,495,787,124 to 1,531,858,227 (+2.41%).
Single-thread wall time was 346.0 ms versus 377.2 ms; parallel wall time was
162.4 ms versus 165.2 ms. Wall times varied between runs. A focused
1,000-implementation benchmark rose from 622 us to 1,114 us (+79.1%), after
caching trait parameter metadata and rejecting disjoint outer constructors
reduced the initial 1,229 us result. These are compiler costs, not generated
runtime checks. The three package measurements are in perf/log.jsonl; the
base entry says +changes because its only extra file was the benchmark
driver. Both compiler trees were measured before publication. The build PR
requires the compile-time-change label and must remain explicit about its
partial scope. This reconciliation task stays open.

### End-to-end runtime and associated-evidence checkpoint

Ordinary generic source now reaches checked core and executes with development
dictionaries and release specialization through both C and Cranelift. Coverage
includes generic structs/enums, explicit type arguments, qualified trait calls,
checked defaults/contracts, declaration identity, shared bodies across layouts,
Copy/Discard evidence, and associated output methods selected from their declared
bounds. Scope evidence remains abstract even when its receiver looks concrete;
concrete output dispatch normalizes before selecting an implementation. Unused
associated bounds and definitions are checked. Short associated paths preserve
the unique declared application; ambiguous/missing paths are diagnosed and
unrepresented arguments are never silently erased.

This is still an incomplete build checkpoint. Concrete associated normalization
in the frontend, complete frontend prerequisite/signature validation, logical
trait functions/laws/totality and the proved generic max, indexed identities and
equality propagation, and the remaining generic memory/accessor/intrinsic paths
are not complete. Const generics and derive generation remain the separate G1
follow-ups. No source-to-core preservation theorem is claimed.

Validation at this checkpoint: 262 Lean core litmus programs and 20,000 random
programs; Rust core fixtures; 20 source-to-core generic tests; four execution
integration tests covering both profiles and both backends; focused independent
frontend comparison at both target widths (206 types, 23 errors, no differences);
formatting/clippy; repository checks (536 rules, 362 examples, 99 issues, zero
errors, two warnings). Mutation tests detect removal of associated-bound
well-formedness and associated-path argument checks. The two newly parsed
qualified-path package fixtures lose only their `unparsed` metadata.

The full workspace suite still fails recorded elaboration/type/litmus-mark
observations. Accepted concrete associated examples need frontend normalization;
these outcomes have not been weakened. The older default-contract rejection
uses runtime `assert`, so its newly executable acceptance needs reconciliation
with the intended static proof test, not an invented restriction on runtime
assertion. The two-bound associated rejection also needs qualified calls to
reach its intended type-mismatch boundary. These remain explicit work.

A fresh current-main performance checkout was prepared. Its full benchmark
cannot record because the main parser rejects pending RFC syntax; a separate
source-pipeline baseline was recorded. Final same-corpus head measurements and
the compile-time impact report remain pending. Neither this checkpoint nor
passing subset comparisons close this reconciliation task.

### Concrete associated normalization and primitive identity checkpoint

The source query adapters now normalize concrete and conditional associated
outputs, including nested wrappers, while preserving declared abstract evidence.
Both adapters validate their complete reachable declaration component before
querying. Unsupported where clauses and logical index arguments do not disappear
from that model. Concrete outputs are normalized before expression elimination.
The independent broad frontend comparison still reports three diagnostic
mismatches for concrete short associated paths/cycles; those are not hidden.

Review exposed width erasure merging usize/u64 or usize/u32 before core trait
selection. Resolved target integer types now retain source identity through core
checking and both compilation strategies, then lower to ordinary fixed-width
runtime values. A mutation restoring the old elaboration makes the missing-bound
regression fail by accepting u64 with usize evidence. The query declaration
validation mutation also fails its associated Copy-obligation regression.

Validation: 273 model litmus, 20,000 random cases (13,827 accepted, no accepted
undefined execution); Rust core suite; 21 generic elaboration tests; six execution
integration tests, including twelve model cases in both profiles/backends.
Source primitive identity is checked through both target widths and C emission;
actual source native execution remains host-only. Attempting to compile the
32-bit target on this 64-bit host correctly tripped the generated architecture
guard; the test retains that guard and does not silently retarget the program.
All earlier logical-member/totality, indexed identity, frontend diagnostic,
memory/accessor, performance and broad-suite gaps remain open.

### 2026-12-02, frontend call requirements and normalized bound evidence

Generic source calls now defer requirement checks until inference completes.
P0225 covers represented ordinary type arguments, Copy/Discard evidence and
instantiated trait requirements, independently mirrored in Lean. Custom Drop,
logical indices and where predicates remain unrepresented and are not confused
with genuine missing requirements. Diagnostic comparison now retains counts
when multiple errors share a code and line. A new comparison exposed duplicate
Rust diagnostics for one non-tail statement result; it now checks the statement's
inferred type once, as the reference does.

Declared trait arguments normalize through checked associated definitions while
retaining abstract evidence provenance. Relevant candidates are normalized
under a recursion guard; raw declared evidence takes precedence. The new source
forwarding example executes through C/Cranelift in dev/release. This completes
neither logical-member/totality support nor the end-to-end reconciliation task;
all outstanding work recorded above remains open.

The source query adapter now indexes every implementation by resolved trait
identity and reuses the nominal-type index for Drop detection. No candidate is
filtered out because its head or requirements are unsupported. Paired current
corpus type checking fell from 1505.4 to 794.2 ms on one thread (47.2% less), with
unchanged errors. On the frozen main corpus, main measured 302.4 ms and this
checkpoint 332.3 ms (9.9% more). Parallel wall times were 137.4 and 163.4 ms
(18.9% more), subject to shared-host noise. Raw rows are retained under perf/;
these are checkpoint measurements, not completion of performance work.

The standard indexed package record executes 5.505 billion type-checking
instructions versus 7.530 billion before indexing (26.9% less) on the same
72,400-file corpus. Its separately sampled wall times were 1249.2/296.6 ms
(single/all workers), demonstrating why the paired wall measurements above and
instruction counts are reported separately. The small core checker measured
13,474,507 instructions versus main's 13,246,012 (+1.73%).

### 2026-12-02, short generic member calls

`T::member` and abstract `Self::member` now select from declared bounds without
reverse selection from argument/result types. Shared lookup retains associated
promises and rejects competing applications. Member-owned generic arguments
remain supported; arguments on the abstract receiver are diagnosed instead of
being dropped. Independent Lean tests and the source comparison cover these
boundaries, and a short Factory call executes in both profiles and backends.
This closes that call-path gap, not concrete short associated-type cycle
diagnostics or checked logical members/laws.

The concrete implementation `Self` route also retains its receiver through
selection and instantiation. Source execution covers an inherited trait default
on `Wrap<T>`, its ordinary member, and a primitive trait implementation. The
short-call comparison covers 105 types/11 diagnostics at both widths. Removing
the receiver-argument guard makes the new UI test fail; the guard was restored.

### 2026-12-02, explicit proof-kernel foundation

Added an independent Rust checker for a typed dependent-term vocabulary and a
comparison adapter invoking Lean's actual kernel on the same environments,
terms and claimed types. Definitions require checked bodies before admission;
opaque bodies are checked, and forward/self/mutual references do not grant
assumptions. The immutable checked artifact retains its environment identity.

Adversarial review found three false rejections in dependent let conversion,
open natural arithmetic and recursors on open successors. Added their boundary
cases and fixed them. The expanded comparison agrees on 6,069 requests, including
2,136 Rust-accepted requests rechecked by Lean. Removing the application argument
check makes the explicit negative test fail; the check was restored. These are
kernel-fragment results, not a claim of full type-theory implementation.

The source/core seam, logical trait definitions and law admission, totality
through dispatch/defaults, typed runtime captures, explicit rewrite transport
and proved generic max remain work in this task. Legacy boolean proof search is
not a certificate producer and is not silently accepted as this kernel's result.

### 2026-12-02, typed logical source and file interfaces

Added core admission of all typed logical definitions and a source slice for
standalone nongeneric pure functions. The source fixture checks an identity,
its dependent law, a proof parameter and a law client in another file. Opaque
dependent bundles preserve the exported relationship while hiding the body.
The fixture erases and returns 42 through both profiles and both backends;
this is not yet the promised generic maximum proof.

Adversarial review identified source omissions for nonproof holes, where
requirements, logical equivalence and trailing semicolons. Each now has a
regression and is checked or explicitly rejected. Review also identified a
context-dependent equality-transport conversion; normalization now carries
that context and avoids reusing its reductions under different binders.

Nine focused source tests pass. The latest comparison before the additional
source guards covered 6,095 requests with 2,153 Rust accepts rechecked by Lean
and no disagreement, including the exact source-produced environment. The
separate frontend type-only command/reference still omits logical body checking.
Remaining work includes typed runtime captures and certificates, generic
logical witnesses, totality through dispatch/defaults and proved generic max.

### 2026-12-02, logical checkpoint validation and compile-time repair

The full workspace suite now passes, after auditing its observation updates
and fixing two boundary examples in the dependent design PR. The default-body
example now requests a static proof; the two-bound example uses separately
bounded helpers to reach the intended type mismatch. Their rejection outcomes
are preserved. Clippy passes; repository checks report 536 rules, 362 examples,
99 issues, zero errors and two existing warnings. Core comparison agrees on
275 fixtures, 20,000 random programs and 20,000 proof-search questions. The typed
kernel comparison now covers 6,101 terms, with 2,155 Rust accepts rechecked by
Lean and no disagreements, including generated transports, dependent pairs and
order derivations.

Mutation checks detect allowing order-proof elimination into data, accepting
a checked Nat as a proof, and skipping unused logical-definition admission.
Every mutation was restored. A fresh read-only adversarial review found no
new issue in consuming environment extension or dependency-component sealing;
snapshot, invalid append, dependency and opacity regressions cover them.

The logical-source path previously rechecked prefixes and bundled unrelated
definitions together. Reusing checked prefixes and separating independent
bundles reduced elaboration of 80 independent logical functions from 112.88 ms
to 0.88 ms on the same machine; whole-process peak RSS fell from 156,236 KB to
9,392 KB. Exact sources and samples are in perf/logical-source.json. This is
a within-feature comparison, not a main-versus-head or whole-build result.
Typed runtime contract/capture integration and generic laws/max remain open.

The standard whole-corpus benchmark was also attempted. Its parser stage
rejects 120 syntax errors in the expanded corpus, so the command exits 1 and
does not append a benchmark record. Remaining stages completed; their raw
output is preserved in perf/logical-checkpoint-bench.txt. The small core/runtime
workload is recorded separately. This does not establish a whole-pipeline gate.

### 2026-12-02, generic logical terms and typed runtime certificates

Standalone logical functions now admit explicit Logical + Copy type parameters,
explicit type arguments and higher-order arrows. Bodies check under abstract
types. Universe-polymorphic source declarations remain open: proof types used
as ordinary type arguments report P0300 rather than conflating Prop and Type.
Linear/resource parameters, logical indices and unsupported bounds remain gaps.

Added a typed runtime postcondition bridge in Lean first, then Rust. It derives
an obligation from the actual scalar body, fixed entry captures, Boolean
branches and direct typed callee guarantees. Calls bind fresh result and proof
values; assignments do not rebind earlier captures. Every callee certificate
checks, including unused functions. Missing bodies, mutable/resource contracts,
mixed legacy contracts and generic/member metadata are rejected by this
fragment. Contracted functions still cannot become function pointers. These
certificates establish partial correctness at returns, not logical totality.

Source guarantees with resolved pure logical calls use the typed path for their
whole guarantee. Generated certificates join the file's checked opaque
interface; failure never falls back to legacy search. Review found ignored
conditional entries; they now report P0300 with rendered diagnostics and tests.
Dependent failures now suppress a duplicate unknown-constant error. The accepted
public-predicate litmus remains unsupported: its recorded observation changes
from two gap diagnostics to one, without changing the required verdict.

Thirty focused source tests cover generic/higher-order types, false laws,
opacity, body forgery, consecutive calls, calls in branches, early returns and
written-over captures. Both profiles/backends execute a source fixture combining
those paths with a caller in another file. Lean passes 289/289 fixtures; core
comparison agrees on them and the existing 20,000-program and 20,000-search
corpora. The random runtime generator does not yet emit typed metadata. Typed
kernel comparison covers 6,113 terms, 2,162 Rust accepts rechecked by Lean and
zero disagreements, including exact emitted certificates and dependent suffixes.

Omitting certificate checks makes six rejection tests fail independently in
Rust and Lean; both mutations were restored. Fresh read-only review found no
remaining blocker in the represented bridge or checked suffix optimization.
The workspace suite and Clippy pass after auditing diagnostic observations.
Generic logical trait witnesses, laws, totality and proved generic max remain
open, along with the earlier identity, memory and comparison gaps.

Sharing checked dependent projection suffixes reduced elaboration of 80
certificates using one logical model from 248.25 ms to 28.78 ms, and peak process
RSS from 593,956 KB to 50,984 KB. Suffix types still grow; this is no linear-size
claim. perf/typed-contracts.json retains sources, hashes and noisy same-host
corpus samples. The small core workload uses 13,490,106 instructions versus the
recorded main baseline 13,246,012 (+1.84%). Whole-corpus elapsed samples vary
substantially; the final pipeline gate remains open.

### 2026-12-02, checked closed logical trait witnesses

Closed logical trait signatures now form checked dependent-pair interfaces.
Every implementation supplies kernel-checked members, including unused laws;
missing/false witnesses fail independently in Rust and Lean. Logical default
bodies check once under the member evidence they use, then instantiate that
checked template. Implementation/default bodies remain opaque even in their
own file. Exact declared signatures and logical/runtime status are enforced.
Evidence-only logical generics preserve Copy/Discard requirements; ?Discard
permits a linear type argument without passing or duplicating its values.

Fresh review exposed and helped repair missing-member crashes, default cycles,
signature refinement, ignored arguments, class omissions, lookup ambiguity,
visibility and concrete Self dispatch. There are 54 logical-source regressions,
including cross-file defaults and forged core evidence. This fragment still
excludes Self-dependent carriers, associated/type-parameter interface families,
interprocedural default evidence minimization and recursive logical bodies.
The outside-module trait-import requirement is a broader remaining frontend gap;
visibility checking alone does not complete method scope. Separate type-only
Rust/Lean frontend commands still omit logical body checking.

Validation: the full workspace suite and Clippy pass. Lean and Rust agree on
294 core fixtures, 20,000 runtime programs, 20,000 proof-search questions and
1,000 new logical-witness mutations (250 accepted). The typed kernel comparison
checks 6,124 requests, with 2,167 Rust accepts rechecked by Lean and no differences.
The witness generator includes dependent pairs, huge naturals and forged/missing
proofs. It is separate from the runtime generator, which still omits typed
postconditions. Removing witness admission makes four Rust rejection fixtures
fail and the independent Lean fixtures/generated checks fail; both mutations
were restored. Review and tests do not establish source-to-core preservation.

Opaque definitions with file-independent types can now be sealed separately.
Type dependencies and potentially transparent body dependencies remain grouped;
components are emitted in dependency order, conservatively joining cycles.
Review found a conversion regression when an opaque value's type depends on a
local transparent type. The narrower criterion and Rust/Lean boundary cases fix
it; removing the guard makes the acceptance regression fail. Fresh review found
no further blocker in this optimization.

On the same machine, 80 closed trait implementations elaborated in 1.50–2.13 s
before grouping repair and 215–473 ms after it; peak process RSS fell from about
728 MB to 248 MB. This is a within-feature comparison: the previous published
binary rejects the new workload as unsupported. Exact sources, binary hashes
and all samples are in perf/logical-witnesses.json. Scalar certificate timing
remains around 27 ms. Small core instructions are 13,491,729 before this slice
and 13,491,608 after (effectively unchanged); the recorded main baseline is
13,246,012. Noisy corpus wall samples are not a stable whole-pipeline gate.
Generic runtime typed contracts, model-dependent logical interfaces and the
proved generic max remain unfinished, along with the earlier identity, memory,
frontend comparison and final performance requirements. This task stays open.

### 2026-12-02, abstract models and generic runtime certificates

Ordinary generic runtime functions now quantify abstract model carriers in their
checked predicates and certificates. Model arguments retain declaration identity
and substitute with ordinary type arguments; no abstract carrier becomes Nat or
a shared runtime layout. Generic calls instantiate checked callee declarations,
then introduce their actual result/guarantee binders. Call and branch transitions
shift model terms as well as value terms. Whole-local disposal empties its model
value while retaining entry captures; ordinary ownership checking still requires
the decided class evidence. Every original generic body checks before development
dictionary compilation; release certificates check again after specialization.

Source supports the represented ModelOf<T> path, ordinary generic forwarding,
multiple model parameters, Boolean branches and cleanup. The generic-proofs
source fixture checks and returns 42 in both profiles and both backends. Swapped
model arguments and returning the wrong input reject. Independent model coverage
also rejects changing a u32 call to u64 despite both logical models being Nat;
logical model equality does not erase runtime type identity. General source
aliases/Model-associated-type elaboration, trait-dependent contracts, associated
and aggregate models, member certificates and proved generic maximum remain
unfinished. Source logical body checks still happen in elaboration/core, not the
separate Rust/Lean type-only command. Runtime certificates express partial
correctness, not total logical definitions.

Validation: 303 Lean fixtures; 20,000 random runtime programs; 1,000 logical
witnesses (250 accepted); a new 1,000-case model/certificate generator (497
accepted); and 20,000 search questions agree with Rust. The typed kernel
comparison checks 6,141 requests, 2,178 Rust accepts rechecked by Lean, zero
differences, including exact source-emitted generic certificates. There are 58
logical-source regressions and ten generic execution integration tests. The
workspace suite and Clippy pass. After the signature-only optimization, core and
elaboration suites, all ten generic execution tests, Clippy and final differential
checks pass again. New P0312 diagnostic snapshots were inspected. Repository
checks report 536 rules, 362 examples, 99 issues, zero errors and two warnings.

Omitting generic-certificate admission makes four rejection fixtures fail in
Rust and Lean and invalidates the generated model expectations. Both mutations
were restored and the restored suites pass. Fresh read-only review found no
soundness blocker in model substitution, binder shifts or generic calls, and
confirmed metadata retention in the later signature-only substitution. These
checks still do not constitute source-to-core preservation.

Generic-call derivation now substitutes signature metadata without traversing
callee bodies. In paired same-host runs with 80 callers and a 400-binding callee,
elaboration changed from 74–77 ms to 62–68 ms. The new shorter-body workload takes
56–85 ms across recorded samples; the preceding binary reports 81 unsupported
source errors and does not perform equivalent work. Existing scalar-certificate
samples overlap at 26–32 ms. Exact sources, hashes and noisy samples are in
perf/generic-certificates.json. Small core instructions changed from 13,491,608
to 13,493,316 (+0.013%); no stable whole-pipeline wall-time gate is claimed.
This reconciliation task remains open for the previously recorded full scope.

### 2026-12-02, logical model families and dependent source signatures

Core logical interfaces now admit explicit model telescopes naming Self and
ordinary trait arguments. Independent Rust/Lean admission checks the family and
its actual dependent implementation witness. New cases cover a relation plus its
law, changed operations with stale laws, wrong receiver models, invalid/missing
binders, and two-model Bool/Nat argument order. The generated witness corpus
mixes closed large-Nat pairs with receiver/argument-model families.

Source now elaborates Self-dependent logical signatures on the represented
unsigned/Boolean models, cross-member signature dependencies, explicit model and
witness parameters, and default templates with transitive signature dependencies.
Member signature order follows dependencies rather than source order. ModelOf<Self>
consumes no implementation witness. Concrete ModelOf<u32> in a signature does not
require the unrelated receiver's model. Distinct u32/u64 implementations retain
separate operations and laws despite sharing the Nat model; tests reject mixing
proofs through one- and two-parameter helpers. All supplied method bodies remain
opaque during later source checking: no opacity exception has been assumed.

The two precise semantic boundaries found during review are recorded separately:
trait-law-implementation-opacity asks whether a supplied implementation law may
use that implementation's operation bodies while constructing its witness; the
owner has been asked. unused-logical-default-recursion records the declaration
boundary for an unused abstract self-calling default. Selecting a cyclic witness
continues to reject. Neither issue authorizes guessed semantics, and no full
logical-totality or proved-maximum claim is made.

The source fixture generic-logical-models checks and erases through both profiles
and both backends; its exact logical environment and family witnesses are also
rechecked by Lean's actual kernel. The dependent constructor uses an ordinary
checked let telescope, with a compact constructor for closed field types. Fresh
read-only review found no capture, signature or witness-identity blocker. Omitting
family witness admission makes three rejection fixtures fail in both checkers and
makes the generated Lean expectations false. The mutations were restored.

The new 20-trait dependent workload elaborates in 34–42 ms in recorded paired
samples; the preceding binary rejects it with 80 unsupported-source errors, so
that time is not equivalent work. Existing generic-forwarding samples remain
around 51–58 ms. Closed-witness wall samples varied from 35–60 ms, with later
single-run samples much noisier. Callgrind measured 446,363,611 instructions on
the preceding binary, 453,423,001 before compact constructor terms, and 448,313,727
after (+0.44% over the preceding binary). Small core instructions changed from
13,493,316 to 13,494,127 (+0.006%). Sources, binaries, every repeat and instruction
counts are retained in perf/logical-families.json and the standard benchmark log.
The full-pipeline gate and the previously recorded remaining requirements remain
open; these measurements do not establish whole-compiler performance.

Validation for this slice: the full Rust workspace suite and Clippy with warnings
as errors pass. There are 66 logical-source regressions, 21 generic source-to-core
tests and eleven generic execution integration tests. Lean passes 311 core
fixtures, 20,000 random runtime programs, the integer edge/width matrix and both
1,000-case planted generators. The typed-kernel comparison checks 6,152 requests,
2,185 Rust accepts rechecked by Lean, zero disagreements. Core differential
coverage retains 20,000 runtime programs, 1,000 witnesses, 1,000 certificates and
20,000 proof-search questions. Source logical bodies remain omitted by the
separate type-only references; the checks above do not hide that limitation.

### 2026-12-02, declared trait laws in runtime certificates

Generic runtime certificates now quantify logical witnesses from declared
bounds and request them by full trait application. Exact declared evidence stays
abstract even for a concrete receiver; sharing Nat models never exchanges two
witnesses. Concrete calls use independently checked implementations. Calls and
branches retain evidence binders, and release specialization applies concrete
models/witnesses before removing generic metadata and rechecks the result.

Source ordinary generic functions can prove guarantees using a declared law,
including forwarding, branches, direct member guarantees and qualified member
calls. The current search projects laws and applies one-argument laws to
available values; it does not solve arbitrary law-application chains. A missing
law produces P0312 with a rendered diagnostic regression. Source-order tests
caught a real gap: runtime generic calls must depend on their implicit concrete
witnesses, including inferred type arguments. Dependency extraction now reads
the checked call targets. The concrete source fixture runs through both profiles
and both backends; no implementation-body opacity exception is assumed.

Lean passes 324 fixtures, 20,000 random runtime programs, the integer width/edge
matrix and three 1,000-case planted generators. Rust agrees on all 324 fixtures,
20,000 runtime cases, 1,000 logical witnesses, 1,000 model certificates, 1,000
trait-evidence certificates and 20,000 proof-search questions. The typed-kernel
comparison checks 6,174 requests, 2,199 Rust accepts rechecked by Lean, with no
disagreement, including source-emitted trait certificates and concrete witnesses.
All 69 logical-source regressions, the full workspace suite and Clippy pass.
Fresh read-only review found and reviewed the source-order repair and found no
further blocker in authorization, substitution, specialization or early candidate
metadata. Allowing certificates to invent bounds makes two rejected fixtures
fail in both Rust and Lean and invalidates the generated expectations. The
mutations were restored and the restored suites pass. Comparisons remain tests,
not a source-to-core preservation proof; type-only logical-body omissions remain.

The new 80-function trait-certificate workload elaborates in 203–238 ms; the
preceding binary reports 40 unsupported errors. Existing generic forwarding
executes 955,420,909 instructions before and 956,483,972 after (+0.11%), while
small core checking changes from 13,494,127 to 13,450,291 (-0.32%). Wall samples
remain noisy; exact sources, hashes and all repeats are in
perf/logical-evidence.json and standard records in perf/log.jsonl. This is not
completion of the whole-pipeline performance gate. Runtime member contracts,
general trait-argument/generic witnesses, aggregate/associated models, the
pending law-opacity decision and proved generic maximum remain unfinished,
alongside the other previously recorded full-scope obligations. The task stays
open and PR #59 remains draft.

### 2026-12-02, core typed member guarantees

Core trait members now carry typed predicates. Required declarations check the
predicate's type, while supplied/default bodies prove it independently against
their actual code. Calls expose the declared predicate. Exact conformance
compares public predicate metadata after substitution/renaming and ignores the
private certificate term. A required declaration's proof field is inert: an
unknown constant there grants no assumption and cannot replace an implementation
certificate. Source member-contract elaboration remains unsupported; this entry
does not claim completion from handwritten core cases.

Ten new independent-model cases bring the suite to 334 fixtures. Required and
default dispatch, an inert required proof field, and a generic method with
renamed parameters alongside Self/trait parameters execute in both profiles
through both backends. Missing/changed predicates, wrong returns and unused
malformed declarations/defaults/implementations reject. A 1,000-case planted
member generator varies model positions, call values and rejection mutations;
400 accept and Rust/Lean agree. Omitting exact predicate conformance makes two
rejected fixtures accept in each checker. Omitting implementation-body
certificate admission makes a further two accept. Both mutations invalidate the
generated expectations and have been restored.

The full Rust workspace suite, Clippy and repository checks pass; checks retain
536 rules, 362 examples, 101 issues, zero errors and two warnings. The restored
model passes 334 fixtures, 20,000 runtime cases, four 1,000-case planted generators
and the integer width matrix. Focused differential checks compare 1,000 runtime
cases, four 1,000-case planted generators and 1,000 proof-search questions with
no disagreement. Fresh read-only adversarial review found no blocker and its
inert-proof and renamed-parameter regressions were added. These are executable
checks, not a source-preservation proof.

Same-host standard small-core instructions changed from 13,450,291 to 13,493,091
(+0.32%); recorded one-thread times are 1.605 ms and 1.614 ms. Both records remain
in perf/log.jsonl. Source canonical contract lowering, comparison-method
contracts, proved generic maximum and the previously listed full-scope gaps are
still outstanding. The open implementation-law opacity decision is unchanged.

### 2026-12-03, owner authorizes RFC 0008 implementation

The owner directed: "consider 65 as tentatively final and proceed with 59
assuming 65 will be accepted", with #65 merged before #59. This explicitly
authorizes implementing the proposed explicit-unfolding/context policy now;
it does not mark the RFC formally accepted or claim implementation complete.
The build is restacked on #65, retaining one amended implementation commit.
The merge order is #44, #65, then #59. Preserve the unfinished source member
certificate work while adding the independent model and full source pipeline
for explicit logical openings. The task and PR remain open until verified.

### 2026-12-03, checked explicit openings and source member predicates

The build now admits each named source logical definition opaquely before
checking subsequent source. A checked dependent pair packages the definition
with its pointwise equation; explicit openings instantiate that equation and
use checked equality transport. The kernel gains no axiom or reduction rule.
Free helpers use directional module ancestry; supplied inherent and trait
members additionally require the same canonical receiver constructor. Imports
preserve their owners. Defaults, bound-only dispatch and indirect local
function values do not acquire body authority. Logical lets, scoped openings,
proof escape and conversion of proof arguments are covered. Runtime openings
currently work only in a contiguous entry prefix, with stable entry captures.

The preserved source member bridge checks closed static required/default/
supplied predicates and their actual bodies. Independent kernel comparison now
includes those predicates and certificates, including the full member scope;
an absent required body is never given a fake proof. Generic implementation
telescopes and receiver-bearing comparison contracts remain unfinished.

Validation: 84 logical source regressions, the full Rust workspace suite and
Clippy pass. Twelve generic execution integrations cover both profiles and both
backends. The Lean suite passes 334 fixtures, 20,000 runtime cases (13,827
accepted, none reaching undefined execution), four 1,000-case planted
generators and the integer matrix. Focused differential checking compares those
334 fixtures, 1,000 runtime cases, all four generators and 1,000 proof-search
questions without disagreement. The actual-kernel comparison checks 6,188
requests, including 2,006 Rust accepts, with no disagreement; it includes 2,000
explicit-opening mutations. Four Lean kernel opening boundaries and fourteen
Lean access boundaries pass. The independent access comparison checks 22,500
module/receiver contexts with zero disagreement. These are executable checks,
not source-preservation proofs; full logical source checking is still performed
in elaboration rather than the separate type-only frontend references.

Fresh adversarial review found order-dependent active equations, lost logical
let values, and a local-function-alias authorization bypass. All three were
repaired and have regressions. Weakening indirect-call rejection, module
ancestry or lexical opening scope makes the corresponding Rust test fail;
weakening Lean ancestry makes its boundary test fail. All mutations were
restored. P0319 has a rendered diagnostic snapshot. Repository checks report
547 rules, 362 examples and 101 issues, no errors and two existing warnings.
Forty-two RFC 0008 fixture sources now parse, so their obsolete `unparsed`
metadata is removed; their source and semantic expectations are unchanged.
They are still paper semantic cases, not forty-two executed verdicts.

Same-host measurements are in `perf/logical-unfolding.json`, with source
variants, binary hashes, all wall samples and callgrind counts. Closed witnesses
drop from 448,347,249 to 311,419,342 instructions (-30.54%); generic forwarding
from 594,997,666 to 250,902,841 (-57.83%); trait certificates from 1,924,090,004
to 1,254,807,915 (-34.78%). The latter two head workloads include the explicit
openings the new rule requires. Per-definition sealing avoids the old broad
file bundle overhead. Identical-source parser instructions change from
1,589,883,695 to 1,587,822,372 (-0.13%). Standard small-core instructions change
from 13,493,091 to 13,492,540 (-0.004%), with recorded single-thread wall times
1.735/1.765 ms. These are focused measurements, not a whole-pipeline gate.

Older implicit-unfolding source tests now open definitions explicitly. Two
internal forwarding fixtures use one declared opaque predicate across calls;
conversion between different opaque wrappers at a later runtime capture is
not covered by those revised cases. Runtime openings after calls/mutations,
general proof statements, comparison-method contracts and proved generic max
still need implementation, alongside the previously recorded generic and
logical-model gaps. No decided litmus verdict was weakened. PR #59 remains a
draft, depends on #44 then #65, and this task remains open.

### 2026-12-03, proof-valued unfolding and ordinary equality use

At the owner's request, RFC 0008 / PR #65 now specifies `unfold!(call)` as
an expression producing an ordinary checked `===` proof, with no ambient
comparison effect. The owner selected that direction and authorized both the
RFC and implementation update. The design keeps module/receiver access,
ordinary visibility, captured arguments and checked dependencies. PR #59 is
restacked on the revised #65; the merge order remains #44, #65, #59.

The build parses the expression, returns its instantiated equation, and checks
ordinary explicit rewrite operands, stored/returned equations and standard
sym/trans/congr/subst applications. Those helpers produce checked Eq.rec terms,
not bodyless assumptions. Prop-valued equations are valid without propositional
extensionality and do not assert their propositions. Logical closures, inferred
proof-valued blocks and prove expressions support these uses. Prove statements
retain established facts; ordinary discarded equations do not install rewrites.
Runtime contract entry prefixes may bind equations and use them in rewrites;
the new generic execution fixture exercises that path in both profiles/backends.

Fresh adversarial review found and repaired ordinary evaluation missing from
rewrite matching, dropped prove-statement facts, and returned-function binders
being mistaken for source parameters. Equation construction now receives the
actual source parameter boundary. The initial normalization fix also expanded
sealed interface types exponentially: four nested helper levels timed out at
12 seconds. Compact comparison normalization now preserves admitted names and
uses separate caches from full kernel conversion; a regression bounds emitted
certificate growth. Independent re-review passes helper depths 1 through 20 in
0.093–0.196 seconds and reports no remaining material blocker in this fragment.
A conservative fast path avoids reinferring comparison terms with no remaining
primitive computation. Generated proof terms still undergo full kernel checking.

Validation: all 92 logical source tests, the full Rust workspace suite, twelve
generic execution integration tests and Clippy pass. Actual-kernel comparison
checks 6,195 requests, including 2,010 Rust accepts rechecked by Lean, with zero
disagreements. The Lean suite passes all 334 fixtures, 20,000 runtime cases
(13,827 accepted), four 1,000-case planted generators and the integer matrix.
Five additional actual-kernel boundaries cover Prop equations, their separation
from truth, ordinary conversion, symmetry and substitution. Focused core
comparison checks 334 fixtures, 1,000 runtime cases, all four generators and
1,000 proof-search questions without disagreement. Weakening compact-name
preservation, prove-fact retention or the no-ambient-effect rule makes its
regression fail; all mutations were restored. Rendered diagnostics were reviewed,
including the forbidden self-containing rewrite. Repository checks report
547 rules, 362 examples, 102 issues, zero errors and two existing warnings.

Same-host optimized measurements are retained in perf/unfold-equations.json,
including exact source variants, binary hashes, wall samples, instruction counts
and the pre-fast-path iteration. The older binary uses statement openings; the
new sources use expression equations with explicit rewrites for the same intended
guarantees. Closed witnesses improve from 311,426,253 to 235,971,382 instructions
(-24.23%); generic forwarding increases from 250,906,774 to 328,248,202 (+30.82%);
trait certificates increase from 1,255,428,485 to 1,644,985,341 (+31.03%). The fast
path reduces the latter overheads from about 51%/47%. Helper chains of 4/8/16
levels add 2.16%/1.71%/1.16% and retain compact certificates. Standard small-core
instructions change from 13,493,224 to 13,490,789 (-0.018%); recorded single-thread
wall samples are 1.647/1.701 ms. The unrestricted standard benchmark still hits
pending parser syntax, so the completed standard record selects `small`.
These are focused incremental measurements, not a final whole-pipeline gate;
compile-time-change remains appropriate. The proofs add no runtime instructions.

The expression-form paper fixtures now parse, and their pending-syntax markers
are removed only in the build. Their semantic outcomes remain paper requirements
unless independently exercised by the source tests. No decided litmus outcome
was weakened. This increment does not close the generic task: receiver/generic
implementation contracts, canonical public predicates for own logical members,
runtime recursion scheduling, later runtime captures/proof positions and proved
generic max remain, alongside the earlier recorded integration/coverage gaps.

### 2026-12-03, preserve selected logical operations in exact member contracts

A runtime implementation may now state its declared guarantee using its own
logical member. Matching substitutes generated binders and identifies a complete
projection from that implementation's checked witness with the same supplied
opaque declaration. It does not normalize arbitrary expressions, expose source
bodies or admit propositional refinement. Written operators and clause boundaries
remain checked separately. The emitted public predicate is still the trait's,
and core admission independently checks the implementation certificate against it.

The new generic identity source checks, elaborates and executes with C and
Cranelift in both profiles. Permanent regressions cover renamed parameters,
dependent members in contract arguments, a preceding proof member, different
helpers with equal bodies, equivalent arithmetic with different source terms,
and different implementations sharing the Nat model. Fresh read-only adversarial
review found no blocker; additional default and qualified-alias probes pass.
Three actual Lean-kernel cases establish selected-member identity while rejecting
body exposure and equality with another opaque declaration. Disabling exact
predicate identity makes the rejection regression fail; the mutation is restored.

Validation: all 94 logical source tests, the full Rust workspace suite and Clippy
pass. Actual-kernel comparison checks 6,216 requests, including 2,024 accepted
requests rechecked by Lean, with zero disagreements. The source comparison now
includes the own-operation and dependent-member cases. The Lean kernel test
program passes. Repository checks report 547 rules, 362 examples, 102 issues,
zero errors and the same two warning categories. No core dynamics or independent
core checking rules changed in this increment; their previously recorded suites
remain applicable, rather than being claimed as newly rerun here.

Same-machine optimized elaboration measurements in perf/member-contract-identity.json
retain identical sources, binary hashes and every sample. Instruction changes are
235,926,183 to 236,130,230 for 40 closed witnesses (+0.087%), 328,286,699 to
328,327,183 for 80 generic forwarders (+0.012%), and 1,644,288,656 to 1,645,136,860
for 80 trait certificates (+0.052%). The standard small-core record is effectively
unchanged (13,491,509 to 13,491,032 instructions); wall samples are retained and
were affected by other validation running on this shared machine. New own-member
contracts cannot be compared to the old compiler because it rejects them.

The task remains open. This closes the narrow source identity mismatch, not generic
implementation telescopes, receiver-bearing contracts, runtime recursion scheduling,
proved generic max, later proof positions or the other recorded integration gaps.

### 2026-12-03, prove generic max from comparison contracts and laws

Generic max now proves both inputs are below its returned value using only the
trait's declared comparison guarantee and reflexivity law. The concrete test
instance is Bool: both static comparison calls and shared-receiver method dispatch
check, elaborate and execute for all four inputs through C and Cranelift in both
profiles. This is an actual generic source proof, not a runtime-only comparator.
It does not yet cover typed certificates for primitive integer comparison instructions.

Logical implication lowers to a checked Pi. Candidate search can project
conjunction facts, apply an implication to an established premise and discriminate
incompatible Boolean equalities. The latter uses checked Bool.rec/Eq.rec terms;
no primitive, assumption or trusted theorem was added. Four independent Lean-kernel
cases cover discrimination in both directions and reject equal constructors.
Value/shared receiver contracts now bind self's entry model before ordinary
parameters, matching core's existing parameter order. Mutable/resource contracts
remain outside this fragment. Both wrong concrete comparisons and wrong generic
return branches reject, as do missing comparison guarantees or reflexivity laws.

Fresh review found steep search growth from trying full conversion for every
irrelevant implication/premise pair. Candidate filtering now skips incompatible
rigid Pi/Sort/Bound type heads and reuses normalized keys. A first, overly strict
key filter also missed conversion through proof irrelevance; review caught both
domain and result cases, now permanent regressions in fact-proofs.prvb. Non-rigid
terms always retain conversion fallback. Final re-review reports no remaining
blocker in these filters or receiver binding. Disabling the fact search or
restoring strict key equality makes the regression fail; both mutations are restored.

Validation: all 98 logical tests, the full Rust workspace suite, twelve generic
execution test functions and Clippy pass. Actual-kernel comparison checks 6,242
requests, including 2,041 accepted requests rechecked by Lean, with zero differences.
The source request set includes both max forms and proof-irrelevance cases.
Lean build and suite pass: 334 fixtures, 20,000 runtime programs (13,827 accepted,
none undefined), four 1,000-case planted generators and the integer edge matrix.
Repository checks report 547 rules, 362 examples, 102 issues, zero errors and the
same pending-syntax/coverage warnings. Separate type-only frontend references
still do not check these logical bodies; differential agreement and kernel
rechecking remain distinct from a source-to-core preservation proof.

Optimized same-host results and exact sources/binary hashes are in
perf/generic-max-search.json, perf/proof-search-failure.json and
perf/proof-capable-max.json. Compared with the preceding member-selection compiler,
40 closed witnesses add 0.040% instructions, 80 forwarders add 1.080%, and 80 trait
certificates improve 27.843% after avoiding impossible bound candidates. The
standard small-core count is effectively unchanged (13,491,318 to 13,491,248).
The pathological 32-implication missing proof falls from 2,552 ms in the first
optimized implementation to 3.75–4.06 ms; 96 implications take 29.4–30.0 ms.
The new max sources take 61–64 ms in elaboration, around 624 million instructions;
the baseline cannot elaborate them, so this is a cost report, not a speedup claim.
Proof search adds no runtime tracking; the checked evidence erases. These focused
measurements do not replace a final whole-pipeline performance gate.

This closes the narrow proved-max/ordinary-receiver milestone for the represented
Bool model. Generic implementation evidence telescopes, integer comparison
certificates, runtime recursion scheduling, later proof positions and the other
previously listed models/indices/integration gaps remain open. PR #59 remains a
draft and still follows #44 then #65; no broader completion is claimed.

The focused core comparison also passes: 334 fixtures, 1,000 runtime programs,
all four 1,000-case planted generators and 1,000 proof-search questions, with
zero disagreements. No decided litmus outcome changed in this increment.

### 2026-12-03, recursive runtime contracts use checked declarations

Runtime contract scheduling now separates checked predicate declarations from
body certificates. Direct recursion, mutual recursion across files and recursive
trait defaults may use their declared guarantees while every present body still
proves its own obligation. Required trait methods contribute declarations only.
Pure logical helpers, laws, defaults and witnesses still depend on checked bodies;
circular logical evidence remains rejected. The finite-instantiation/type-growth
rule is unchanged. Runtime certificates establish partial correctness at returns,
not logical totality or termination.

Two Lean-model fixtures first cover a generic recursive identity and rejection
when the recursive call swaps its captured arguments. Three source fixtures now
parse, resolve, type-check, elaborate, pass core checking and execute with C and
Cranelift under both dictionaries and specialization. Regressions reject incorrect
base returns, incorrect recursive arguments and unused invalid bodies. Disabling
runtime body-certificate tasks makes the unused-body regression fail; the mutation
was restored. Mutable required-member contracts now report the existing explicit
source gap rather than reaching a core failure.

Fresh review and full-suite testing found two recovery/diagnostic problems:
temporary predicates survived failed proofs, and a generated default cycle paired
a trait's span with its implementation's file. Recovery now restores all previous
annotations and definitions, and task locations use the original declaration.
Diagnostic snapshots are unchanged. The new cross-file cycle regression passes.
A performance refinement keeps each checked source predicate for its body proof,
then preserves the final adaptation to the public trait model/evidence telescope.
Reusing the public predicate directly lost that distinction; existing own-operation
and receiver/max tests caught it before publication. Final adversarial re-review
reports no remaining blocker in this increment.

Validation: all 104 logical tests, the full Rust workspace, twelve generic
execution test functions and Clippy pass. The latest actual-kernel comparison
uses 1,000 generated cases per family: 3,260 requests, 1,110 Rust accepts rechecked
by Lean, zero disagreements. The independent core comparison covers 336 fixtures,
1,000 runtime programs, four 1,000-case planted generators and 1,000 proof-search
questions without disagreement. The model-first Lean build/export and full suite
pass 336 fixtures, 20,000 runtime programs (13,827 accepted, none undefined), all
four planted generators and the integer matrix. These checks do not establish
source-to-core preservation or fill the separately recorded Lean-frontend gaps.
Repository checks retain 547 rules, 362 examples, 102 issues, zero errors and two
existing warning categories; no decided source verdict or diagnostic changed.

Same-host measurements in perf/runtime-contract-scheduling.json retain exact
inputs, binary hashes, samples and the pre-optimization iteration. Against the
preceding bdc881d compiler, elaboration instructions change from 236,071,115 to
235,585,608 for 40 closed witnesses (-0.206%), 331,965,684 to 344,558,394 for 80
forwarders (+3.793%), and 1,186,849,970 to 1,229,383,700 for 80 trait certificates
(+3.584%). Reusing checked source predicates reduces the first implementation's
forwarding/trait-certificate increases from about 6.5%/7.9%. Standard small-core
instructions remain effectively flat, 13,490,701 to 13,491,365; wall samples
1.739/1.568 ms are retained without a speedup claim on the shared host. New
recursive sources cost roughly 4–10 ms in elaboration; the baseline rejects them,
so their samples are reported separately. No runtime proof tracking is added.

The recursion-scheduling gap is closed for the represented contract fragment.
The task remains open for integer comparison certificates, generic implementation
proof telescopes, later runtime proof positions, associated/aggregate/indexed
models and the previously recorded integration/coverage work. PR #59 remains a
draft stacked after #44 and #65, with one amended build commit.

### 2026-12-03, primitive comparison certificates and proved integer max

The independent Lean model and Rust core now derive exact true/false facts for
u32 and Bool eq, ne and lt from the actual primitive instruction and operand
values. Static local types survive value replacement. An earlier comparison
keeps its captured values after a write; a new comparison observes the replacement.
Source natural <, > and >= lower to unbounded order. Strict-to-nonstrict weakening
uses an ordinary checked Nat.le.rec proof, including after a declared implication
and across explicit equation rewrites. No axiom or runtime proof tracking is added.

The new u32 generic max proves both inputs are below its result using the same
abstract comparison contract and reflexivity law as the Bool examples. It checks
and executes equal, increasing, decreasing and maximum-value cases in both
profiles through C and Cranelift. A second source covers comparison guarantees
and Boolean order. This does not implement signed or other-width primitive
comparison certificates or complete the aggregate/associated model bridge.

Fresh adversarial review found costly impossible proof candidates and a filter
that initially missed rewriting the weakened fact. Fixed constructor-head
filtering now preserves conversion of arguments and universe levels, and the
weakened result participates in explicit rewrites. Direct and implication-derived
rewrite cases are permanent regressions; final re-review found no remaining
blocker. Replacing actual operands by entry snapshots causes both the Lean model
and Rust differential tests to fail. Replacing the order proof by True.intro
breaks the positive integer max test. All mutations were restored.

Validation: all 109 logical tests, twelve generic execution test functions, the
full Rust workspace and Clippy pass. The selected execution matrix includes 25
core cases in both backends/profiles plus the source fixtures. Lean build/export
and suite pass 347 fixtures, 20,000 runtime programs (13,827 accepted, none
undefined), five separate 1,000-case planted generators and the integer matrix.
The new comparison-certificate generator includes both valid cases and incorrect
operations, operands, overwrite order, returned results and proofs. The latest
core comparison covers 347 fixtures, 1,000 runtime programs, all five generators
and 1,000 proof-search cases without disagreement. Actual-kernel comparison
checks 6,289 requests, including 2,071 Rust accepts rechecked by Lean, with zero
differences. Three new Lean-kernel order-weakening boundaries also pass.
Repository checks retain 547 rules, 362 examples, 102 issues, zero errors and two
existing warning categories. An existing accepted name-binding example using
n > 0 now fully elaborates; its implementation snapshot advances from left-out
to core accepts without changing its decided source or outcome.

Same-host optimized measurements in perf/typed-comparisons.json retain exact
inputs, binary hashes and all samples. Against 6953a44, elaboration instructions
improve 1.271% for 40 closed witnesses, 37.665% for 80 generic forwarders, 16.205%
for 80 trait certificates and 27.507% for the proved Bool max. New integer max
and primitive-contract sources take 67–89 ms; the base rejects them, so these
are head-only costs. perf/comparison-proof-search.json retains the first and
intermediate implementations: the 32-irrelevant-fact rejection falls from 732 ms
to 12.6–13.3 ms; stale-result rejection falls from 1,719 ms to 260–305 ms.
The direct saved-binary small-core comparison is 13,492,111 versus 13,254,369
instructions, with noisy wall samples 1.718/1.538 ms. An initial benchmark launcher
mistakenly rebuilt the head for the intended base sample; that record is explicitly
marked invalid as a baseline and superseded by direct bench-run measurements.
These are focused incremental checks, not a final whole-pipeline performance gate.

The reconciliation task stays open for generic implementation evidence telescopes,
later runtime proof positions, associated/aggregate/indexed models and the other
recorded integration gaps. Separate type-only Lean frontend references still do
not elaborate logical bodies; kernel rechecking and differential agreement are
not a source-to-core preservation proof. PR #59 remains draft, one amended build
commit after #44 and #65.

### 2026-12-03, generic implementation witnesses and shared evidence

Generic logical implementations now quantify their ordinary type models and
distinct declared logical bounds before returning the checked interface. Lean
and Rust construct the same explicit binder ABI independently. Duplicate declared
bounds share a slot; distinct slots stay distinct when actual arguments coincide.
Selected implementations must satisfy all class/bound/index/equality requirements,
with coherence and size-change preflight before recursive proof queries. Exact
local evidence wins; missing represented bound evidence cannot fall back to a
concrete implementation. Unused witnesses are checked as well.

Source receiver identity retains constructor arguments through aliases. Generic
supplied operations, laws and inherited logical defaults use their declared
bounds. Two new source fixtures prove wrapper laws, retain their proof in a
certified runtime function and execute through development dictionaries and
release specialization in both C and Cranelift. Generic runtime member contract
adaptation remains unfinished: the private implementation telescope must not be
mistaken for the public trait predicate. Source logical trait arguments,
associated/indexed witness families and aggregate models remain explicit gaps.

Fresh adversarial review found exponential duplicate evidence in an acyclic
bound diamond. Both model/reference builders and source production now emit
checked let sharing; successful resolution caches include the full generic scope.
Kernel inference caches include the complete binder telescope, term identity and
reduction mode. They cache successful checked results only. The review's largest
initial diamond falls from seconds to about 18 ms including startup; the artifact
also retains larger depths, all samples and intermediate results. Final review
found no remaining blocker. Removing either cache's context key makes its scope
isolation test fail. Skipping witness admission makes both Rust and Lean reject
fixtures fail, including an unused forged generic witness. All mutations were
restored and the restored Rust core suite, Clippy and Lean suite pass.

Validation: full Rust workspace, 111 logical tests and twelve generic execution
test functions pass. The latter now include 29 core cases in both profiles and
backends plus the source fixtures. The observer harness clears only its newly
created adapter's old typed contract; the original main and its certificate remain
checked. Lean passes 357 fixtures, 20,000 runtime programs (13,827 accepted, none
undefined), six separate 1,000-case planted generators and the integer matrix.
The new generic-witness generator includes model-dependent bound slots. The final
core comparison covers all 357 fixtures, 20,000 runtime programs, all six generators
and 20,000 proof-search questions, without disagreement. Actual-kernel comparison
checks 6,311 requests, including 2,085 Rust accepts rechecked by Lean, without
disagreement. A mistyped diff-proof-kernel command printed usage; the correct
diff-proof --fuzz 2000 subsequently produced these results. Three existing exported
reject cases update checker error text only; programs and verdicts are unchanged.
Repository checks retain 547 rules, 362 examples, 102 issues, zero errors and two
existing warning categories.

Same-input optimized measurements against 219c8d1 in
perf/generic-implementation-witnesses.json show elaboration instruction reductions
of 17.203% (closed witnesses), 26.767% (generic forwarders), 31.891% (trait
certificates), 45.016% (Bool max) and 45.776% (u32 max). New wrapper/default sources
cost 4.95–7.59 ms; the baseline rejects them, so these are head-only costs.
perf/generic-witness-sharing.json records the diamond inputs and progression.
Direct saved-binary small-core instructions rise from 13,255,064 to 13,490,710
(+1.778%); noisy wall samples are 1.403/1.487 ms. These are incremental measured
checks, not a final full-pipeline performance gate.

This task remains open. Generic runtime trait certificates, later proof positions,
aggregate/associated/indexed models and the earlier integration gaps still need
work. Differential agreement and kernel rechecking do not establish source-to-core
preservation. PR #59 stays draft with one amended build commit, after #44 and #65.

### 2026-12-03, private implementation certificates preserve public contracts

Typed runtime predicates retain their exact public model/evidence arguments.
Implementation body certificates may carry a separate explicit argument list,
selected only from the actual implementation/member scope. Lean and Rust check
the resulting proof against the unchanged public predicate and the obligation
derived from the actual body. Private arguments do not add caller assumptions.
Substitution retains their type/application identities; release discharges them
before removing generic declarations. Required declarations still supply no
body proof, and unused implementation bodies still check.

Source conformance compares both instantiated predicates in the same scope,
renames member-owned parameters and identifies only selected dictionary
projections with their exact opaque source declarations. Generic implementations,
renamed generic methods, contracted forwarding and inherited runtime defaults now
reach execution in both profiles through C and Cranelift. Source negatives reject
a changed argument, a different logical declaration with an equivalent body and
an unproved returned value. Ordinary aggregate model values and indexed evidence
remain unfinished; this does not claim general receiver/model support.

A static predicate may omit a model binder only if its entire remaining term,
including dependent binder domains, does not mention it. A certificate binder may
be removed only if neither its value nor its independently derived obligation
mentions it, with the rebuilt declaration checked again. This is required for
static inherited defaults on aggregate receivers; no placeholder aggregate model
is invented. Fresh review reproduced a release-only default failure when the
unused proof binder was retained. The permanent source regression checks both
ordinary and specialized core, then both backends/profiles. Disabling certificate
trimming makes that release regression fail.

The eight new Lean cases include a certificate that actually uses a model-dependent
bound, with separate implementation and member parameters; exchanging those
private model arguments rejects. Predicate replacement supplies a valid proof for
its replacement predicate, isolating the exact-conformance rejection. Removing
public predicate matching admits that case in both Rust and Lean and fails the
tests. Disabling body-certificate checking admits forged private certificates,
including wrong model order and omitted arguments, and fails both suites. All
mutations were restored; the restored core/logical suites, Clippy and Lean suite
pass. No new axiom, trusted implementation or runtime ownership/proof state was
introduced.

Validation: full Rust workspace and Clippy pass, with 115 logical tests and twelve
execution test functions covering 31 selected core cases plus source fixtures in
both profiles/backends. An initial execution run failed only its expected selected
case count (30 versus the old 29); the new cases are explicitly enumerated and the
final count is 31. Lean passes 365 fixtures, 20,000 runtime programs (13,827 accepted,
none undefined), all six 1,000-case planted generators and the integer matrix.
The final core comparison covers 365 fixtures, 2,000 runtime programs, six
1,000-case generators and 2,000 proof-search questions with zero differences.
Actual-kernel comparison checks 6,355 requests, including 2,114 Rust accepts
rechecked by Lean, with zero differences. Repository checks retain 547 rules,
362 examples, 102 issues, zero errors and two existing warning categories.

Same-host paired optimized measurements against 5583002 are retained in
perf/private-implementation-certificates.json, including sources, binary hashes,
all wall samples and instruction counts. Elaboration instruction changes are
+0.039% for closed witnesses, +1.248% for forwarders, +1.672% for trait certificates,
+3.677% for Bool max, +2.857% for u32 max, +0.137% for generic implementation laws
and +0.123% for logical defaults. The new contract/member/default sources cost
5.76–10.15 ms, with no accepted baseline. Direct small-core instructions change
from 13,491,386 to 13,492,015 (+0.0047%); noisy wall samples are 1.451/1.667 ms.
These costs pay for explicit private proof instantiation and same-scope predicate
comparison; the full-pipeline final gate is still outstanding.

This closes the separate-private-argument representation gap, not the remaining
source logical trait arguments, associated/indexed/aggregate models, proof
statements after new runtime captures, mutable/resource contracts or the earlier
integration gaps. In particular, a later call's result may still need explicit
equality transport at a proof position the current entry-prefix bridge cannot
represent. Kernel rechecking and differential agreement are not a preservation
proof. The task and draft PR #59 remain open, stacked after #44 and #65.

The fresh broad frontend run stops at the 32-bit target with the same three
previously recorded mismatches: 578 programs compared, 7,612 types and 236 errors;
Rust emits P0203 for self/mutual concrete short associated definitions. The 64-bit
pass did not run after that nonzero result. Reported omissions remain explicit:
RewriteStmt (2), UsingExpr (1), UsingStmt (15), WitnessExpr (3), constant/static
initializers (38), unrepresented generic requirement metadata (9), generic
comparison bounds (3), unsupported coherence heads (6), integer conversions (4),
logical index identity (12) and universal place signatures (5). This comparison
has not been described as green or complete.

Final independent re-review found no remaining blocker in this increment. It
separately verified the inherited-default reproducer in dev/release, generic
implementation negatives and the default-specialization regression. Build-only
pr-check against #65 reports 428 files, zero errors and the same 53 authorized
syntax-metadata expectation changes; no new decided expectation change is added.

### 2026-12-03 — concrete short associated paths and source cycle diagnostics

Concrete parameter-free nominal/primitive short associated paths now retain
resolved declaration identity through imports and transparent aliases. Inherent
`Self::Item` uses the same receiver identity. Candidate discovery precedes
signature collection, so declaration order does not select an implementation;
expected output types never disambiguate. Ordinary trait visibility applies
before candidate selection. Parameterized/indexed and cross-module concrete
short lookup remain incomplete; potentially matching unsupported candidates are
not dropped to choose another application.

P0236 is now implemented for recoverable closed associated-definition cycles,
including a receiver or ordinary trait argument that first normalizes through
another associated output. Complete represented metadata, coherence and actual
size-change rejection precede the diagnostic-only graph. It reports one cycle
per SCC, attributes the first cyclic source definition and explains intermediate
normalization dependencies. All sibling queries are visited even when another
fails; completed successes and failures are memoized. Generic/class-only
provenance remains incomplete. Finite nested queries that the current static
analysis cannot establish are not given a fabricated concrete cycle; this does
not claim those queries reach core acceptance. Dependent mismatch suppression
can also hide independent errors elsewhere in an invalid component.

Fresh adversarial review found and fixed inherent-Self lookup, private-trait
visibility in the independent Lean reference, nested receiver provenance,
duplicate diagnostics through overlapping query components, a failed sibling
concealing another cycle, and coherence poisoning through a shared receiver.
Trait-local overlap checks now precede component grouping; unsupported metadata
propagates only to actual dependents. The Lean reference was authored from the
specification independently, without reading Rust type-checker code. All four
reference suites and the reference build pass. A malformed old synthetic CST
fixture gained its missing `For` token, without changing its intended source.
Final review found no additional blocker within this increment.

Validation: full Rust workspace tests and Clippy pass; all 11 new focused type
tests pass, and the 13 generic execution integration tests include the new short
associated/import-alias source through C/Cranelift in both profiles. The broad
frontend comparison now covers 579 programs, 7,636 types and 239 errors at each
of 32 and 64 bits, with zero disagreements. This resolves the three previously
recorded mismatches. Omissions remain RewriteStmt (2), UsingExpr (1), UsingStmt
(15), WitnessExpr (3), constant/static initializers (38), unrepresented generic
requirement metadata (9), generic comparison bounds (3), coherence heads (6),
integer conversion methods (4), logical index identity (12), and universal place
signatures (5). The core comparison passes 365 fixtures, 20,000 runtime programs
(13,827 accepted), six 1,000-case planted generators and 20,000 proof-search
questions (1,708 proved, 1,623 by linear search), with zero disagreements.
Repository check remains 547 rules, 362 examples, 102 issues, zero errors and
the same two warning categories.

Rust mutations disabling cycle diagnosis, ambiguity rejection and trait-local
coherence isolation fail their regressions. Lean mutations disabling visibility,
normalized-query edges and SCC deduplication also fail. All mutations were
restored; focused tests pass again. The initial workspace run failed only the
two stale implementation mark snapshots for P0236, now changed from wrong-code
reports to correctly reported marks. Decided sources/verdicts remain unchanged.

Same-host paired optimized type-stage measurements against 1b52e46 are retained
in perf/short-associated-types.json with exact sources, hashes and samples.
Instructions increase 1.709% for 200 ordinary functions, 2.544% for 40 qualified
associated outputs and 2.213% for 40 conditional outputs. Review's chain workload
exposed repeated preflight assembly: a 128-trait leaf-first chain initially used
129,087,146 instructions versus 30,326,291 before this feature. Shared declaration
fragments reduce that to 33,577,945 (-73.988% from the initial version; +10.722%
against the preceding compiler). Root-first uses 33,599,444 instructions, so the
large source-order penalty is gone. Unsupported-leaf chains similarly fall from
roughly 96 million to 32.46 million instructions. The artifact
perf/associated-component-preflight.json retains initial and final runs, noisy
wall samples, hashes and the unsupported-metadata boundary. These required
static checks add no runtime work; the compile-time-change label remains apt.

An ordinary transparent type-alias declaration still receives P0300 from
elaboration even though runtime type checking expands it. The executable new
fixture uses an import alias; frontend alias coverage is not presented as full
alias elaboration. The task stays open for this and the earlier logical model,
later runtime proof-position, indexed/resource and integration gaps. No core
acceptance criterion or trust rule changes in this increment.

Committed build-only pr-check against #65 reports 440 files, zero structural
errors and the same 53 authorized parsing-metadata changes (the command returns
nonzero for expectation changes). No new decided expectation is changed here.
The new exact rendered-error snapshot retains the diagnostic renderer's final
blank line; whitespace checking excludes only `blank-at-eof` for that reason.


### 2026-12-04, post-merge completion PR begins

PR #66 tracks the remaining accepted generic/proof implementation as ordered
P1–P9 tasks in [generic-proof-completion](generic-proof-completion.md), excluding
const generics and derive generation. P1 implements checked straight-line proof
sites after runtime locals/calls, exact runtime captures, retained unused proof
terms, arbitrary uncontracted results and Unit models. Independent Lean context
comparisons and actual-kernel checks accompany source rejection/execution tests.
The completion record lists validation, performance and reference omissions.
Branches/joins, aggregate/indexed models, broader interfaces/frontend/resources,
logical recursion and integration remain work; this reconciliation stays open.
