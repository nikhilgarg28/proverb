# Complete general generic and proof implementation

- **Kind:** task
- **Status:** open
- **Blocks:** general proof-capable generic source beyond the initial checked fragment
- **Rules:** `core.check.generic-logic`, `gen.assoc`, `gen.trait.contract`, `gen.trait.default`, `logic.rewrite`, `logic.unfold.scope`, `logic.unfold.dependencies`, `logic.fn.total`, `elab.generic.identity`, `elab.dictionary`, `elab.specialize`, `perm.index-eq`

## Goal

Finish the remaining implementation described by
[core-generics-reconciliation](core-generics-reconciliation.md), following the
owner's request after PRs #44, #65 and #59 merged. Use one build PR, with a
separate commit and an updated completion record after each task. Decisions
G1–G11/G7a and the authorized explicit-unfolding refinement remain the contract.
This task does not reopen them or make pending proposals accepted.

## Ordered tasks and completion criteria

| Task | Required result | Status |
|---|---|---|
| P1: proofs after runtime statements | Checked proof bindings, `prove`, `unfold!` and rewrites after ordinary locals and calls, with exact captures and callee evidence; no entry-prefix restriction for straight-line represented code | Complete |
| P2: proof scope and control flow | Lexical proof/rewrite scopes through branches and early returns, joins, mutation and represented loops; earlier equations keep old snapshots, missing facts cannot cross paths, and unproved statements cannot be silently erased | In progress |
| P3: logical models and identity | Explicit `snap!(x)` and `model!(x)`; aggregate, associated and indexed model arguments and equality transport; logical indices retain source identity and relationships while erasing at runtime | In progress |
| P4: generic logical interfaces and propositions | User-defined `prop` declarations, proof construction and proof matching; Self-dependent interfaces, ordinary trait/member parameters, associated logical families, checked operations/laws/defaults and generic evidence composition | In progress |
| P5: frontend completeness | Ordinary transparent type-alias elaboration, parameterized/indexed/cross-module associated lookup, trait-import scope, complete represented requirements and exact source signature diagnostics | In progress |
| P6: ownership and resources | Generic mutable/resource contracts, lawful permission transfer, associated Copy/Discard rules, accessors/holds, memory operations, intrinsic binding identity and eligible function addresses across actual layouts | Open |
| P7: termination and totality | Declared logical recursion/measure rules, default dependency checking, complete generic/bound-cycle diagnostics, and validation of the accepted size-change/finite-instantiation criteria without a depth-limit acceptance rule | In progress; direct self, mutual and helper-mediated default calls checked |
| P8: independent references and adversarial coverage | Independent Lean coverage for added frontend/elaboration behavior, exact contract/proposition comparisons, accepted/rejected source boundaries and mutations that detect weakened checks | Open; accompanies each task |
| P9: integration and release checks | Cross-package/re-export integration under accepted organization rules, body-dependency invalidation across two builds, full source-to-execution matrix, compile-time/runtime measurements and clean CI | Open; accompanies each task |

The owner explicitly included these source features in the remaining milestone:

- [ ] `snap!(x)`: explicit snapshot capture with snapshot-specific representation,
  bounds, field visibility and permission erasure. It must not silently substitute
  a potentially lossy model for the snapshot.
- [ ] `model!(x)`: explicit model capture, including declared custom models and
  supported generic/associated instances. Track the requested `!` spelling for
  both operations; reconcile their specification syntax in the design stream
  before treating the current call spelling as superseded. This build PR does
  not edit normative rules.
- [ ] User-defined `prop` declarations: check parameter/witness types, strict
  positivity and the declared least-inductive meaning, with independent Lean
  admission/reference coverage. Retain the accepted declaration visibility.
- [ ] Construction of proofs using declared arms and checked condition proofs,
  including inference of the expected proposition's parameters.
- [ ] Matching/destructuring these proofs: exhaustiveness, scoped witnesses and
  condition evidence, proof-only elimination, and rejection of witness escape.

Each includes parsing, resolution, typing, elaboration, checked core/kernel
integration, independent Lean tests and negative controls, and successful erasure
and execution of containing runtime programs in both profiles/all backends.
Existing built-in recursors, implicit captures and structural enum models do
not complete these items. Const generics and derive generation stay excluded.

Each task may have smaller implementation commits when that makes review safer.
A task closes only when its required behavior, independent checking, rejection
tests and applicable execution tests are present. Partial support remains named
explicitly. Keep the parent reconciliation task open until the agreed milestone
is complete; a green comparison of an omitted subset cannot close a task.

## Verification

Follow the model-first workflow where core behavior changes. A compiler-only
proof plan or source-location map grants no trust: final proof terms still check
against the independently derived core obligations. Lean reference authors work
from the specification without reading their Rust counterpart.

For each affected task, run focused positive/negative tests, weaken the relevant
check and confirm rejection regressions fail, restore the check, and run the
applicable broader suites. Generic source must reach checked core and execute
under development dictionaries and release specialization through C, Cranelift
and the LLVM backend now on main. No new runtime ownership tracking, proof
storage, implicit clone, unchecked witness or trusted operation is authorized.

Record all unsupported cases and omitted comparisons. Measure changed stages
against the preceding accepted baseline on the same machine; retain sources,
binary hashes and raw results. Final validation includes workspace tests, lint,
repository/pr guards, Lean/core/kernel/frontend comparisons, backend execution,
and performance gates. Differential agreement is not a preservation theorem.

## Dependencies and exclusions

Const generics, derive generation and the later generic-recursion relaxation
investigation are excluded. This does not remove them from the language.
RFC 0003/#46/#50 owns its proposed contract/assurance machinery; #57/#58 own
proposed organization/Scope changes. Integrate accepted work without duplicating
those streams or silently adopting undecided rules. Broader unrelated numeric,
Try and standard-library API choices remain outside this task.

[unused-logical-default-recursion](unused-logical-default-recursion.md) records
the owner's declaration-level rule: non-decreasing logical defaults reject even
when unused. P7 implements it alongside the existing cyclic-witness rejection. New material semantic questions
must be recorded precisely rather than hidden behind an implementation limit.

## Log

### 2026-12-04, owner requests one completion PR

The owner requested breaking down all remaining general generic/proof work,
excluding const generics and derive generation, completing the tasks one by one,
and updating one PR after each task. Created an isolated worktree based on main
7c4df1b. The prior three PRs are merged. Main now includes LLVM and the pinned
Lean subprocess fixes; they are retained rather than reimplemented. This entry
records the work plan, not completion. The unused-default decision was presented
asynchronously while P1 proceeds.

### 2026-12-04, P1 straight-line proof sites implemented

Runtime proof bindings, explicit `prove`, `unfold!` values, rewrites and ordinary
logical helper calls now check at their actual straight-line runtime boundary.
Calls introduce exactly their declared guarantee; uncontracted calls introduce
only an arbitrary result. Old equations retain their captured values across
assignment, shadowing and moves, while fresh reads require a readable value.
Unused proof expressions remain checked lets in the core certificate. Unit
results use Lean's genuine singleton model, with its universe and recursor
boundaries checked against Lean's kernel. No runtime proof storage is added.

Independent review exposed ignored move expressions and several erased-code
classification holes. Ignoring a move now emits its ownership effects and
requires Discard (P0320); parenthesized proofs preserve their fact, and resolved
helper/member identities participate in coverage checks. Unvisited proof-bearing
subtrees after a return fail explicitly rather than disappearing. P2 will replace
the remaining fail-closed branch/nested-scope limit with source scope and join
checking; this entry does not claim branch, loop or resource proof support.

Validation: all workspace tests passed; 127 focused logical tests pass after
review fixes; formatting and workspace clippy pass. All three backends execute
the generic sequence fixture under both profiles. Core/Lean comparison covers
372 fixtures, 20,000 generated programs, six 1,000-case certificate generators
and 20,000 proof-search questions with no disagreements. Kernel comparison
covers 6,382 terms (2,131 accepted terms rechecked by Lean). The new independently
written proof-plan reference compares 2,003 requests, including 1,820 exact
successful contexts, with no disagreement; its unsupported cases are explicit.
The 200-program runtime comparison executes 134 cases through all backends with
no disagreements. Lean's full litmus/random suite and focused plan/adapter tests
pass. A Rust mutation exposing a moved capture falsely accepts its regression;
the test fails, and passes after restoration. Lean mutations for fabricated call
guarantees, move readability and omitted aggregate coverage guards also fail
and were restored.

Frontend comparisons report no disagreements: resolution compares 581/582
programs (C-header imports omitted), and types compares represented functions
from 582 programs at each target width. Its omissions remain rewrite/using/
witness forms, initializers, some generic requirements/comparison bounds and
implementation heads, integer conversions, logical index identity and universal
place signatures. These are not covered by the new core proof-plan comparison.
Neither comparison is a source-to-core preservation proof.

The implementation snapshots change two unsupported diagnostics and add new
P0320 cases; no decided litmus program or outcome changes. The standard and
paired new-source measurements are recorded under perf/. Dense proof sequences
remain more expensive than sparse ones; the older compiler rejects those new
inputs, so its shorter time is not equivalent checking. P2–P9 and the parent
reconciliation task remain open.

Profiling the unchanged 20-copy package found a whole-program target lookup for
ordinary functions that have no typed proof code. Deferring it until selection
reduces final elaboration instructions to 313,219,832 versus base 449,375,290
(-30.30%); both report 7,860 expected unsupported/rejected inputs. Existing
40-function prefix/forwarding medians are 5.455/6.801 ms versus 5.428/6.924 ms at
base. New sparse 8/32/64-call medians are 1.580/4.215/11.827 ms; dense equivalents
are 3.334/32.028/139.686 ms. Those new cases are rejected at base. Core instruction
count changes by +0.0032%. Exact binaries, raw samples and the pre-optimization
standard benchmark checkpoint remain recorded, with no whole-build speed claim.


### 2026-12-04, P2 scope clarification accepted

The owner chose lexical scope for anonymous facts in
[anonymous-fact-block-scope](anonymous-fact-block-scope.md): facts introduced
inside a source block end there unless a proof is explicitly exported. Outer
facts remain available; no old capture becomes a fact about a newer value.
The independent control model and source bridge are being reconciled to that
choice. P1 is published as commit 63faffb on PR #66; P2 remains in progress.

### 2026-12-04, P2 control-scope implementation in progress

The typed optional control plan now separates the full certificate telescope
from source-visible facts. Nested scopes, terminal branches, early returns,
explicit proof exports and captured primitive control dependencies have an
independent Lean model and Rust comparison. The new generic source fixture
checks and executes through C, Cranelift and LLVM, in dictionary and specialized
profiles. Disabling source fact filtering makes the scope-leak rejection test
fail; restoration makes it pass. The 2,007-request control comparison checks 504
exact accepted contexts with no disagreements, and the P1 plan comparison stays
at 2,003 requests / 1,820 exact contexts with no disagreements.

P2 is still open. Shared source joins and kept loops remain under construction.
Adversarial review also found that legacy arithmetic contracts/proofs bypass the
typed scope bridge; its independent scope model is being added separately.
The old implementation test that assigned a call result inside both branches
and used their private guarantees afterward must be reconciled to the owner's
explicit scope decision. Conditional value equality does not export an unnamed
callee guarantee; a direct return before leaving the branch remains valid.
No complete workspace or performance result is claimed for this unfinished P2
increment, and P3–P9 retain their stated status.

### 2026-12-04, P2 scope and shared-return increment validated

Source proof/rewrite scopes now follow actual lexical blocks through terminal
branches and early returns. Shared final returns use one common source context,
with checked conditional equations for differing returned values, and transport
one proved source goal to every actual predecessor. Private call guarantees do
not leave their blocks. Explicit proof values can leave pure proof blocks;
old captures remain old after writes. Checked-let certificates retain erased
proof statements, including unused ones. No runtime proof state is introduced.

The legacy arithmetic path also checks lexical fact visibility, including
calls, assertions, explicit proofs, joins and labeled loop transfers. Generic
preparation retains the exact source declaration and structural scope overlay.
Source CLI admission enforces the policy before either erasure strategy. Unique
source declaration keys keep diagnostics correct when two traits have methods
with the same spelling on the same receiver. Required bodyless trait members
never receive body metadata. Tail `if`/`match` returns occur within their source
arms, preserving both facts and ownership cleanup.

A root-only scope without nested scopes, diagnostic locations or proof
statements can omit its extra admission pass after marker validation. The
independent model compares 172 eligible cases with ordinary checking. Removing
the unreachable-proof exclusion in an isolated mutation makes its test fail.
Rust marker tests reject missing, duplicated, reshaped or misnested metadata.
The earlier Rust source-visibility mutation falsely accepts the leaked-fact
regression and is detected; the check is restored. Adversarial review found and
fixed bodyless-member registration and member diagnostic identity. Independent
join mutations test premise/proof admission and exact predecessor substitution.

Validation: the full Rust workspace, all 136 logical tests, formatting and
workspace clippy pass. The new generic scope fixture executes in both profiles
through C, Cranelift and LLVM; the complete generic execution suite has 14 tests.
Lean's full litmus/random suite and focused plan/control/join suites pass. The
control comparison covers 5,009 requests and 2,959 exact accepted contexts; the
arithmetic scope comparison covers 4,000 requests with 2,002 accepted, including
generic functions and trait/impl members. The straight-line plan comparison
retains 2,003 requests and 1,820 exact contexts. All have zero disagreements.
Core comparison retains 372 fixtures, 20,000 random programs, six 1,000-case
certificate generators and 20,000 search questions, with zero disagreements.
Runtime comparison executes 134 of 200 generated programs through all three
backends, with zero disagreements. Repository checks cover 547 rules, 362
examples and 104 issues, with zero errors and the two existing warnings.

Implementation snapshots now reflect tail returns and exact return locations;
loop/alias core snapshots are unchanged after flattening Blocks. The older
branch-call test now distinguishes a direct branch return from assigning the
result and trying to use its private guarantee outside, as the owner decided.
No decided litmus program, expected error or verdict changes.

P2 remains open: general source proof statements after continuing joins,
subsequent forks, mixed runtime/proof exports and kept typed loops are not yet
integrated. Checked persistent join helpers currently cover a first binary join
followed by straight-line overwrites/calls, with an independently generated
old-proof-capture control. The independent typed loop model is separate work;
this increment does not enable typed loop source or core acceptance. P3–P9 and
the parent reconciliation task remain open. Comparison agreement and marker
validation are not a proof of source-to-core preservation.

Performance for this increment is recorded in perf/generic-proof-scopes.json
and perf/log.jsonl with exact frozen binaries and sources. The unchanged
20-copy package costs +25.39% elaboration instructions versus P1 (392,719,784
versus 313,204,108), improved from the initial +109.84% checkpoint. Sparse/dense
32-call proof sequences cost +20.53%/+7.38%; newest-first visible-fact search
removes the initial dense regression of about 9.7 times P1. Small-core checking
costs +1.73%. All rejected-input counts remain explicit; P1 rejects the new
nested-scope source. Root-only scope omission avoids redundant source admission
for eligible functions, but nontrivial legacy scopes still require the source
policy pass before transformed backend admission. These costs remain visible
under compile-time-change; no whole-build or runtime speed claim is made.

### 2026-12-04, P2 continuing proof statements implemented

A continuing binary join now establishes one source context before subsequent
statements, including when the first later action is a runtime call. Shared
proof bindings, explicit prove/unfold/rewrite operations, nested lexical blocks,
scalar overwrites and calls extend that context. Old captures and explicitly
exported proofs retain their original versions. The frontend proves each
source statement once and transports its checked certificate to every actual
predecessor; unused statements remain checked lets. Private branch guarantees
are not promoted, even when both arms happen to establish the same proposition.

Generated conditional equations are separate from source rewrites. Search first
tries exact source directives in their declared order, then checked compiler
equations as a fallback. This fixes an exported generic unfold proof whose
captured argument otherwise changed before its exact source rewrite matched.
Conditional proof search also proves both bounds of a scalar maximum after the
join; swapping the selection to minimum rejects at the intended proof boundary.

Validation: the full Rust workspace passes (140 logical tests and 15 generic
execution tests), with formatting and workspace clippy clean. A focused rerun
also passes the separate adversarial tests: nine source variants and corruption
of unused proof checks retained in both predecessor certificates. The new
source fixture reaches checked core and returns 42 through sanitized C,
Cranelift and LLVM under both dictionaries and specialization. Repository checks
remain 547 rules, 362 examples and 104 issues, zero errors and two existing
warnings. The typed-control comparison also passes 5,009 requests and 2,959 exact
contexts with zero disagreements. The core/model join helpers were already
independently checked in the preceding increment; this change integrates their persistent straight-line
continuation into source replay. It does not claim source preservation.

Paired frozen-binary measurements are in perf/generic-proof-continuations.json;
standard small-core runs are appended to perf/log.jsonl. Existing sparse/dense
32-call elaboration costs 43,432,415/282,286,380 instructions versus
43,440,885/282,305,339 at d9d406d (both changes below 0.03%). New generic-join and
shared-maximum examples cost 100,980,791 and 385,228,113 instructions. The prior
binary rejects them, so its lower cost is not equivalent checking work. Wall
samples are retained and noisy; generated programs carry no proof state.

P2 still excludes subsequent forks, mixed runtime/proof exports and integrated
kept typed loops. Existing signed runtime logical-model support and assignment
that discards an old generic Copy value remain gaps for the following model and
ownership tasks; fixtures annotate numeric types and do not claim those paths
work. P3–P9 and the parent task remain open. No decided litmus outcome changed.

### 2026-12-04, P2 subsequent and nested branches implemented

Source proof replay now preserves its checked context through later and nested
Boolean branches, short-circuit conditions and early returns. Each shared source
statement is checked once, then transported to every actual predecessor. Exact
predecessor telescope/domain equality is checked before composing substitutions;
missing, duplicated, wrong-guard and forged-domain transports reject. Actual
control guards retain only their required generated comparison/join dependencies.
Private call guarantees and unrelated equations still expire at block exits.
Original fact vocabulary remains available alongside checked Boolean guard
normalization, preserving conjunction projections over old captures.

The full Rust workspace passes before the final proof-search optimization; after
that optimization all 142 logical tests and both separate adversarial suites
pass, as do workspace clippy and formatting. The 16-test generic execution suite
passes with the lazy search change. The final narrower Boolean-only search
passes the source fixtures and actual-kernel rechecking; the generic nested-join
fixture returns 42 through sanitized C, Cranelift and LLVM in both profiles.
Independent review covers 13 additional branch/control/private-fact cases. Rust
and Lean mutations removing predecessor-domain equality or retained control
dependencies fail their regressions; the checks are restored.

Independent checks: 5,009 typed-control requests / 2,959 exact accepted contexts;
4,004 lexical-scope requests / 2,004 accepted; 6,417 actual-kernel terms / 2,153
Rust-accepted terms rechecked by Lean, all with zero disagreements. The final
Boolean-only search reruns 417 kernel terms / 265 accepted and four source-scope
requests / two accepted, also with zero disagreements. Whole source-produced
generic join programs are admitted by Lean before their ordinary main overlays;
forged certificates reject. The typed-control randomized comparison does not
exercise composed later-fork helpers: separate Rust/Lean helper tests, emitted
certificate rechecking and whole-program admission cover those additions. None
of these checks is a source-to-core preservation theorem. Core comparison also
passes 372 fixtures, 20,000 random programs, six 1,000-case certificate generators
and 20,000 search questions. Repository checks remain 547 rules, 362 examples,
104 issues, zero errors and two existing warnings. No decided verdict changes.

Paired instruction measurements against 3bf8f5f are in
perf/generic-proof-forks.json, including exact sources, frozen hashes and all
intermediate results. Existing sparse/dense sequences change by -0.01%/+0.02%.
Generic-join elaboration changes from 100,975,520 to 104,347,600 instructions
(+3.34%); shared-maximum changes from 385,250,601 to 466,197,088 (+21.01%), down
from the initial 539,788,751 and an unsuccessful 681,111,691 search experiment.
New nested-branch and surviving-guard cases cost 466,484,045 and 832,811,314
instructions; the baseline rejects them, so there is no equivalent-work ratio.
Standard small-core records are also retained. The remaining compile cost stays
explicit under compile-time-change; no full-build or runtime speed claim.

P2 remains open for mixed runtime/proof exports and integrated kept typed loops.
The independent loop model is separate unpublished work; this increment grants
no loop acceptance. P3–P9 and the parent task remain open.

### 2026-12-04, owner settles unused logical default recursion

The owner chose declaration-level rejection for non-decreasing logical defaults,
including unused templates. The decision record is closed; P7 remains open for
implementation and validation, including ordinary structural/measure decreases
and the separate cyclic implementation-witness check. Earlier log entries about
the pending question are historical.

### 2026-12-04, P2 checked core loop obligations implemented

Actual scalar/generic core loops now derive checked invariant entry, body,
backedge, break and return obligations. The invariant is a Church-encoded
existential witnessed by ordinary proof terms; no assumed invariant, arbitrary
generic inhabitant or runtime proof state is added. Read-only captures retain
identity. Exact carried-place analysis accounts for writes, moves, disposal,
ended places, nested labels and unreachable suffixes. Kept proof templates
check at current captures; earlier facts remain about earlier values.

Both ordinary core checkers select this obligation for actual loops while
retaining runtime ownership/type checks and admission of every callee
certificate. Handwritten Boolean and arbitrary-generic loop certificates pass
whole-program admission. Changing an actual exit invalidates its certificate,
and an invalid unused callee still rejects. Wire tests use a lawful move through
a temporary before restoration, and separately reject a forged exit. The
optional obligation adapter does not itself authorize caller-supplied callee
signatures or replace whole-program admission.

The independent Lean model additionally supplies exact trace, source-kept and
shared-exit helpers. Fresh adversarial review found and fixed an advancement
path that could retain iteration/arm-private source facts at a shared exit.
Ordinary source advancement now checks ancestry, forward order and actual guard
origin; leaving a loop/arm requires shared-continuation machinery. Mutations
exercise those restrictions, frozen captures and kept updates. Rust mutations
that omit moved-place effects or retain stale contents across disposal/write
fail their targeted tests; restoration passes.

Validation: full Rust workspace including all 142 logical tests and 16 generic
execution tests, formatting and workspace clippy pass. Focused Lean loop, carry,
trace, source, exit and wire suites pass, as does the full Lean litmus/random
suite. The loop matrix compares 1,200 requests with 900 exact accepted
obligations and no disagreements. Actual-kernel comparison retains 6,417 terms,
2,153 Rust-accepted terms rechecked by Lean and no disagreements. Core comparison
retains 372 fixtures, 20,000 random programs, six 1,000-case certificate
generators and 20,000 search questions, with no disagreements. Repository checks
retain 547 rules, 362 examples, 104 issues, zero errors and two existing warnings.
CI now includes the loop model suites and obligation comparison.

Performance against frozen 89ec457 binaries is in
perf/generic-proof-loop-core.json and perf/log.jsonl. All six existing source
elaboration workloads change by less than 0.05% in instruction count; small-core
checking changes from 13,725,497 to 13,725,875 instructions (+0.0028%). Sources,
hashes, raw wall samples and stage reports are retained. These measure existing
checking work, not new source-loop compilation or generated runtime speed.

P2 remains open. Automatic Rust trace/source-loop traversal, explicit kept
assignments, full break enumeration/shared exits and mixed runtime/proof exports
are not integrated. The core/model fragment also rejects carried values that
are unavailable at entry or a jump, projected/mutable/resource effects and
linear logical loop values. The broader ownership work must address those
representation gaps; no accepted source outcome is weakened. Handwritten core
acceptance and differential agreement do not establish source-loop support or
source-to-core preservation. P3–P9 and the parent task remain open.


### 2026-12-03, P2 explicit kept-proof source assignments

An initialized mutable proof binding with an explicit template now checks each
assignment against that template at the current runtime place versions. An
update replaces the existing binding, so an assignment in a nested block is
available afterward. Previously copied proofs retain their old captures;
shadowing either a proof name or a runtime place does not retarget the original
declaration. Even an unused invalid assignment rejects. This implements the
already modeled kept-assignment rule for straight-line source, including a
shared straight-line segment after a continuing branch.

The new generic kept-proof fixture passes checked core and executes through
sanitized C, Cranelift and LLVM in both profiles. It also enters the actual
Lean kernel and whole-program source-scope comparisons. Focused source tests
cover nested updates, shadowing, stale copies and invalid templates. Mutations
that reuse the old proof type or append a temporary inner binding instead of
replacing the outer binding fail their targeted tests; the originals are
restored. Full Rust workspace (145 logical tests and 17 generic execution tests),
formatting and workspace clippy pass. The actual-kernel run checks 9,425 terms,
rechecks 3,110 Rust-accepted terms in Lean and reports no disagreements. The
source-scope run checks 4,006 requests with 2,005 accepted and no disagreements.
Repository checks retain 547 rules, 362 examples, 104 issues, zero errors and
two existing warnings.

Paired frozen-binary measurements against 6160188 are retained in
perf/generic-kept-proofs.json. All six existing elaboration inputs remain within
0.1% in instruction count. The new generic kept case rejects at baseline, so
its shorter rejection time is not equivalent checking work. Small-core checking
changes from 13,725,875 to 13,725,515 instructions (-0.0026%); both standard
records are in perf/log.jsonl. These measure compiler work, not runtime speed.

P2 remains open: assignments across a later branch join, source-loop traversal,
kept loop heads/backedges, complete shared exits and mixed runtime/proof exports
still need integration. This increment does not claim those cases, projected
or resource templates, or general erased-value assignments. The full task and
parent reconciliation remain open.


### 2026-12-03, P2 checked named proof joins

Named proofs now cross continuing, nested and repeated Boolean branches using
one shared source proposition and checked witness transport from every actual
predecessor. Assignments retain the declaration's lexical owner. At a join the
frontend restores the transported value, rather than the saved pre-branch
value. Explicit old copies keep their original captures; a later overwrite
does not retarget them or the joined proof. A predecessor-private fact is not
reproved or promoted to supply a missing named argument.

The independent Lean model was extended first, with named-proposition image
abstraction and checked replacement helpers. Rust implements the same boundary.
Tests cover updates on both arms, an unchanged arm, an early-returning arm,
nested/repeated joins, old copies, invalid updates and malformed/missing edge
witnesses. The generic execution fixture deliberately uses an opaque predicate
from call guarantees: named updates carry the checked evidence through the
joins. Both profiles execute through sanitized C, Cranelift and LLVM. Actual
Lean admission and forged-certificate rejection include this whole program.

Mutations that remove named image recovery, lose the original lexical owner,
skip replacement proof checking or restore the old pre-branch binding fail
their targeted Lean/Rust tests. The originals are restored. Full workspace tests
pass before the final proof-search optimization; after it, all 148 logical
tests, all 18 generic execution tests, formatting and workspace clippy pass.
Full Lean litmus/random tests and the focused join suite pass. Core comparison
retains 372 fixtures, 20,000 random programs, six 1,000-case certificate suites
and 20,000 search questions with zero disagreements. Actual-kernel comparison
checks 6,436 terms, including 2,165 Rust-accepted terms rechecked by Lean, with
zero disagreements. Source-scope comparison checks 4,008 requests with 2,006
accepted; control comparison checks 12,509 requests and 7,390 exact accepted
contexts, both with zero disagreements. The randomized control adapter still
omits later forks and named joins; fixed independent model tests and actual
emitted certificates cover these additions. No preservation theorem is claimed.

perf/generic-kept-joins.json retains the initial and final frozen binaries,
sources, hashes and all raw samples. Filtering named evidence already present
in the local-value search removes duplicate normalization: the shared-maximum
increase falls from 10.43% to 0.73% versus 58cdfa6. Existing inputs range from
-0.26% to +1.35% in elaboration instructions. The new opaque kept-join program
rejects at baseline, so its shorter rejection time is not equivalent work.
Paired small-core records change from 13,725,503 to 13,723,843 instructions
(-0.0121%). These remain compiler measurements, not runtime speed guarantees.

P2 remains open. Named propositions currently need a common image in the
joined runtime telescope; differing historical captures with no such image
still need a representation. Source-loop traversal, loop kept templates,
complete shared exits, mixed runtime/proof exports and the broader ownership
representations remain unfinished. P3–P9 and the parent task remain open.


### 2026-12-03, P2 actual Rust loop traces

Rust now derives optional source-boundary metadata from the actual typed loop
body: complete binder contexts, current local models, frozen entry inputs,
loop head signatures and every labeled continue/break. Its erased obligation
must exactly equal ordinary loop checking. The API rejects duplicate, absent
and unreachable boundary requests. It retains read-only generic values without
freshening them and follows actual nested jump targets. No source event grants
a premise, and this metadata is not a substitute for whole-program admission.

The existing independent Lean trace model now participates in exact differential
comparison. The matrix adds generic calls and primitive-comparison/Boolean-case
paths to scalar, unit, generic, moved/unavailable and nested-loop cases. It checks
1,232 requests with 968 accepted exact obligations and trace reports and zero
disagreements. Static source shape determines the compared boundary set; Lean's
additional internal sequence nodes are excluded, and equivalent empty/singleton
block boundaries are canonicalized. Filtering never uses the points Rust
happens to emit. Both valid and invalid requests remain counted.

Four Rust loop tests and the independent focused Lean trace suite pass. Mutations
that replace jump values with frozen inputs, change the actual target path or
ignore duplicate requests fail the targeted test; the original checks are
restored. Full Rust workspace, including 148 logical and 18 generic execution
tests, workspace clippy and formatting pass. Core comparison retains 372
fixtures, 20,000 random programs, six 1,000-case certificate suites and 20,000
search questions with zero disagreements. Full Lean litmus/random tests pass.
The unchanged control adapter checks 5,009 requests with 2,959 exact accepted
contexts and zero disagreements. Repository checks retain 547 rules, 362
examples, 104 issues, zero errors and two existing warnings at this checkpoint.

perf/generic-proof-loop-trace.json retains paired frozen binaries against
22ee6d0, eight identical source inputs and raw samples. Existing elaboration
instruction counts remain within 0.1%; small-core checking changes from
13,723,831 to 13,725,789 instructions (+0.0143%). Automatic source-loop replay
is not enabled, so these measure regression overhead on existing programs,
not tracing throughput, source-loop compilation or generated runtime speed.

P2 still needs Rust source-context/invariant specialization and shared-exit
transport, their frontend traversal, kept capture representation across general
joins, mixed exports and the previously recorded ownership representations.
The complete task and parent reconciliation stay open. Main advanced with four
integer-operation/runtime-benchmark commits during validation; the branch will
be rebased while retaining that independent work.

### 2026-12-03, integration with the integer implementation

Rebased the eleven completion commits onto main c20969b, preserving the new
full-width integer operations and both branches' append-only records. The loop
trace increment remains separately reviewable. Two generated core snapshots now
reflect both the operand-capture order and proof-return lowering. The existing
signed-remainder rejection reaches P0312 at its actual straight-line return;
a rendered diagnostic test covers that location. No decided example changed.

On this integration tree, all 616 core fixtures, 20,000 random programs, six
1,000-case certificate generators and 20,000 search questions agree. Loop
comparison checks 1,232 requests / 968 exact accepted obligations and traces;
actual-kernel comparison checks 6,436 terms / 2,165 accepted; source-scope
comparison checks 8,008 requests / 4,004 accepted. All have zero disagreements.
The full Lean suite passes. An initial comparison accidentally used the old
unrebuilt debug executable and disagreed on the new integer primitives; the
reported results use the freshly rebuilt, frozen release executable.

`perf/generic-proof-integer-rebase.json` records eight unchanged source inputs
before and after this rebase. Elaboration instructions decrease 0.63%–4.45%;
small-core checking increases from 13,725,789 to 13,853,283 (+0.93%). These
measure the integration including upstream integer changes, not a new proof
feature or generated runtime performance. The diagnostic-only correction came
after this frozen measurement. Further main changes and source loop replay
remain separate work; P2–P9 are still open.

The combined c20969b integration also passes the full Rust workspace,
workspace clippy and formatting. Repository checks report 547 rules, 362 examples,
105 issues, zero errors and two existing warnings; pr-check reports 140 changed
files, zero errors and zero expectation changes. The inherited numeric fixture
is now recorded as reporting its expected error on the expected line.

### 2026-12-03, P2 checked Rust loop source and exit helpers

Ported the existing independent Lean loop-source/exit model into Rust helpers.
They specialize the exact actual invariant binder across dependent domains,
models/evidence, current locals and frozen entry inputs. Explicit kept templates
recover only selected declared names at the head. Assignment checks current
captures while preserving the original lexical owner; a continue passes the
stored named proofs, without silently searching for missing source updates.
A shared source exit checks once under fresh values and explicit kept evidence,
then transports into each supplied real break context. Source traversal remains
responsible for enumerating every break and assembling the complete certificate.

Nine Rust loop tests pass, including a template mixing a changed flag with
a read-only generic capture. Generic identity/break and identity/continue helpers
reconstruct certificates admitted by ordinary whole-program checking; the Lean
source helper test now also uses a lawful runtime temporary and checks full
ownership/callee admission. Focused Lean source/exit suites pass. Dependent
family arguments retain their own binder identity when outer captures shift.
Mutation controls fail when assignment checking, loop-exit separation, completed
conditional separation or shared-source proof checking is removed. All guards
are restored. This is fixed helper coverage, not randomized source-event replay
or automatic typed source-loop support.

Rebased the published branch again onto main 9cd0248, retaining 128-bit integer
support. The full Lean suite, all 128-bit core fixture/random comparisons,
1,232 loop trace requests and 6,436 actual-kernel requests pass on that rebase.
Repository checks report 547 rules, 362 examples, 106 issues, zero errors and
two existing warnings. P2–P9 remain open; no semantic decision was changed.

The full Rust workspace passes on the 128-bit rebase with these helpers,
including the existing generic execution matrix and inherited portable-int128
runtime tests. Final focused loop tests (nine), workspace clippy and formatting
also pass. The additional read-only-capture and dependent-family mutations fail
as intended, and their original checks are restored. Repository checks remain
at zero errors and two pre-existing warnings.

`perf/generic-proof-loop-source.json` compares frozen 4ffc085 with the helper
increment on the same machine: eight existing source workloads range from
-0.15% to +0.002% elaboration instructions. Small-core checking changes from
13,846,777 to 13,857,577 (+0.078%). Automatic source-loop traversal is still
not enabled, so these are existing-path regression measurements, not helper
throughput or typed source-loop runtime measurements.

### 2026-12-03, P2 historical named captures and loop recipes

Named proofs now survive joins even when every branch overwrites the runtime
place which supplied the proof's older value. The Lean model was extended first;
Rust recovers explicit erased arguments for missing historical values, with
dependent models before their values and shared images for repeated occurrences.
The stored witness is checked on every incoming path. Current runtime places
are never retargeted. Known constants and the proposition's structure remain
available, so an independent consequence of the old proof can still be used.
Anonymous branch facts retain their lexical lifetime.

A generic source fixture updates a conjunction proof on each arm, overwrites
its flag capture before the join, and uses its other component afterward. It
repeats the join with a different version, so an initial fact cannot supply the
later goal. Both profiles execute through sanitized C, Cranelift and LLVM.
Omitting the explicit proof updates or claiming the old proof describes the
new flag rejects. Fixed Rust/Lean tests cover mixed literal/variable captures,
dependent models, nested logical binders and missing/forged named witnesses.
The explicit snapshot-family transport helper in Lean also checks lexical
ownership and all capture arguments; its loop-exit frontend use remains pending.

The optional loop trace now retains a structured certificate recipe over the
same actual points. Erasure checks exact loop-head and jump-continuation goals
against the ordinary obligation. Tests detect a missing head premise, a forged
standalone break continuation and extra terminal goals. This prepares automatic
source assembly; it does not yet enable typed source loops.

All 149 logical tests, 19 generic execution tests and the full Rust workspace
pass. Formatting and workspace clippy pass. The full Lean litmus/random suite
and focused join/capture suites pass. Mutation controls detect missing capture
recovery, incorrect dependent-model shifting and an unchecked break continuation;
all originals are restored. Recovery diagnoses repeated model dependencies
rather than looping on malformed internal capture metadata.

P2 remains open for automatic source-loop traversal, complete shared exits,
mixed runtime/proof exports and the broader model/ownership representations.
Historical recovery currently follows matching proposition structure and
context values or scalar literals; differing compound-expression captures with
no shared image still require extension. P3–P9 and the parent reconciliation
remain open. No decided litmus program or outcome changed and no new trust or
runtime proof storage was introduced.

Loop comparison checks 1,232 requests and 968 exact accepted obligations/traces,
with zero disagreements. Actual-kernel comparison includes the new source
fixture: 3,447 terms, 1,230 Rust-accepted terms rechecked by Lean, zero
disagreements. Source-scope comparison checks 8,010 requests with 4,005 accepted
and zero disagreements. These additions use fixed independent model tests and
actual emitted certificates; randomized control-event comparison still omits
named-capture recovery and later forks. No preservation theorem is claimed.
Repository checks retain 547 rules, 362 examples, 106 issues, zero errors and
two existing warnings.

`perf/generic-proof-historical.json` retains paired frozen binaries against
baa0e03, exact sources, hashes and raw measurements. The eight previously
accepted inputs change by +0.016% to +0.156% in elaboration instructions.
Small-core checking changes from 13,857,577 to 13,871,821 (+0.103%). The new
historical fixture rejects at baseline; its shorter rejection time is not
presented as equivalent checking work or a speed regression. Generated runtime
performance and automatic source-loop throughput are not measured here.

### P2 source loop certificate integration

Automatic typed source traversal now connects the actual core trace to checked
shared loop heads, backedges and exits. It selects outer mutable proof bindings
assigned by the loop, re-reads their explicit templates over current carried
places, and uses their stored witnesses on entry and every backedge. No private
callee fact silently replaces an omitted named update. Named proofs at a shared
exit may retain historical captures while current runtime places receive fresh
logical values. Complete source certificates reconstruct the original ordinary
core loop obligation; no runtime proof state or new trust was added.

Focused source cases cover nested and sequential loops, loops after branch
joins, multiple breaks/continues, `while`, historical proofs after a break-time
write, and early returns with both Copy and potentially linear generic inputs.
The source execution fixture takes both a direct break and a real backedge,
then runs generic identity through dictionary and specialized calls. Missing
updates, stale assignments, unrelated post-loop facts and false current-value
claims reject. Missing backedge evidence has a P0312 diagnostic naming the
stored binding, its template and the required explicit update.

Two integration defects were found and fixed. Projected template lambdas are
beta-reduced to their source proposition shape without opening source bodies;
each projected witness is rechecked. Loop effect summaries now retain writes
by exit kind, excluding returning paths from later loop states while preserving
writes through continuing breaks and earlier nested iterations. This keeps
cleanup inserted at a return from changing the already checked loop signature.
The independent Lean model tests these distinctions before the Rust port.
Straight-line loop-obligation and trace traversal no longer allocate one host
stack frame per statement; the expanded source tests pass with the normal test
thread stack instead of requiring RUST_MIN_STACK.

P2 remains open. Mixed runtime/proof exports, differing compound historical
captures, and exporting the condition negation after a typed `while` with only
condition-false exits still need work. Projected/mutable/resource effects,
unavailable carried values, aggregate/indexed logical models and linear logical
loop values remain separate named gaps. P3–P9 and the parent task remain open.
The random loop adapter compares actual obligations and trace metadata; it does
not serialize the new shared-head/exit source transitions. Fixed independent
Lean tests and source-produced certificates checked by the actual kernels cover
those transitions; no source-to-core preservation theorem is claimed.

The full Rust workspace passes, including 153 logical tests and 20 generic
execution tests. The expanded loop fixture was then rerun through all affected
source tests and sanitized C, Cranelift and LLVM O0/O3 in both profiles; it
executes direct breaks, a real backedge, generic early returns and nested/zero-
iteration while loops. Formatting and workspace clippy pass. Full Lean
litmus/random testing and the independent head/exit/effect suites pass. Four
mutation controls detect weakened Rust/Lean return-effect analysis, replacing
stored backedge witnesses with ambient search, and omitted template beta
reduction; the original checks are restored and their tests pass.

Core comparison checks 654 litmus programs, 20,000 random programs, six 1,000-
case certificate generators and 20,000 search questions with zero disagreements.
Loop comparison checks 1,200 requests and 944 exact accepted obligations/traces;
actual-kernel comparison checks 3,467 terms with 1,243 accepted terms rechecked
by Lean; source-scope comparison checks 8,012 requests with 4,006 accepted. All
report zero disagreements. Repository checking reports 547 rules, 362 examples,
106 issues, zero errors and the two existing warnings.

`perf/generic-proof-source-loops.json` retains paired frozen binaries against
1549b17, exact sources, hashes and raw measurements. Nine existing accepted
inputs change -0.035% to +0.121% in elaboration instructions; small-core checking
changes from 13,871,821 to 13,858,669 (-0.095%). The expanded loop input executes
436,380,941 elaboration instructions; the baseline rejects it, so its shorter
rejection time is not equivalent work. These measurements precede the subsequent
main array/text/character integration and do not measure generated runtime speed.


### 2026-12-04, source loops integrated with array/text/character main

Rebased the completion commits onto main 98f26b2. Conflict resolution preserves
text literal statics alongside proof/source-scope metadata, source-declaration
accessors, array/character proof diagnostics and all append-only performance
records. The independent plan/loop adapters now serialize the new char/str/byte
constructors exhaustively; this does not add their logical models to the proof
fragment or claim previously omitted source comparisons.

The full Rust workspace, formatting and clippy pass on the combined tree,
including new array/text/character tests and all 20 generic execution tests.
The full Lean suite passes (665 litmus programs, 20,000 random programs and six
1,000-case generated certificate families). Core comparison has zero
disagreements over 665 litmus programs, 20,000 random programs, six 1,000-case
families and 20,000 search questions. Actual-kernel comparison checks 6,467 terms
with 2,185 accepted terms rechecked; loop comparison checks 1,200 requests/944
exact traces; source-scope comparison checks 4,012 requests/2,008 accepted. All
report zero disagreements. Focused independent head/exit tests execute and pass.
Repository checking reports 547 rules, 362 examples and 108 issues, zero errors
and two existing warnings. No decided expectation changed.

`perf/generic-proof-source-loops-rebase.json` compares frozen binaries before
and after the integration on the same ten accepted source workloads. Elaboration
instructions range from -0.061% to +0.048%; the loop fixture changes -0.037%.
Small-core checking changes from 13,858,669 to 13,899,171 (+0.292%). These include
upstream implementation costs, retain raw samples and hashes, and do not measure
generated runtime speed. P2 and P3–P9 remain open.


### 2026-12-04, P2 checked while-condition exits

Typed source loops now export the failed condition over current exit values for
represented Boolean tests, negation, equality/inequality and all four natural
order comparisons. The witness is captured before lexical cleanup, abstracted
into the shared exit and checked on every continuing predecessor. An explicit
break belonging to the while suppresses export even if its path happens to set
the condition false. Nested-loop breaks do not suppress the outer condition;
early returns do not contribute a continuing exit. The fact ends with the
enclosing source block and cannot describe a later mutation. Internal source
fact identities use the loop-exit event's distinct identifier.

The independent Lean helper tests current captures, lexical ownership, every-
exit witnesses, omitted predecessors, private values and nonpropositions.
Rust source tests cover the accepted/rejected boundary, and a seven-loop generic
fixture executes zero and nonzero iterations across C, Cranelift and LLVM in
both profiles. All 156 logical tests and 31 core unit tests pass; the 21-test
generic execution suite passed before the final fixture expansion, which was
then rerun through every profile/backend. Formatting and workspace clippy pass.
Mutation tests detect removed explicit-break suppression, an incorrect outer
lexical owner in Rust and Lean, and skipping one Lean predecessor's witness.
Original checks are restored and the focused model/source tests pass.

Actual-kernel comparison checks 6,475 terms with 2,190 accepted terms rechecked
by Lean; source-scope comparison checks 4,014 requests with 2,009 accepted. Both
report zero disagreements. Repository checks retain 547 rules, 362 examples,
108 issues, zero errors and two existing warnings. Fixed independent model
tests supplement the actual emitted certificates; the random loop adapter does
not serialize condition export, and no preservation theorem is claimed.

`perf/generic-proof-while-conditions.json` retains frozen b172df6/head binaries,
exact sources and raw measurements. Nine existing non-loop workloads range
from -0.127% to +0.142% elaboration instructions. The earlier source-loop fixture
changes +0.366%; small-core checking changes from 13,899,171 to 13,898,205
(-0.007%). The new seven-loop fixture executes 45,705,291,526 elaboration
instructions and takes approximately seven seconds in the optimized compiler.
It rejects at baseline; its baseline rejection is not comparable work. Removing
its proof statements also accepts on the baseline and takes about six seconds
in one exploratory sample, identifying substantial pre-existing cost. Profiling
points to repeated loop-context checking/copying and proof-kernel hashing;
optimization continues in this PR. No runtime overhead is introduced.

P2 remains open for mixed runtime/proof exports, compound historical captures
and unrepresented/effectful condition expressions. P3–P9 remain open.


### 2026-12-04, validated proof-context performance

Open proof judgements now check directly under a fully validated dependent
context, instead of repeatedly allocating and interning equivalent outer
lambda/Pi trees. Every domain, including unused domains, and the claimed and
inferred types are checked. Context-sensitive kernel caches retain their exact
context keys; internal tables use the compiler's existing Fx hash with exact
key equality. Shared-value matching avoids cloning an expression just to shift
it by zero. Final source certificates still undergo ordinary closed checking.
No new trust, acceptance boundary or runtime state was introduced.

Independent Lean tests check equivalent closed judgements before the Rust
helper. Direct checks reject malformed unused domains, forward/escaped binders,
wrong value types and malformed claimed types. Mutation controls detect removing
domain validation or inferred/claimed equality; originals are restored. Kernel
comparison checks 6,481 terms, including 2,191 Rust-accepted terms rechecked by
Lean, with zero disagreements. Another 190 matching lambda/Pi prefixes also
compare direct context checking with the closed judgement.

All workspace unit/integration tests pass at the initial optimization checkpoint.
Its documentation run hit an artifact lookup error; a subsequent complete
workspace documentation run passes. On the final optimization, all 32 core unit,
156 logical and 21 generic execution tests pass. Formatting, workspace clippy,
the full Lean litmus/random suite and the independent context tests pass.
Core comparison covers 665 litmus programs, 20,000 random programs, six
1,000-case certificate families and 20,000 search questions with zero
disagreements. Loop comparison retains 1,200 requests/944 exact traces;
source-scope comparison retains 4,014 requests/2,009 accepted, both with zero
disagreements. Repository checks retain zero errors and two existing warnings.

`perf/generic-proof-contexts.json` compares eleven identical accepted source
workloads with frozen f858832 on the same machine. It reuses that artifact's
retained before samples, verifying exact source and frozen binary hashes.
Elaboration instruction counts decrease 37.6%–61.7%. The seven-loop stress case
falls from 45,705,291,526 to 20,245,613,778 instructions (-55.7%); its three-sample
median falls from 7,452 to 3,051 ms. Small-core checking changes from 13,898,205
to 13,908,424 instructions (+0.074%). These measure compiler work, not generated
runtime speed. P2 and P3–P9 remain open; mixed runtime/proof exports are next.


### 2026-12-04, P2 mixed runtime/proof block values

Proof-valued block initializers now execute represented runtime prefixes and
check their final proof at its actual source boundary. Nested block values and
explicit kept-proof assignment blocks use the same path. The returned named
proof is retained in its declaration's enclosing scope; anonymous facts and
rewrites remain inside the initializer. Discarded proof blocks export nothing.
Historical witnesses can refer to runtime locals that have left scope or to
values overwritten later. No runtime proof storage or new core trust is added.
Pure logical blocks retain their existing evaluator and logical local bindings;
the new runtime route is selected for calls, mutation, borrowing or control flow.

The existing independent Lean export model was executed before the frontend
change. Its new historical test checks that an exported call guarantee remains
valid after overwriting the place, but cannot be retargeted to the new value.
Source tests cover nested blocks, branch joins, early returns, represented loops,
explicit named updates and retained private captures. Missing/false proofs,
anonymous fact leakage, stale captures and hidden invalid prefix proofs reject.
Source markers distinguish an export from a statement but enforce one mapping
for its declaration. Mutations that assign the exported binding to the wrong
lexical owner or omit Lean exported-witness admission fail their regressions;
the original checks are restored.

The generic execution fixture composes nested exports and a kept-proof block
assignment through a real loop backedge, as well as a direct exit. A separate
runtime prefix changes the program's returned value. It executes with dictionaries
and specialization through sanitized C, Cranelift and LLVM. Full workspace tests
pass at the initial implementation checkpoint. After retaining pure logical
blocks, all 158 logical tests and 22 generic execution tests pass, as does
workspace clippy. The independent Lean export/historical tests pass. Actual-kernel
comparison checks 6,492 terms/2,198 Rust-accepted terms rechecked by Lean, plus
197 direct-context/closed-judgement pairs, with zero disagreements. Source-scope
comparison checks 4,016 requests/2,010 accepted with zero disagreements.

P2 remains open for compound historical captures and conditional proof values
whose branches themselves contain runtime code. Proof-valued alias tails without
a proof annotation or a recognized proof expression still need the P5 frontend
metadata work. Generic assignment to an already initialized Copy parameter type
currently rejects as non-plain; that remains P6 work rather than being hidden by
this fixture. Effectful condition expressions, broader models and ownership
representations retain their recorded gaps. P3–P9 and the parent task remain open.
The scope adapter rechecks source-produced programs, not preservation of source
export markers; no source-to-core preservation theorem is claimed.


`perf/generic-proof-exports.json` retains the final frozen binaries and twelve
inputs. Eleven previously accepted workloads change -0.215% to +0.099% in
elaboration instructions; the seven-loop stress case changes +0.001%.
Small-core checking changes from 13,908,424 to 13,895,229 instructions (-0.095%).
The new mixed-export fixture needs 226,072,320 elaboration instructions and has
a three-sample median of 41.9 ms. Baseline source checking rejects it (two
elaboration errors); it is not equivalent work. The benchmark's `accepted` flag
alone describes its remaining core, so the artifact also retains whole-source
exit codes and diagnostics. The initial checkpoint and its pure-block overhead
remain in `generic-proof-exports-initial.json`; the final route removes that
regression. No generated runtime speed claim is made. Repository checks retain
547 rules, 362 examples, 108 issues, zero errors and two existing warnings.


### 2026-12-04, P2 compound historical captures

Named joins now recover compound historical values when incoming expressions
have different shapes, such as a natural addition on one edge and a literal on
another. Common proposition/family structure stays visible; every missing value
and its dependent model become checked erased arguments. Current runtime places
retain their own values. Native Lean type inference admits all definitions and
encodes only the represented vocabulary; Rust independently infers the model.
Beta/let normalization of inferred types preserves known Bool models rather than
mistaking a recursor motive application for an unrelated abstract type. No trust
or runtime state is added. Different universe numerals reject without an
increasing universe-recovery chain.

Independent model/core tests cover Nat and Bool compounds, literals, dependent
models, under-binder captures, wrong models, forged witnesses, malformed unused
domains/definitions and stale-current-value rejection. The source conjunction
fixture reaches checked core and executes with both profiles through sanitized C,
Cranelift and LLVM; omitted explicit updates reject. That source form already
accepts on the preceding baseline. The new different-shape boundary is covered
by the independent helper tests, not claimed from this source fixture alone.
Mutation tests detect replacing an inferred Bool model with Nat and skipping an
invalid unused definition during native inference. The original checks are
restored. The new test exposed and now guards the inferred-type normalization
bug before publication.

Full Rust workspace tests (including docs), formatting and workspace clippy pass;
this includes 159 logical tests, 23 generic execution tests and 32 core unit tests.
The full Lean litmus/random suite and focused context/join/capture tests pass.
Core comparison covers 665 litmus, 20,000 random programs, six 1,000-case
certificate families and 20,000 search questions with zero disagreements.
Actual-kernel comparison checks 6,500 terms/2,203 accepted plus 203 direct-context
prefixes, loop comparison checks 1,200 requests/944 exact traces, and source-scope
comparison checks 4,018 requests/2,011 accepted; all report zero disagreements.
Repository checks retain 547 rules, 362 examples, 108 issues, zero errors and two
existing warnings. Fixed helper coverage supplements the adapters' recorded
omissions; no source-to-core preservation theorem is claimed.

`perf/generic-proof-compounds.json` retains twelve identical accepted sources,
frozen bf6c9f8/head binary hashes and same-machine raw measurements. Elaboration
instructions change -0.070% to +0.361%; the seven-loop stress case changes -0.005%.
The initial checkpoint before inferred-type normalization is retained separately.
These are compiler measurements, not generated runtime speed. P2 still needs
conditional runtime/proof values and further condition forms; P3–P9 and the
parent reconciliation task remain open.


### 2026-12-04, P2 conditional runtime/proof values

Proof-valued `if` expressions now lower the selected runtime arm and export its
checked result. They compose with nested blocks, else-if, runtime call conditions,
earlier joins, early returns and explicit kept-proof assignments inside loops.
New named values at a join are reconstructed from checked all-predecessor facts
in their recorded lexical owner; restoring the pre-fork environment alone lost
these newly declared values. Anonymous facts and rewrites remain lexical.

Every explicit proof result leaf is registered before lowering and must appear
exactly once at its actual source boundary, with the declared destination.
Coverage rejects missing, duplicated and misdirected exports even when the
proof is unused. A returning branch contributes no continuing result. No runtime
proof fields, counters, copying or additional core assumptions are introduced.
The independent Lean model composes runtime calls, explicit branch exports and
shared witness transport, and rejects missing/forged witnesses on either arm.

All 160 logical tests and 24 generic execution tests pass, as do formatting and
workspace clippy. The final expanded execution fixture also passes through
sanitized C, Cranelift and LLVM in both profiles; it covers a real loop backedge,
a direct loop exit, early return, nested conditional values and observable runtime
prefix mutation. Mutation tests detect omitted value-leaf coverage, a joined
binding assigned to the wrong lexical owner and unchecked branch witnesses.
Original checks are restored and the focused source, marker and independent
Lean control/join/conditional tests pass. Full workspace/core/Lean random checks
passed at preceding d8d6c9f; core kernel/model logic is unchanged in this increment.
Current actual-kernel comparison checks 6,511 terms/2,210 accepted plus 210
direct-context prefixes; source-scope comparison checks 4,020 requests/2,012
accepted. Both report zero disagreements. Repository checks retain zero errors
and two existing warnings. No preservation theorem is claimed.

`perf/generic-proof-conditional.json` retains twelve identical accepted workloads
and a thirteenth newly accepted source fixture. The existing workloads change
-0.124% to +0.475% elaboration instructions, including -0.006% on the seven-loop
stress case. The new fixture costs 465,230,079 instructions with a three-sample
elaboration median of 106.8 ms. Its baseline exits with errors; that rejection's
cost is not comparable checking work. Whole-source verdicts, exact sources,
frozen d8d6c9f/head hashes and raw samples are retained.

P2 continues with further condition-fact forms. Effectful Boolean call conditions
already compile in the represented path, but re-running such a call cannot name
its old result as a stable logical fact. P5 also needs to propagate divergence
from a let initializer: `fn f(c:bool)->u32 { let h:@True = if c { return 1; }
else { return 2; }; }` currently reports a missing return value. The conditional
lowerer handles the paths, but its positive test currently needs an unreachable
scalar tail to get through that independent frontend gap. Proof-valued alias
tails, broader models and ownership limitations retain their recorded tasks.
P2–P9 and the parent task remain open.


### 2026-12-04, P2 compound while-condition facts

Normal exits from short-circuit conjunctions/disjunctions now retain the checked
failure predicate, including negation, nesting and represented scalar comparisons.
For example, `while a && b` yields `a === false || b === false`; it does not yield
both failures or either chosen operand alone. Explicit breaks suppress the
condition export, source block exit removes it, and later mutations do not
retarget its captured values.

A primitive comparison evaluated on only one short-circuit path may lose its
conditional fact at an intermediate join. The frontend then proves only the
implicit exit predicate under each actual predecessor's visible core facts,
without user local proof bindings or rewrite directives. The existing checked
join helper admits the common proposition over current exit values with every
actual witness. It never reopens a user proof hole or exports arbitrary private
facts. Unrepresented/effectful calls have no logical expression to re-evaluate
and do not enter this path. Ordinary checked Or constructors now provide
left/right disjunction introduction in logical proof search.

The independent Lean loop-exit model checks distinct alternative witnesses,
wrong-arm substitution and the invalid claim that both operands failed. Source
tests cover pure Boolean/nested/negated and mixed unsigned comparison conditions,
lexical cleanup, stale captures and explicit breaks. A mutation of the failure
connective fails the positive regressions; originals are restored. All 162
logical tests and 25 generic execution tests pass, as do formatting and workspace
clippy. The new generic fixture executes through sanitized C, Cranelift and LLVM
in both profiles, covering zero/nonzero iterations and pre-loop named values.
The fixed independent Lean tests pass. Actual-kernel comparison checks 6,522
terms/2,217 accepted plus 219 direct-context prefixes; source-scope comparison
checks 4,022 requests/2,013 accepted. Both report zero disagreements. Repository
checks retain zero errors and two existing warnings. Core kernel/model logic is
unchanged; the full workspace/core/Lean random suites last passed at d8d6c9f.

`perf/generic-proof-compound-conditions.json` compares six representative accepted
workloads with frozen ae5ee84. Elaboration instructions change -0.153% to +0.042%;
small-core checking changes +0.0035%. The long seven-loop stress case was not
repeated because kernel context processing did not change. The new compound
fixture costs 770,460,553 instructions and 125.8 ms median; the baseline rejects
it, so its shorter run is not comparable checking work. Exact sources, whole-
source verdicts, frozen hashes and raw samples are retained.

The scope/control-flow path now covers the current scalar and abstract-generic
model vocabulary. Aggregate matching, broader logical values and projected or
resource effects still depend on P3/P6; proof-valued alias tails and the recorded
let-divergence gap remain P5. Further integration must keep these limits explicit.
P2 remains open across those dependencies while work moves to P3's model coverage;
P3–P9 and the parent reconciliation task remain open.


### 2026-12-04, P3 signed integer models

Signed fixed-width and target-width runtime integers now use unbounded Int
models in both checkers, logical trait evidence, elaboration, joins and loops.
Nonnegative literals use Int.ofNat and negative literals use Int.negSucc of
one less than their magnitude; arbitrary-precision magnitudes retain i128
extremes and do not bound the logical domain. Runtime range/type checks remain
separate. Different source integer types still select their own implementations
even when their logical models coincide. The fixed kernel vocabulary admits
Lean's actual Int datatype and its two constructors, with no axioms or new trust.

The independent Lean model adds 59 acceptance/rejection cases and 1,000 generated
cases for exact values, wrong signs/successors, invalid ranges, wrong models and
forged certificates. Rust agrees on all of them. All 27 positive core cases execute
through sanitized C, Cranelift and both LLVM optimization levels, in development
and release. The source fixture covers signed generic calls, logical trait
defaults, explicit unfolding, historical captures, joins, real loop backedges,
all signed widths and isize. Its distinct i8/i128 implementations retain their
identity and its final signed result is observed through the same matrix.
Mutating negative-value encoding in Rust admits false successor claims and
fails the regression; the independent Lean mutation also fails its model tests.
The original checks are restored.

Full Rust workspace tests including documentation pass, with 163 logical tests,
27 generic execution tests and 32 core unit tests; formatting and workspace
clippy pass. The full Lean suite passes all 724 litmus programs, 20,000 random
programs and seven 1,000-case certificate families. Core comparison includes
those cases and 20,000 search questions, with zero disagreements. Actual-kernel
comparison checks 6,582 terms/2,253 accepted plus 229 direct-context comparisons.
Plan comparison checks 2,003 requests/1,820 exact contexts; control comparison
checks 5,009/2,959; loop comparison checks 1,200/944 exact obligations/traces;
source-scope comparison checks 4,024/2,014 accepted. All report zero disagreements.
The adapters retain their documented unsupported cases and do not establish a
source-to-core preservation theorem. Repository checks report 547 rules,
362 examples, 108 issues, zero errors and two existing warnings.

`perf/generic-proof-signed-models.json` retains frozen d3ce4f8/head hashes,
exact sources, whole-source verdicts and raw same-machine measurements. Six
existing accepted workloads change -0.096% to +0.093% elaboration instructions;
small-core checking changes from 13,896,131 to 13,910,205 (+0.101%). The new
signed fixture costs 69,298,126 elaboration instructions and 11.3 ms median.
The baseline rejects that source, so its cheaper failure is not comparable work.
The seven-loop stress case was not repeated; these measure compiler costs,
not generated runtime speed.

P3 remains open for aggregate, associated and indexed models. Signed arithmetic,
order reasoning and general source Int literal/operator elaboration are also
not completed by this model bridge. P2's dependent gaps and P4–P9 remain open;
the parent reconciliation task is not closed.

### 2026-12-04, P3 nonrecursive structural models

Nonrecursive structs now have checked structural models through generic calls,
logical trait evidence, field projections, joins, retained loop proofs and both
compilation profiles. Models use ordinary dependent products of the actual
field models with a checked nominal marker; phantom model arguments remain in
the marker. Specialization retains the source constructor and model arguments
when it changes the physical declaration name. Invalid unused model arguments
reject too. Source/runtime declaration identity remains separate from model
equality, and no ghost identity storage or new kernel assumption is introduced.

The source fixture covers concrete Pair, Wrap<T>, nested Wrap<Wrap<u32>>,
ModelOf<Wrap<T>>, concrete logical implementation/default/helper evidence,
field-return guarantees, branch joins and a real backedge updating a retained
proof about a mutable Pair. All execute through sanitized C, Cranelift and LLVM
in development and release. Four positive aggregate core fixtures execute
through the same matrix; twenty negative fixtures reject. Source regressions
also reject stale field claims and private-field observations.

The independent model adds 24 litmus cases and 1,000 generated cases, including
changed fields, nominal origins, malformed model arguments and forged witnesses.
Differential comparison exposed an ordinary-program exporter omission of model
origins; both export paths now share the serializer and the adapter has a
round-trip regression. Rust and native Lean mutations that omit model-argument
Sort checking fail their rejection tests. A native mutation that erases nominal
identity also fails. Original checks are restored.

Full Rust workspace tests including docs pass: 166 logical tests, 29 generic
execution tests and 34 core unit tests. Formatting and workspace clippy pass.
The full Lean suite and core comparison cover 748 litmus programs, 20,000 random
programs and eight 1,000-case certificate families; core comparison additionally
checks 20,000 search questions. Actual-kernel comparison checks 6,608 terms,
2,270 accepted, plus 245 direct-context comparisons. Plan comparison checks
2,007 requests/1,821 exact contexts; control comparison 5,009/2,959; loop
comparison 1,207/951 exact obligations/traces; source-scope comparison
4,026/2,015 accepted. All report zero disagreements. Focused model, context,
loop, source-head/exit and adapter tests pass. Repository checks retain 547
rules, 362 examples, 108 issues, zero errors and two existing warnings.

P3 remains open for enums, associated/indexed/recursive models, custom Model
implementations and broader logical model values. Arbitrary logical parameters
of type ModelOf<Struct> still need source field-type metadata; this increment's
field observations use typed runtime captures. Logical struct fields remain
explicitly unsupported by source elaboration. A projected move conservatively
removes the whole parent from this proof slice; partial resource availability,
projected writes and holds remain P6. Comparison helpers now retain represented
struct declarations, but still reject their documented unsupported metadata.
Neither differential agreement nor source-certificate rechecking is a
source-to-core preservation theorem. P2 and P4–P9 retain their dependent work;
the completion and parent reconciliation tasks remain open.

`perf/generic-proof-aggregate-models.json` retains frozen 48ea41b/head hashes,
exact sources, verdicts and raw same-machine measurements. Seven existing
accepted workloads change -0.013% to +0.227% elaboration instructions;
small-core checking changes 13,910,205 to 13,910,638 (+0.0031%). The new aggregate
fixture costs 467,249,109 instructions and 60.8 ms median; the baseline rejects
it, so that cheaper failure is not comparable work. The larger 200-copy package
(72,400 files, distinct from the 20-copy gate) changes 6,575,103,787 to
6,646,413,802 instructions (+1.085%), with the same 74,801 expected errors.
Initial wall medians were 2.116/3.004 seconds; alternating repeats were
2.666/2.493 seconds. The noisy timings support no speedup claim. All samples
are retained, including the initially slower ones. The long seven-loop stress
case was not repeated. These measure compiler costs, not generated runtime
speed. PR guards report 290 changed files, zero errors and zero expectation
changes.

### 2026-12-04, P3 explicit structural model values

Logical parameters and local values of type ModelOf<Struct> now retain their
source receiver for field observations. The same metadata follows local/block
aliases, annotated closures, nested generic fields and named free-function
results, including a logical identity instantiated with ModelOf<Pair>. Generic
result substitution uses the callee's declaration and explicit arguments;
unbound callee tokens cannot accidentally name caller parameters. Metadata
retains no value or fact beyond a source scope, and does not authorize a
projection: the resulting term still checks against its actual model type.

Every field observation enforces the source declaration's visibility, including
aliases, nested fields and returned models. An observer's explicit unfolding
equation works with rewriting, congr and subst. The source fixture includes
abstract model fields under declared trait evidence and a nested observer used
to prove an actual runtime return guarantee. It executes through sanitized C,
Cranelift and LLVM, in development and release. Native Lean tests check explicit
observer functions, nested projections and wrong results before the frontend
extension. Removing visibility checks or selecting another same-typed field
makes the new Rust rejection tests fail; the original checks are restored.

Full Rust workspace tests including docs pass, with 169 logical tests and 30
generic execution tests. Formatting and workspace clippy pass. The final
expanded observer fixture also passes focused source and backend tests.
Actual-kernel comparison checks 6,619 terms/2,277 accepted plus 248 direct
contexts; source-scope comparison checks 4,028 requests/2,016 accepted. Both
report zero disagreements. Repository checks retain 547 rules, 362 examples,
108 issues, zero errors and two existing warnings. Core/model production logic
is unchanged from 1645103, where the full Lean and core randomized suites passed;
the additional fixed native observer tests pass. Source field metadata and
visibility still have no independent Lean source parser comparison. Certificate
rechecking is not a source-to-core preservation theorem.

P3 remains open for enum, associated/indexed/recursive/custom models and more
general logical values. Model-returning trait members and arbitrary higher-order
calls still need provenance beyond the represented named free-function path.
Aliases in type annotations retain P5's separate task. No claim of general
logical carrier, mutable resource or accessor support is added. P2 and P4–P9,
and both completion tasks, remain open.

`perf/generic-proof-model-observers.json` retains exact frozen binaries, sources,
verdicts and raw same-machine samples. The eight existing accepted workloads
change -0.066% to +0.018% elaboration instructions. The paired 20-copy package
(7,240 files) changes 427,591,648 to 428,140,666 instructions (+0.128%), with the
same 7,481 expected errors. Its wall medians are 254.7/163.0 ms; these noisy
timings do not establish a speedup. The new observer fixture costs 145,834,373
instructions and 28.8 ms median. The baseline rejects it, so its cheaper failure
does not check equivalent work. Core and long-loop context code are unchanged;
their benchmarks were not repeated. These measure compiler costs, not runtime
speed. The first attempt to prepare the package with hard links crossed a
filesystem boundary; ordinary file copies produced the complete paired corpus.

### 2026-12-04, P3 nonrecursive enum models and constructors

Enum models now retain tags, payload models, source declaration identity and
phantom model arguments through generic calls, logical trait defaults, retained
loop proofs, dictionary compilation and release specialization. The model uses
existing Boolean-dependent products, including an empty alternative in Type;
there is no new kernel primitive, assumption or runtime proof storage. Equal
payloads in differently named variants do not become equal enum values. Nested
struct/enum payloads and finite nested generic instantiations are represented.

The source fixture forwards, constructs and retains enum values through checked
generic contracts, then matches ordinary runtime values. It executes through
sanitized C, Cranelift and LLVM in both profiles. Four positive core fixtures
execute through the same matrix and twenty-eight negative fixtures reject.
Proof-bearing enum matches and logical match expressions remain separate work;
these execution tests do not claim their support.

Adversarial validation caught a missing whole-program admission trigger: unused
enum model metadata was skipped without a proof-bearing function. Both checkers
now validate it, including absent kernel environments and forbidden generic
template overrides. The independent JSON comparison also caught an omitted
generic-enum linearity field. Decoding and round-trip coverage preserve it.
Mutating distinct tags to coincide, or skipping enum model argument Sort checks,
makes Rust and native Lean rejection tests fail; all mutations are restored.

Full Rust workspace tests including docs, formatting and workspace clippy pass:
170 logical tests, 32 generic execution tests and 36 core unit tests. Full Lean
and core comparison pass with 780 fixtures, 20,000 random programs, nine
1,000-case certificate families and 20,000 search questions. Actual-kernel
comparison checks 6,636 terms/2,288 accepted plus 259 direct contexts. Plan
comparison checks 2,010 requests/1,822 exact contexts; loop comparison checks
1,211/955 exact obligations/traces; control comparison remains 5,009/2,959;
source-scope comparison checks 4,030/2,017 accepted. All report zero
disagreements. Focused native payload, phantom, declaration, core and adapter
tests pass. Repository checks retain 547 rules, 362 examples, 108 issues,
zero errors and two existing warnings. The adapters retain their documented
unsupported constructs; source-certificate rechecking is not a preservation
theorem. P2/P3 and P4–P9, and both completion tasks, remain open.

`perf/generic-proof-enum-models.json` records frozen 122f8f3/head binaries,
exact sources, whole-source verdicts and raw same-machine samples. Nine existing
accepted workloads change -0.035% to +0.145% elaboration instructions. Small-core
checking changes 13,909,624 to 13,911,859 (+0.016%). The paired 20-copy package
changes 428,096,507 to 428,149,862 (+0.012%), with the same 7,481 expected errors;
wall medians are 185.6/127.5 ms, with no speedup claim from noisy timings. The new
enum fixture costs 150,486,525 instructions and 23.1 ms median. Its baseline
rejects, so that cheaper failure does not check equivalent work. Long-loop
stress was not repeated. These are compiler costs, not runtime measurements.


### 2026-12-04, P3 proof-bearing enum matches

Typed certificates now cover exhaustive enum matches in non-loop functions.
Each actual arm binds its declaration's payload models and the equation that
the scrutinee selected that constructor. Declaration order determines the
obligation; original arm order still determines source paths. Terminal arms,
continuing matches, generic payloads and lawful non-Copy transfers are covered.
Explicit core end statements remove payload locals. Selected-variant control
facts survive nested blocks, while anonymous facts learned inside an arm do not
escape its lexical scope.

The source fixture reconstructs concrete Choice, generic Maybe<T> and linear
Split<T> values, continues after a match and returns the observed payload. It
executes through sanitized C, Cranelift and both LLVM optimization levels in
development and release. Six positive core cases execute through the same
matrix; forty-eight negative cases reject. The independent family also checks
1,000 generated cases. Rejection tests cover changed tags/payloads, incomplete
coverage, invalid arity, duplicate arms and forged certificates. Deliberately
changing the selected-variant premise to the wrong constructor makes both Rust
and native Lean tests falsely accept and fail; original checks are restored.

Full workspace tests including docs, formatting and clippy pass, with 174
logical tests, 34 generic execution tests and 36 core unit tests. The Lean suite
and core comparison cover 834 fixed programs, 20,000 random programs, ten
1,000-case certificate families and 20,000 search questions. Actual-kernel
comparison checks 6,650 terms/2,297 accepted plus 267 direct contexts. Plan
comparison checks 2,010 requests/1,822 exact contexts; loop comparison checks
1,211/955 exact obligations/traces; control comparison checks 5,012/2,962;
source-scope comparison checks 4,032 requests/2,018 accepted. All report zero
disagreements. Native telescope, exact optional-plan erasure,
payload cleanup and forged-guard tests pass. Repository checks retain 547 rules,
362 examples, 108 issues, zero errors and two existing warnings.

P2/P3 remain open for enum matches in loop-bearing typed functions and logical
match expressions. The loop adapter retains that rejection. The control
comparison includes terminal source enum arms; continuing matches instead have
focused integration and actual-certificate coverage. Bare aggregate equality
contracts can still enter the legacy proof path unless explicit proof syntax
selects the typed path; the linear fixture explicitly captures x === x before
moving x. Automatic routing remains P4 implementation work, not a new owner
question. Associated/indexed/recursive/custom models, remaining generic
interfaces, ownership and totality retain their tasks. The completion and parent
reconciliation tasks remain open. Differential agreement and certificate
rechecking are not a source-to-core preservation theorem.


`perf/generic-proof-enum-matches.json` retains frozen e1ae73b/head hashes,
exact sources, whole-source verdicts and raw same-machine samples. Ten existing
accepted workloads change -0.262% to +0.999% elaboration instructions. Small-core
checking changes 13,911,859 to 13,909,981 (-0.0135%). The paired 20-copy package
changes 428,145,187 to 427,928,385 (-0.0506%), with the same 7,481 expected errors.
The new match fixture costs 1,776,828,641 instructions and 195.6 ms median;
the baseline rejects it, so its cheaper failure is not equivalent checking work.
Long-loop stress was not repeated. These are compiler costs, not runtime speed.

### 2026-12-04, P2/P3 enum arm evidence in loop-bearing functions

Typed loop obligations and independent traces now quantify actual enum payload
models and selected-constructor equations. Explicit source arm entry validates
payload origins, models, scope and each predecessor substitution. Arms can
return, break or continue, and terminal matches can follow a loop. Effect
analysis includes arm writes and moves but carries only places present at loop
entry. Non-Copy payloads transfer without implicit cloning or runtime tracking.
Continuing shared-value enum joins in loop-bearing source remain the next
increment; this entry does not claim their support or logical match expressions.

The source fixture exercises real backedges, zero iterations, breaks, terminal
matches and distinct layouts, including a non-Copy struct payload. It executes
through sanitized C, Cranelift and both LLVM optimization levels in development
and release. Six positive core cases execute through the same matrix; forty-eight
invalid cases reject. The independent generated family contains 1,000 cases;
its arms all return, so it does not claim randomized backedge coverage.

Adversarial validation found that the initial negative-certificate builder
embedded part of the real obligation and concealed a weakened rule. Its full
claimed handler is now independent. Substituting the wrong selected-variant
premise makes Rust and native Lean rejection tests fail; omitting the explicit
arm-scope gate also fails both. Checks are restored. Exact comparison then found
an omitted match-entry point in Lean's optional trace; both ordinary obligations
agreed, but the trace returned too early. The trace now records that point and a
native regression requires it, including its pre-payload telescope.

Full Rust workspace tests including docs, formatting and clippy pass, with 176
logical tests, 36 generic execution tests and 38 core unit tests. The full Lean
suite and core comparison cover 888 fixed programs, 20,000 random programs,
eleven 1,000-case certificate families and 20,000 search questions. Plan
comparison checks 2,010 requests/1,822 exact contexts; loop comparison now checks
1,222/966 exact obligations and traces, including actual source enum matches;
control comparison checks 5,012/2,962. Actual-kernel comparison checks 6,673 terms,
2,312 accepted, and 284 direct contexts. All report zero disagreements. Focused
native loop, trace, source and arm-transport tests pass after the trace repair.
Repository checks retain 547 rules, 362 examples, 108 issues, zero errors and
two existing warnings. The completion and parent reconciliation tasks stay open;
differential agreement is not a source-to-core preservation theorem.

`perf/generic-proof-enum-loops.json` retains frozen 8e99e1b/head binary hashes,
exact sources, verdicts and raw same-machine samples. Eleven existing accepted
workloads change -0.030% to +0.084% elaboration instructions. Small-core checking
changes 13,909,981 to 13,902,806 (-0.052%). The paired 20-copy package changes
427,897,102 to 428,545,330 (+0.151%), with the same 7,481 expected errors; wall
medians are 228.3/142.0 ms, with no speedup claim from noisy timings. The new
loop fixture costs 4,494,748,474 instructions and 582.6 ms median. Its baseline
rejects, so that cheaper failure is not equivalent checking work. Long-loop
stress was not repeated. These measure compiler costs, not generated runtime.

Source-scope comparison also passes with 4,034 requests/2,019 accepted and zero
disagreements. It retains the documented frontend scope-map preservation gap.

### 2026-12-04, P2/P3 shared current values after enum matches

Continuing enum arms now supply checked current-value binders at their shared
source site, including loop-bearing functions. Each edge supplies its actual
value and model; no payload or inhabitant is invented for an unexecuted arm.
Constructor reconstruction can retain equality to the original scrutinee, with
a witness checked on every edge. Only actual constructor control evidence may
produce this implicit equation. Named source proofs use the existing checked
transport; callee facts and anonymous arm facts do not gain visibility.

The independent Lean join implementation precedes the Rust helper. Native and
Rust tests check reconstruction, changed tags and payloads, exact value images,
missing payload locals, duplicate predecessors and differing lexical scopes.
Permitting ordinary callee facts to supply implicit reconstruction evidence makes
both rejection regressions fail; the constructor-only checks are restored.
Explicit symmetry uses existing Eq elimination, with no new kernel constant or
trust. Source regressions also confirm that an arm's rewrite directive ends at
its block even when the enclosing expression is a return-match.

Source integration covers three-way joins, generic enum models, real non-Copy
payloads, arbitrary scalar results, return-match expressions and matches inside
and after loops. Logical match expressions, bare aggregate-contract routing,
associated/indexed/recursive/custom models and the other P4-P9 tasks remain
open. This change retains one shared source context rather than offering every
arm's private proof context to subsequent proof search. It adds no runtime proof
storage, cloning or ownership counter.

Validation for the enum-join increment: the full Rust workspace including docs,
formatting and clippy passes, with 178 logical tests, 37 generic execution tests
and 39 core unit tests. The source fixture executes through sanitized C,
Cranelift and both LLVM optimization levels in both profiles. Full Lean/core
comparison retains 888 fixtures, 20,000 generated programs, eleven 1,000-case
certificate families and 20,000 search questions, with zero disagreements.
Control comparison now checks 5,013 requests/2,963 exact contexts, including the
continuing enum join. Loop comparison checks 1,228/972 exact obligations/traces;
actual-kernel comparison checks 6,693 terms/2,325 accepted plus 296 direct
contexts; source-scope comparison checks 4,036/2,020 accepted. All report zero
disagreements. The shared-loop-exit native regression initially used stale
compiled dependencies; rebuilding its target restores its passing result.
Repository checks retain 547 rules, 362 examples and 108 issues, with zero
errors and the same two warnings. This is not a source-to-core preservation
proof; the source-parser/reference omissions remain documented.

`perf/generic-proof-enum-joins.json` retains the frozen 546cd58/head binaries,
exact sources, verdicts and raw same-machine measurements. Twelve existing
accepted workloads change -0.061% to +0.143% elaboration instructions. Small-core
checking changes 13,902,794 to 13,915,209 (+0.089%). The paired 20-copy package
changes 428,824,206 to 428,824,353 (under +0.001%), with the same 7,481 expected
errors. Package wall medians are 264.0/155.1 ms; no speedup is claimed from noisy
timings. The new shared-join fixture costs 7,053,777,853 instructions and
1,107.6 ms median. Its baseline rejects, so that cheaper failure is not
comparable checking. Long-loop stress was not repeated. These are compiler
costs, not runtime measurements.

### 2026-12-04, retain newer main's floating storage work

Integrated main eb523bf without conflicts. Its floating storage, literals and
bit-conversion behavior remains upstream work. The existing proof adapters needed
exhaustive type encoders for the new Float constructor and a decoder that keeps
its width in unrelated declarations. Added that metadata transport and a native
round-trip test; no floating logical model or arithmetic semantics is inferred.
The adapter test explicitly retains rejection of an unsupported float model.
The upstream floating-bit fixture passes across its backend matrix. The main
integration's broader validation accompanies the following frontend increment.


### 2026-12-04, P3/P4 bare generic and aggregate equality contracts

Whole generic/aggregate parameters, receivers and named results in a bare
`===` guarantee now select the typed certificate path without an extra proof
statement or logical helper. Selection follows resolved declaration identity,
including parentheses and `self`. Shared receiver field observations retain
that same source identity. This uses the existing checked model definitions;
it adds no runtime proof storage, compiler assumption or new trust. Generic
identity and struct/enum reconstruction, including a potentially linear payload
inside a loop, check and execute. Wrong fields, variant tags, unrelated generic
return values and wrong receiver results report P0312.

The original generic-contract regression now asserts that the typed certificate
is retained instead of requiring the legacy arithmetic representation. A receiver
fixture initially exposed missing `self` provenance; the fixed regression also
states a result-dependent guarantee. Replacing the body must falsify a real
contract, not merely change the return of the tautology `self === self`.
Disabling automatic model routing makes its acceptance regression fail; the
routing is restored. No decided litmus program or verdict changes.

Validation for the frozen routing increment: full Rust workspace including docs,
formatting and clippy pass (180 logical tests and 38 generic execution tests).
The source fixture executes through sanitized C, Cranelift and both LLVM
optimization levels in both profiles. Full native Lean and core comparison pass:
890 fixed programs after the upstream float additions, 20,000 random programs,
eleven 1,000-case certificate families and 20,000 search questions. Kernel
comparison checks 6,710 terms/2,336 accepted and 307 direct contexts. Source
scope compares 4,038 requests/2,021 accepted; plan 2,010/1,822; control
5,013/2,963; loop 1,228/972. All report zero disagreements. Native adapter tests
also pass, including retained float metadata and explicit rejection of an
unsupported logical float model. Repository checks report 547 rules, 362
examples, 109 issues, zero errors and two existing warnings.

Fresh paired measurements use frozen 72cbe23 and routing binaries, both including
main eb523bf. The exact binaries, sources, verdicts and raw samples are retained
in `perf/generic-proof-bare-model-contracts.json`; small-core benchmark lines are
also in `perf/log.jsonl`. Four existing accepted workloads change +0.003% to
+0.027% elaboration instructions. The same 20-copy package changes 440,574,791
to 443,380,017 instructions (+0.637%), retaining 7,481 expected errors. Small-core
checking changes 13,912,819 to 13,912,874 instructions (under +0.001%). The new
bare-contract source costs 1,112,056,518 instructions and 138.5 ms median; the
baseline rejects it, so its cheaper failure is not equivalent work. Package
wall medians are 255.6/148.9 ms with wide variability; no speedup is claimed.
Long-loop stress was not repeated. These are compiler costs, not runtime results.

Automatic routing for contracts mentioning only calculated/projected aggregate
values, logical match expressions, associated/indexed/recursive/custom models,
mutable/resource contracts, requirements and the broader P4-P9 tasks remain
open. There is no separate Lean source-parser comparison for this classifier
or model-field provenance. Actual emitted certificates are independently checked;
that is not a source-to-core preservation theorem.


### 2026-12-04, P3 logical Boolean expressions and branch proofs

Logical `if` and else-if expressions now check generic values, inferred locals,
proof holes under a declared result, and explicitly exported proof values.
Each arm receives only its own Boolean equation. Its anonymous facts and rewrite
directives end at the block; wrong branch facts and leaked opaque predicates
reject with P0312. Both arms must have the common result type (P0200 otherwise).
A conditional can retain common declared struct-model provenance for later field
observation. Trait defaults check with these same terms. Source `unfold!` still
returns a normal equality; runtime generic callers explicitly rewrite their
branch condition to establish the chosen result.

The independent native model first checked generic selection, concrete branch
computation, dependent proof results and invalid evidence export. Elaboration
uses existing Bool elimination, equality and reflexivity, not an added primitive
or assumption. Deliberately assigning the true condition to the false arm makes
both the Rust source acceptance regression and the native kernel regression fail;
both mutations are restored. Tests also reject non-Boolean proposition conditions
and missing-result arms as explicitly unimplemented P0300 cases. General logical
match expressions, proposition-valued conditions, branch-dependent result types
and updates of outer logical proof bindings remain work, alongside the previous
model/associated/indexed/resource and totality gaps. No source opacity or runtime
representation policy changes.

Validation: the full Rust workspace, docs, formatting and clippy pass, including
182 logical tests and 39 generic execution tests. The new source executes with
sanitized C, Cranelift and both LLVM optimization levels in both profiles; it
covers nested selectors, generic and struct values, trait defaults and proof
exports. Focused boundary cases pass with their specific diagnostic codes.
The full native Lean suite passes. Core comparison retains 890 fixed programs,
20,000 random programs, eleven 1,000-case certificate families and 20,000 search
questions. Actual-kernel comparison checks 6,718 terms/2,341 accepted and 311
direct contexts; source scope checks 4,040 requests/2,022 accepted. All report
zero disagreements. Plan/control/loop algorithms and their corpora are unchanged
from the preceding validated increment and were not re-compared here. Repository
checks report 547 rules, 362 examples and 109 issues, zero errors and the same
two warnings. No decided litmus verdict or program changes. There is no independent
Lean source parser for these expressions, and no source-preservation theorem is
claimed.

`perf/generic-proof-logical-if.json` contains fresh same-machine paired samples
against frozen dbf89f3, exact source and binary hashes, verdicts and small-core
benchmark records. Four existing accepted sources change -0.022% to -0.002%
elaboration instructions; the paired 20-copy package changes 443,367,613 to
443,338,612 (-0.007%), with the same 7,481 expected errors. Small-core checking
changes 13,913,096 to 13,912,863 (-0.002%). These tiny differences support no
speedup claim. Package wall medians are 241.2/182.3 ms and noisy. The new logical
conditional fixture costs 95,132,408 instructions and 19.7 ms median; its baseline
rejects, so the cheaper failure is not equivalent checking. Long-loop stress was
not repeated. Runtime proof storage and borrow counters remain absent. The parent
completion task remains open.

### 2026-12-04, P3 logical enum matches, constructors and model requirements

Logical matches now eliminate the actual represented enum value: variant
identity, exhaustiveness, payload bindings, common result types and nominal
origins are checked. Source coverage includes generic fallback and constructors,
nested field observations, dependent proof results, empty-enum elimination and
runtime functions whose guarantees refer to logical matches. Runtime callers use
ordinary unfolding equations and explicit branch rewrites. Unnamed arm facts
and rewrite directives remain lexical; explicitly returned proof values can
escape. Wrong variants, wrong payloads, missing arms, mismatched types and leaked
facts have diagnostic regressions.

Runtime type parameters can enter pure logical helpers through abstract models,
including transitive model requirements of called helpers. They do not become
logical runtime values. Model annotations and constructors retain the source
type's declared Copy/Discard and represented trait requirements; a
`ModelOf<Maybe<R>>` annotation cannot waive `Maybe`'s Copy bound. Removing this
validation makes its rejection test fail. Unsupported logical/constant/indexed
parameters and unrepresented bounds remain explicit gaps.

The independent Lean finite-sum eliminator precedes its Rust implementation.
Both construct ordinary dependent-pair, Boolean-elimination and equality terms,
with no new kernel primitive or assumption. Native checks include arbitrary and
generic scrutinees, concrete payloads, dependent proof motives, nominal wrapper
reconstruction, malformed handlers and 32 generated finite declarations.
Deliberately ignoring the selected payload fails both native and Rust tests;
all mutations are restored. A compile-time optimization removes the constructor
equation binder only when it is absent from every arm term. Checked proof lets
and used branch evidence remain, with a separate source regression for them.
Every resulting term still passes ordinary kernel validation.

The full Rust workspace and native suite pass. After the model-bound and term
size fixes, all 187 logical tests and the affected source-to-execution matrix
pass; the workspace's 40 generic execution tests and 42 core unit tests also
pass. C runs under sanitizers, with Cranelift and LLVM O0/O3 exercised in both
profiles. Formatting and workspace clippy pass. Repository checks retain 547
rules, 362 examples and 109 issues, zero errors and the same two warnings.
Core comparison retains 890 fixed programs, 20,000 random programs, eleven
1,000-case certificate families and 20,000 search questions, with no disagreement.
The unchanged plan/control/loop algorithms and corpora were not compared again
in this increment. There is no independent Lean source parser for these logical
expressions, model provenance or source type-requirement selection; checking
emitted terms is not a source-to-core preservation theorem.

Fresh paired measurements against frozen fb0a3fa are in
`perf/generic-proof-logical-enum.json`, with the pre-optimization checkpoint in
`perf/generic-proof-logical-enum-unoptimized.json`. Both retain exact source,
binary hashes, verdicts and raw samples. Five existing accepted workloads change
+0.002% to +0.268% in elaboration instructions. The unchanged 20-copy package
changes 443,356,272 to 444,862,021 (+0.340%), retaining 7,481 expected errors;
wall medians are noisy at 173.0/134.4 ms, with no speedup claim. Small-core checking
changes 13,912,641 to 13,913,013 instructions (+0.003%). Removing unused equation
binders reduces the same new enum workload from 2,989,359,567 to 1,363,234,911
instructions (-54.4%). Its final elaboration median is 242.7 ms; its complete
`check` median is 2,195.8 ms. The baseline rejects that new source, so its cheaper
failure is not equivalent checking. Long-loop stress was not repeated. These
are compiler costs; logical evidence still has no runtime storage.

Guarded, overlapping and nested logical patterns; proposition-valued conditions;
quantifier expressions; branch-dependent inferred result types; and updates to
outer logical proof bindings remain work. Associated/indexed/recursive/custom
models, generic interfaces, mutable/resource contracts and P4-P9 remain open,
including the accepted declaration-level rejection of non-decreasing logical
defaults. No decided litmus program or verdict changes, and neither this task
nor the parent reconciliation task is closed.

Final comparison results: the actual-kernel corpus checks 6,728 terms/2,347
accepted and 315 direct contexts, with zero disagreements. Runtime source-fact
scope compares 4,042 requests/2,023 accepted, also with zero disagreements. The
pure logical arm-evidence fixture belongs to the actual-kernel corpus; it has
no runtime source-fact map and is not sent through the arithmetic scope adapter.
The runtime generic match fixture remains in both applicable corpora. The
kernel corpus checks the full emitted logical environment, including unused
logical definitions and malformed-body controls.

### 2026-12-04, P3 universal propositions and explicit proof applications

Logical `forall` expressions now build ordinary dependent function types. Proof
closures receive their parameter types from the expected proposition, including
through parentheses; explicit annotations are still checked. Coverage includes
abstract logical carriers, runtime models, dependent implications, proposition
parameters, alpha-renamed trait signatures and runtime generic contracts. A
quantified proof is instantiated with an explicit application such as `h(n)`;
proof search cannot silently apply a zero-argument trait member's quantified
result. Declared ordinary law parameters retain their existing search behavior.

Independent native tests check universal propositions and witnesses before the
source implementation, including sixteen generated nesting depths and rejection
of interchanged quantified variables. The implementation uses existing kernel
function types and lambdas, with no new primitive or trust. Removing the source
parameter guard makes the implicit-instantiation rejection regression fail;
restoring it restores the regression. Lexical facts and rewrite directives from
a quantified body cannot escape. Exact trait signatures reject changing the
predicate even when the alternative is mathematically equivalent.

Existential expressions and quantification over proof values remain explicit
P0300 implementation gaps. Proof-domain universal binders need source provenance
to distinguish them from implications before search can preserve the explicit
instantiation rule. An expected mathematical model type does not recover source
declaration identity: a closure reading model fields still needs its explicit
`ModelOf<...>` annotation. Native kernel capability alone does not implement
these source policies, and there is no independent Lean source parser or
source-to-core preservation theorem. The completion task remains open.

Validation: full Rust workspace tests and docs pass (191 logical tests,
41 generic execution tests and 42 core unit tests). The final parenthesized
closure adjustment passes all 191 logical tests and the quantified source
matrix again. Formatting and final workspace clippy pass. Quantified contracts
execute through sanitized C, Cranelift and LLVM O0/O3 in both profiles. Native
universal-binder tests pass. Final actual-kernel comparison checks 6,736 terms,
2,352 accepted and 318 direct contexts; source scope checks 4,044 requests,
2,024 accepted. Both have zero disagreements. Unchanged core, plan, control and
loop algorithms were not re-compared in this increment; their previously
reported validation remains the applicable evidence, not a new run.

`perf/generic-proof-logical-forall.json` retains final frozen binaries, exact
sources, raw samples and the earlier checkpoint hashes. Six existing accepted
sources change -0.325% to +0.037% elaboration instructions. The unchanged mixed
20-copy package changes 444,822,744 to 445,130,329 (+0.069%), with the same 7,481
expected errors. Wall medians are noisy at 232.2/267.4 ms; no speed claim is
made. Small-core checking changes 13,913,013 to 13,912,720 (-0.002%). The new
quantified source costs 46,987,294 instructions, with an 11.4 ms elaboration
median and 96.6 ms complete-check median. The baseline rejects it, so its
cheaper failure is not equivalent checking. Long-loop stress was not repeated.
These measure compiler costs, not generated runtime speed.

### 2026-12-04, P7 direct logical-default self calls

Direct recursive calls in logical defaults are checked at the declaration,
including unused and overridden bodies. The check shares ordinary resolved
method selection, then compares source parameter identities; it does not select
by spelling, desired result or mathematical model equality. Unchanged inputs
without a declared measure report P0312 at the call and label the declaration.
Calls to a distinct required law remain valid. Changed inputs, declared measures
and higher-order self references retain an explicit P0300 implementation gap.
Measure obligations must eventually use their actual path premises; changed
spelling alone is not decreasing evidence.

The independent native regression first demonstrates that the old assumed-law
identity template can pass the kernel, and then checks the separate source
boundary. Thirty-two generated arities, ordinary/member identity controls and
source qualification, parentheses, override and zero-argument cases pass.
Removing the source guard and weakening the native classification each make
their rejection test fail; both are restored. A rendered diagnostic fixture
records the call/declaration labels and actionable help.

The first whole-workspace run exposed a duplicate diagnostic: a failed default
could also leave its implementation's cyclic witness unscheduled. The scheduler
now propagates any failed prerequisite before considering unresolved cycle
edges. The inherited-declaration regression still requires exactly one error
at the original trait file. An earlier run also encountered the newly added UI
fixture before its snapshot had been recorded; the snapshot is now present.
These failures are not passing validation results.

This increment does not complete totality: mutual and helper-mediated source
declaration cycles, structural/measure recursion and the broader P7 obligations
remain. No kernel primitive, unchecked recursion, runtime data or trust is added.

After the diagnostic fix, the full Rust workspace and docs pass, including
194 logical tests, 41 generic execution tests and 42 core unit tests; workspace
clippy passes. Existing generic source still executes through sanitized C,
Cranelift and LLVM O0/O3 in both profiles. The final native direct-totality test
passes, including the declared-measure control. No unrelated source fixture or
decided litmus outcome is weakened.

`perf/generic-proof-default-totality.json` retains fresh paired frozen binaries,
exact inputs, source verdicts and raw samples against 6fcf50c. Four existing
accepted sources change -0.108% to +0.034% elaboration instructions. A separate
sixteen-default workload changes 40,680,855 to 40,990,196 (+0.760%), measuring the
new declaration scan. The unchanged mixed package changes 445,184,191 to
444,911,854 (-0.061%), with the same 7,481 expected errors; noisy wall medians
are 183.3/148.5 ms. Small-core instructions change 13,912,720 to 13,912,688
(under -0.001%). No speedup is claimed. The invalid unused recursive default
changes from accepted to rejected; its lower rejection cost is not equivalent
checking work. Long-loop stress was not repeated. These are compiler costs,
not generated runtime measurements.

Final comparisons report zero disagreements: actual kernel 6,736 terms/2,352
accepted and 318 direct contexts; source scope 4,044 requests/2,024 accepted.
Repository checks retain 547 rules, 362 examples and 109 issues, zero errors
and the same two warnings. Core/plan/control/loop algorithms and their corpora
are unchanged from their previously recorded validation and were not re-compared
in this increment. Native direct-default classification and emitted-term
rechecking do not establish source-to-core preservation or cover omitted
mutual/helper-mediated declaration checks.

### 2026-12-04, P7 direct mutual logical-default dependencies

Direct references between logical defaults now form a declaration graph before
proof tasks are admitted. Strongly connected groups of two or more defaults
reject even when unused or overridden; each group produces one diagnostic at a
member reference and names its declarations. Required members have no body edge
and can break the cycle when implementations prove them independently. Local
logical function values retain the member reference. Ordinary resolution selects
the target; desired results, method spelling and model equality do not.

The independent Lean transitive-closure model classifies all 64 three-member
graphs, of which 25 are acyclic. Rust's iterative component algorithm matches
its complete verdict fingerprint. Additional Rust tests cover a 10,000-member
acyclic chain and exact disjoint components. Native and source mutations each
fail when the cycle check is disabled, then pass when restored. Source tests
cover unused/overridden pairs, local function values, three-member cycles,
disjoint components and required-member repair. The new rendered error snapshot
passes without changing previous snapshots.

This graph handles direct resolved member references. Expanding generic helper
bodies under their actual source receiver identity, structural/measure recursion
and the broader P7 task remain unfinished. Native graph agreement does not prove
source graph extraction or source-to-core preservation. No runtime representation
or trusted evidence changes.

Review refined the cycle classification before publication. A stored function
value is not necessarily called: definite direct-call cycles report P0312,
whereas cycles only through function-value references report P0300 pending
higher-order call provenance. This includes an alias that is actually called
until that provenance is followed; it does not declare unused references
invalid by the language. The native classifier and source tests distinguish
these cases, including an unused-reference cycle and a valid acyclic local
function value. The full pre-refinement workspace run passed, but does not
stand in for validation of this refinement.

After refining call versus reference classification, the full Rust workspace
and docs pass: 197 logical tests, 41 generic execution tests and 42 core unit
tests, plus the independent graph unit cases. Final diagnostic wording and both
new rendered snapshots pass the UI suite; focused default tests and the acyclic
function-value core check also pass. Workspace clippy passes. Existing source
executes with sanitized C, Cranelift and LLVM O0/O3 in both profiles. Final
kernel comparison checks 6,736 terms/2,352 accepted and 318 direct contexts;
source scope checks 4,044 requests/2,024 accepted. Both have zero disagreements.
Repository checks retain 547 rules, 362 examples, 109 issues, zero errors and
two existing warnings. Unchanged core/plan/control/loop algorithms were not
re-compared; their prior recorded validation is not described as a new run.

`perf/generic-proof-default-cycles.json` keeps fresh frozen binaries, exact
sources, source verdicts and all samples against 9bb501d. Four existing accepted
sources change +0.006% to +0.051% elaboration instructions. Sixteen independent
defaults change 41,000,382 to 41,360,651 (+0.879%); a 32-member acyclic chain
changes 109,518,554 to 110,415,682 (+0.819%). The unchanged mixed package changes
444,906,295 to 445,325,977 (+0.094%), with the same 7,481 expected errors.
Small-core instructions change 13,912,688 to 13,912,623 (under -0.001%). The
invalid unused mutual default changes from accepted to rejected, so its cheaper
rejection is not equivalent work. No runtime speed claim is made, and long-loop
stress was not repeated.

The first wall medians were 15.1/24.6 ms for the chain and 175.3/242.2 ms for
the package (base/head). Because those gaps exceeded the instruction changes,
an alternating-order recheck used the same frozen binaries and exact inputs:
20.8/21.6 ms for the chain and 267.6/307.7 ms for the package. Every sample is
retained in the artifact. The same binaries show substantial timing variability;
no precise wall-time regression estimate or speedup is claimed. Broader controlled
compile-time measurement remains part of P9.

### 2026-12-04, P7 helper-mediated default declaration cycles

The declaration graph now carries source type identity through represented
ordinary generic logical helpers. Each formal type parameter has its own slot;
resolved calls connect actual identities to formals, including permutations,
repeated arguments, imports and qualified member targets. The graph follows only
reachable helper bodies once, without cloning specializations. A return to a
default on the original Self rejects as mutual logical recursion, even when the
default is unused or overridden. Required members do not add body edges.
Concrete types with equal runtime layouts or mathematical models remain distinct
from Self, and Wrap<Self> is not identified with Self.

The independent Lean reference evaluates finite identity substitutions until
saturation. Native controls cover constructed and concrete receivers, stored
function references and argument permutations; sixteen generated compositions
have eight cycles. Matching source compositions cover accepted concrete receivers
and rejected Self returns. Cross-file imports retain declaration identity.
Weakening the native identity propagation or the Rust local-parameter edge each
makes its rejection regression fail; restored checks pass. The rendered P0312
diagnostic identifies the default call and names the participating helpers.

Initial source tests exposed syntax unsupported by the current parser for a
bare generic function value, and an existing missing model for Wrap<Self>.
Function-value cycle tests now use supported local member references. The wrapper
control explicitly retains P0300 and asserts it is not misclassified P0312; it
is not claimed as full source support. The initial native fixture needed ordinary
Lean constructor/inhabited declarations, and an attempted UI command named a
nonexistent test target before the correct elab UI suite was run. These attempts
are not passing results.

Higher-order provenance, associated/indexed helper arguments and structural or
measure recursion remain unfinished. The independent identity model does not
parse source or prove graph extraction/source-to-core preservation. No unchecked
fixpoint, trusted evidence, runtime identity storage or ownership counter is added.

The first small-core benchmark invocation used `bench`, which launches a fresh
build instead of measuring its own frozen executable. It was stopped before any
record was appended; its newly created build cache was removed. Measurements use
`bench-run` on the exact frozen binaries below. The failed launch is not a
baseline observation.

The complete Rust workspace and docs pass, including 201 logical tests,
41 generic execution tests and 42 core unit tests. Formatting and workspace
clippy pass. Existing generic source executes in both profiles through sanitized
C, Cranelift and LLVM O0/O3. The accepted helper identity fixture additionally
enters the actual-kernel corpus, including forged-definition controls; this does
not establish an independent Lean parser for source helper dispatch.

`perf/generic-proof-helper-cycles.json` retains fresh same-machine frozen
binaries, exact sources, verdicts and raw samples against d3e09aa. Four existing
accepted examples change -0.004% to +0.011% elaboration instructions. Sixteen
independent defaults change +0.123% (41,360,708 to 41,411,634); the 32-default
chain changes +0.109% (110,415,739 to 110,536,423); a 16-helper chain changes
+0.359% (72,205,268 to 72,464,272). All accepted inputs keep their verdicts.
The invalid helper-mediated default changes from acceptance to P0312, so its
cheaper rejection is not equivalent accepted work.

The unchanged 20-copy package changes +0.031% (445,351,219 to 445,489,878), with
the same 7,481 expected errors. Wall medians vary substantially (package
209.8/120.0 ms); helper-chain medians are 11.20/11.71 ms. No wall-time speedup or
precise regression estimate is claimed. Small-core instructions change
13,912,623 to 13,912,270 (-0.003%). Long-loop stress was not repeated. These are
compiler costs, not generated runtime measurements; broader controlled P9
measurement remains open.

The final actual-kernel comparison checks 6,741 terms/2,355 accepted terms and
318 direct contexts, with zero disagreements. The added helper fixture contributes
five requests, including the forged-body and witness controls. Source-scope
comparison retains 4,044 requests/2,024 accepted with zero disagreements.
Repository validation reports 547 rules, 362 examples and 109 issues, zero errors
and the two existing warnings. Core/plan/control/loop algorithms and their
previously recorded comparison corpora are unchanged and were not re-compared
for this declaration-graph increment. The completion task remains open.

### 2026-12-04, correction to compilation-profile coverage claims

While validating generic replacement, inspection found that many newer source
proof tests called the testkit with an `optimized` Boolean but did not construct
a `Specialized` program. Both iterations therefore compiled development
dictionaries, at different backend optimization levels. Earlier explicit
specialization tests and generic-core comparison cases remain valid, but the
published claims of release-specialization coverage for those newer fixtures
were too broad. Their test counts and successful dictionary executions are real;
they do not establish the missing specialization runs. The PR description and
owner status update now state this limitation. Correcting the matrix and fixing
any revealed failures are part of the ongoing P8/P9 work; no passing corrected
matrix is claimed in this entry.

### 2026-12-04, explicit model/snapshot and inductive proposition audit

The owner asked whether model/snapshot expressions and declared inductive
propositions already work. Direct probes against published d071ea5 confirm
that implicit models in represented generic contracts work, but `model(x)` and
`snap(x)` still stop in elaboration. Their names resolve; that is not end-to-end
support. The current grammar does not define `model!` or `snap!`.

`prop` declarations and unambiguous constructor paths parse and resolve, but
proposition elaboration, construction and proof matching remain unsupported.
The source `prop IsZero(n: Nat) { Zero => { n === 0 } }` rejects with P0300.
Constructing `IsZero::Zero @ _` additionally exposed an indexing panic in the
structural enum constructor path, which must report the implementation gap
instead. General user inductive admission, strict positivity, generated proof
constructors and proof-only elimination are still absent from the kernel/source
integration. Existing built-in recursors and structural enum models do not
establish those features. Ordinary proposition declaration visibility is retained;
no new implicit-public rule is accepted by this audit.

These are explicit P3/P4/P8 completion obligations. The intended proof-only
elimination and no-witness-escape rules remain `logic.prop.match.proof`; the
separate proposition/type namespace ambiguity issue stays open. The probes and
this record do not claim these gaps have been implemented or independently
modelled. Owner-facing progress estimates must include this remaining work.

### 2026-12-04, P2 generic replacement and compilation-profile repair

Initialized whole locals of a generic type parameter may now be replaced when
the declared class supplies Discard. Copy does not imply Discard, and generic
Discard is not plain. Elaboration freezes the RHS before the old binding ends;
cleanup drops an old whole value but does not drop it again if the RHS consumed
it. Parameters borrowed mutably retain their binding and are restored. Old named
proofs keep old captures and do not become proofs of the replacement. Ordinary
scalar self-assignment also freezes its RHS before moving the old value out.

Development dictionary lowering reuses a physical slot across nonoverlapping
lifetimes only when the exact core type agrees. Different source type parameters
remain distinct even if a particular instantiation has the same layout. The
checker rejects overlapping declarations; different-type reuse retains an explicit
unsupported error. No runtime ownership flags, proof storage, implicit clone or
copy-back buffer is introduced.

The independent native core tests cover all four Copy/Discard combinations,
missing drops, self-assignment ordering, mutable-parameter restoration and sixteen
replacement chains with stale-value controls. Source controls reject both an
explicit old proof misused for a new value and an implicit stale equality. The
fixture executes Copy and move-only structs, consumed RHS values and a real
backedge through dictionary and specialized programs. Associated/projected
replacement, general mutable/resource proof contracts and changing carried
availability remain unfinished; `?Discard` replacement retains its prior gap.

Thirty-three previously misleading test loops now explicitly construct and
recheck a specialized program. The corrected generic execution suite passes all
42 tests. A regression asserts the release case has no generic declarations;
replacing it with the original dictionary program makes that test fail. This
supersedes the pending correction above without rewriting its history. Separate
mutations of the native Discard guard, source Discard evidence, RHS order and
dictionary slot type equality also fail their regressions and pass after restore.
The added mutable-parameter source/native/backend checks pass after the full-suite
run started; they are validated separately rather than attributed to its earlier
compiled fixture. Broader checks and paired measurements follow below.

### 2026-12-04, owner explicitly includes snapshot/model expressions and props

The owner requested that `snap!(x)`, `model!(x)`, `prop` declarations and
construction/matching of user-defined proposition proofs all appear in the TODO
list. Added them explicitly to P3/P4 and the acceptance checklist above, using
the requested `!` spellings rather than recording only the currently recognized
call names. Syntax/specification reconciliation remains separate from this build
PR. No item is marked implemented; the preceding audit remains the current
implementation status. Independent Lean coverage and rejection tests are required
alongside full source integration. No implicit-public visibility change or new
trusted inductive admission is authorized by this scope addition.

Validation of the replacement/profile increment passes the full Rust workspace
and docs (202 logical, 42 generic execution and 42 core unit tests), formatting
and workspace clippy. The final mutable-parameter additions pass focused source,
native and both-profile/all-backend execution tests. The full Lean litmus/random
suite and native replacement suite pass. Core comparison covers 890 fixed and
20,000 random programs, eleven 1,000-case certificate families and 20,000 search
questions with zero disagreements. Actual-kernel comparison checks 6,761 terms,
2,368 accepted terms and 336 direct contexts. Source scopes compare 4,046 requests
with 2,025 accepted; loop obligations/traces compare 1,234 with 978 accepted.
All agree. Unchanged plan/control adapters were not rerun. Repository validation
retains 547 rules, 362 examples, 109 issues, zero errors and two existing warnings.
The added TODO checklist changes no decided litmus outcome or normative rule.

`perf/generic-proof-overwrite.json` retains exact inputs, frozen binary hashes,
source/core verdicts, raw samples and identical losslessly compressed core JSON
for dictionary erasure.
Against d071ea5, five existing accepted elaboration inputs change -0.004% to
+0.008% instructions. The unchanged mixed package changes 445,457,441 to
445,338,673 (-0.027%), with the same 7,481 expected errors; wall medians are
163.9/189.9 ms and do not establish a precise regression. Small-core instructions
change 13,912,270 to 13,913,353 (+0.008%). Existing enum dictionary erasure changes
172,914,043 to 172,666,744 (-0.143%), with medians 33.75/31.84 ms.

The new replacement fixture takes 21,454,083 elaboration instructions and
9,439,220 erasure instructions (3.71/1.22 ms medians). Baseline source rejects,
and baseline dictionary compilation of the identical valid core also rejects
repeated local slots; neither is equivalent accepted work. The scalar
self-assignment baseline fails core checking, so its shorter/longer elapsed time
is not a correctness-preserving speed comparison either. Long-loop stress was
not repeated. Concurrent validation and shared-host variability limit wall-time
interpretation; these are compiler costs, not generated runtime measurements.

An initial erasure instruction toggle used a mangled symbol and collected zero;
that failed measurement was discarded. The corrected demangled entry counts
only `proverb_erase::erase` and its calls, separately from core admission. An
extra attempt to copy an already-frozen executable failed because it was running;
SHA-256 checks confirm both frozen executables exactly match the completed
release build. Neither operational attempt changes the validation results above.
The completion and parent reconciliation tasks remain open.

### 2026-12-04, unsupported proposition constructor diagnostic boundary

The resolver represents proposition constructors and enum variants with the
same resolved variant identity. Logical dependency discovery previously indexed
an enum-only metadata table with a proposition constructor and panicked, before
reporting the unsupported proposition signature. The lookup now checks for the
metadata and preserves an unsupported result. No proposition declaration,
constructor or eliminator is admitted by this change, and no proof is fabricated.

Fixed regressions cover nullary and witnessed proof constructors and require
unsupported diagnostics with no logical definitions emitted. A rendered source
snapshot and P0300 example record the declaration/signature boundary. The initial
test expected a constructor-specific diagnostic, but signature checking reports
the earlier gap first; its assertion now follows that actual boundary. Restoring
the unchecked lookup makes the regression panic, and the restored guard passes.
This is a diagnostic/crash fix, not completion of the new P4 checklist.

The complete elaboration crate suite passes (203 logical tests plus source/UI
and other unit/integration checks), as do all 42 actual-profile generic execution
tests, formatting, workspace clippy and repository validation (547 rules,
362 examples, 109 issues, zero errors, two existing warnings). No previous UI
snapshot changed. Core/Lean algorithms and serialized forms are unchanged; the
preceding increment's complete workspace/model/comparison results were not rerun
for this guarded lookup and are not presented as new validation.

`perf/generic-proof-prop-gap.json` pairs frozen eb22f42 and the guarded compiler.
Accepted enum-model elaboration changes 152,067,444 to 152,069,505 instructions
(+0.0014%); the logical-match fixture changes 1,358,601,862 to 1,358,606,049
(+0.0003%). The unchanged mixed package changes 445,408,417 to 445,364,617
(-0.0098%), with identical diagnostics. Small-core checking changes 13,913,353
to 13,913,142 (-0.0015%). Exact sources, hashes and samples remain recorded.
Wall medians vary substantially; no wall-time speedup or precise regression is
claimed. The new source changes from panic status 101 to unsupported status 1,
not to acceptance. There is no new runtime behavior, trusted term or Lean model
coverage for user-declared inductives. Those checklist items remain open.

### 2026-12-04, P5 divergence of binding initializers

The independent Lean frontend now distinguishes a binding's annotated value
type from whether evaluating its initializer can finish. A `let` whose
initializer has the empty type carries divergence into a block ending without
a value, including nested initializers. An annotation does not erase that fact.
The Rust checker is being reconciled to the same boundary. Later statements
remain checked; one returning branch, or an uninitialized binding, does not
establish divergence. This addresses the recorded need for an artificial
unreachable tail after a terminal conditional initializer, not a new language
rule or general relaxation of checking unreachable code.

Native tests construct source trees independently: annotated/unannotated and
nested cases, sixteen nested levels, a returning/nonreturning branch pair,
uninitialized bindings and a malformed later statement. Building the reference
executable first is necessary: the initial helper-only Lake build left the old
ReferenceMain imports in place. After rebuilding `reference`, the native cases
pass. An initial synthetic NeverType node was outside the parser vocabulary and
was replaced with a real uninitialized binding; no unsupported case is reported
as compared. Source fixture annotations use `(0 === 0)` because bare `True` is
not imported by default.

The represented source fixture passes elaboration and ordinary core admission,
including proof bindings and move-only generic returns. It executes both paths
under dictionaries and specialization through sanitized C, Cranelift and LLVM
O0/O3. Focused source-type comparison includes all seven functions at each
pointer width: 79 types and three expected errors, zero disagreements and no
omitted functions. Broader validation and mutation results follow below.

Treating every initializer as divergent makes the native surviving-branch test
fail; restoration passes. Rust mutations that either lose all initializer
divergence or mark every initializer divergent each fail the source regression
and pass after restoration. The full frontend comparison checks represented
parts of 614 programs at each target width: 8,000 types and 243 errors, zero
disagreements. Every new let-divergence fixture function is represented.

The existing type-reference exclusions remain explicit per width: RewriteStmt
(5), UsingExpr (1), UsingStmt (15), WitnessExpr (3), constant/static initializer
checking (42), unrepresented generic call requirements (9), generic comparison
bounds (3), unrepresented implementation heads (6), integer conversion methods
(4), logical type-index identity (12), and universal place signatures (5).
Comparison of the represented functions neither supplies those missing models
nor establishes source-to-core preservation.


### 2026-12-04, P5 initializer divergence validation

The full Rust workspace and doctests pass, including 204 logical tests and 43
generic execution tests. Formatting and workspace clippy pass; the existing
unused workspace-license manifest warning remains. The new source fixture runs
under actual dictionary and specialized inputs through sanitized C, Cranelift
and LLVM O0/O3. Native reference cases and the complete frontend comparison at
both target widths pass as recorded above. Weakening either Rust's control
propagation or the independent reference is detected, and all mutations are
restored. Existing diagnostic snapshots are unchanged; the new UI case records
three P0200 errors for its three negative controls.

Actual proof-kernel comparison checks 6,769 terms, with 2,373 Rust-accepted terms
rechecked by Lean and 342 direct lambda/Pi contexts. Source fact-scope comparison
checks 4,048 requests, of which 2,026 accept. Both report zero disagreements.
These corpora include the new source fixture; source-to-core preservation still
is not proved. Core algorithms and loop/plan/control adapters are unchanged;
their preceding broader runs were not repeated for this frontend-only increment.
Repository checks report 547 rules, 362 examples and 109 issues, zero errors and
two pre-existing warnings. The encompassing P5 task remains open.


Paired frozen measurements against 3ced80a are retained in
`perf/generic-proof-let-divergence.json`. Existing accepted sources change
+0.0003% to +0.0047% type-checking instructions and 0% to +0.0082% elaboration
instructions. The unchanged mixed package changes 661,099,827 to 661,114,900
(+0.0023%) type instructions and 445,372,947 to 445,515,476 (+0.0320%) elaboration
instructions, retaining 1,620 and 7,481 expected diagnostics respectively.
Small-core checking changes 13,913,142 to 13,913,383 (+0.0017%). The new source
passes whole-source checking only at the head, so its baseline rejection is not
equivalent accepted work. Its head costs 30,879,675 type and 7,168,091 elaboration
instructions. Exact sources, binary hashes, verdicts and every sample remain in
the artifact. Wall samples vary; no precise wall-time or generated-runtime-speed
claim is made. Long-loop stress was not repeated.

PR guards for this increment report 520 changed files, zero errors and zero
expectation changes. No specification or design file is changed.

### 2026-12-04, P3 explicit structural model reads

The existing `model(x)` form now uses resolved builtin identity and the same
current model as an implicit capture. Import aliases preserve the operation.
An ordinary logical function named `model` still uses its own signature and
body. Typed source contracts and proofs cover named values, projected visible
fields and abstract models of generic parameters. The scalar arithmetic
contract route also supports named places, including the entry and final reads
in a mutable scalar contract. The Rust implementation does not add a new core
operation. The independent Lean plan test checks the exact current read before
and after writes, and rejects moved and uninitialized places.

Source checks cover model captures without consuming a move-only argument,
stale proof rejection, private fields, wrong arity and attempts to capture a
computed expression. Removing the capture's place check makes the new rendered
diagnostic regression fail. The guard is restored, and existing rendered
snapshots are unchanged. Execution of the new fixture succeeds in both actual
profiles through sanitized C, Cranelift and LLVM O0/O3.

The requested `model!` spelling, custom and indexed models, standalone model
bindings in mixed code, other place projections and explicit snapshots remain
open. Typed contracts with mutable parameters and typed preconditions still
need their own pipeline support. Independent Lean source capture extraction is
also open. The P3 and P4 completion checklist entries remain unchecked.

The full Rust workspace and doctests pass, with 205 logical tests and 44
generic execution tests. Formatting and workspace clippy pass. The new fixture
also passes focused source and execution checks with its final nontrivial
return guarantee. The full Lean litmus/random suite passes, including 20,000
random programs and eleven 1,000-case certificate families. Actual kernel
comparison checks 6,780 terms, with 2,380 accepted terms rechecked by Lean and
349 direct lambda/Pi contexts. Source fact scope compares 4,050 requests,
including 2,027 accepts. Both comparisons report zero disagreements. The
existing reference parse/type boundaries and unchanged core algorithms retain
their earlier broader coverage. The repository check initially rejected two
executable diagnostic examples because P0201/P0220 select the type-only stage;
the rendered elab UI case checks them at the stage that reports them. The
corrected repository check reports 547 rules, 362 examples, 109 issues, zero
errors and two pre-existing warnings.

`perf/generic-proof-explicit-model.json` pairs frozen 12fabf2 with this change.
Existing accepted workloads change -0.0315% to +0.0089% elaboration instructions.
The unchanged mixed package uses 445,538,734 to 447,479,703 (+0.436%) with the
same 7,481 diagnostics. Small core uses 13,913,383 to 13,913,048 (-0.0024%). The
new fixture costs 4,805,837 elaboration instructions at head and rejects at the
baseline. Raw samples, sources, hashes and verdicts are retained. This measures
compiler work. Long-loop stress and runtime speed were not measured.

### 2026-12-04, P4 independent reference for declared proposition arms

The Lean reference represents a nonrecursive proposition's applied arms as a
list of alternatives with dependent witness telescopes. Each arm's existential
meaning, introduction with condition evidence and exhaustive proof-only
elimination are checked by Lean. Tests accept overlapping arms and reject a
false condition, a missing handler and an escaped witness. They exercise the
selected arm by position. This model does not equate different source
declarations with identical arm meanings.

A native Lean indexed recursive fixture also checks the `Reachable` shape in
`logic.prop.decl`. Lean's raw nested `And` form rejected the local recursive
indices. Splitting the conjunction into constructor arguments, then restoring
the conjunction for the handler, checks against the native kernel. A direct
positive recursive premise admits and an occurrence in an implication
hypothesis rejects. Substituting the positive premise in the negative control
makes the test fail. General positivity checking and source/core encoding of
recursive propositions remain open. Rust still emits P0300 for user proposition
declarations, proof constructors and proof matches. The P4 checkbox remains open.

### 2026-12-04, P3 bounded integer snapshot reference

The independent Lean reference now describes the integer subset of `Snap<T>`
using the selected width. It checks construction with matching evidence and
exposes the mathematical value and its range separately. The signed reference
proves agreement with the existing integer representability model. The tests
admit the maximum unsigned 32- and 128-bit values, admit a value in the 64-bit
range that misses the 32-bit range, check the signed minima and reject the
first excluded upper or lower values. Widening the signed bound makes a
negative control fail. The restored model, all native controls and repository
checks pass.

Rust still has no `snap!` source form or bounded snapshot capture. Core plans
currently bind unbounded mathematical models, so snapshot elaboration must
supply independently checked range evidence at the actual read. Arrays,
aggregates with proof fields, permissions, named bounded operations and custom
models remain outside this scalar reference increment. The P3 checkbox remains
open.

### 2026-12-04, P4 checked finite user propositions

Source elaboration supports finite nonrecursive `prop` declarations,
dependent logical witnesses, explicit constructor evidence or holes,
exhaustive proof matches and single-arm `let` destructuring inside
proof-producing blocks. The first generic form uses `Logical + Copy`
carriers. The fixture constructs and eliminates `Related<A>(x, y, le)`
with an abstract relation, then uses the proofs from a generic executable.
Import aliases preserve declaration identity.

Each proposition compiles to an opaque bundle of checked terms. The independent
Lean reference proves equivalence of the curried arms and the witness-and-
alternative interpretation. The Rust negative control detects removing the
constructor owner check. Further tests reject false conditions, wrong arities,
missing arms, and witness escape through a match or through destructuring.
The `Seq` litmus programs still stop before elaborating their uses. Their
normative expectations are unchanged.

The [arm unfolding sketch](proposition-arm-unfolding.md) records the direct
quantified sorting guarantee and the named proof interface. Automatic syntax
and access rules remain open. Recursive admission, unmodeled logical types,
generic trait bounds, inferred proof-match result types, runtime destructuring,
and independent source elaboration also remain open.

The focused fixture runs with actual dictionaries and specialization through
sanitized C, Cranelift and LLVM O0/O3. The native Lean suite passes, including
20,000 random programs and eleven certificate families. Actual-kernel
comparison checks 6,785 terms, with 2,383 accepted and 352 direct contexts.
Source scope compares 4,052 requests, with 2,028 accepted. Both report zero
disagreements on the final bundle representation. Core comparison checks 890
fixed cases, 2,000 random programs, eleven 1,000-case certificate families and
2,000 search questions with zero disagreements.

Name comparison covers 614 of 615 programs, omitting one C import. The
represented type comparison covers 615 programs at each width, with 8,022
types and 243 errors and zero disagreements. It still omits RewriteStmt (5),
UsingExpr (1), UsingStmt (15), WitnessExpr (3), initializer checks (42), generic
requirements (9), comparison bounds (3), implementation heads (6), conversion
declarations (4), logical index identity (12), and universal place signatures
(5) at each width. No comparison establishes source-to-core preservation.
The elab litmus snapshot changes two unsupported counts. The witness-escape
mark now records the missing sequence support before its P0232 check. Neither
snapshot changes the source examples or their decided outcomes.

`perf/generic-proof-propositions.json` retains the frozen 75eecaf baseline,
eager implementation and final source-selected introductions. On cases with one
referenced arm, the 8/16/32-arm workloads change from 43.02/148.50/600.66 million
eager elaboration instructions to 11.32/18.84/36.22 million. Unreferenced arms
still have checked conditions and appear in the eliminator interface. The
real fixture costs 53.88 million elaboration instructions and rejects at the
baseline, so the times are not equivalent work. Four unchanged accepted cases
change +0.028% to +0.261% with rounding. The mixed package changes +1.79%
with 40 fewer elaboration diagnostics. Small core changes +0.0139%.
Many used constructors still materialize separate telescopes. Long-loop
stress and generated-runtime speed were not measured.

### 2026-12-04, P4 constructive recursive arm view

The independent Lean reference proves that a least closed predicate family is
equivalent to one layer of its arms, using constructive proof-map evidence.
Indexed reachability checks the example and retains the same predicate in
recursive premises. Negative controls reject extracting an existential
witness and show why placing recursion in an implication hypothesis does not
supply the required map. This guides recursive source lowering. The compiler
still needs positivity and proof-map generation, and the syntax and access
decision for automatic arm views remains open.

### 2026-12-04, P4 positive self-recursive proposition proofs

Source now checks a single recursively defined proposition through its exact
parameter telescope. Direct recursive premises, conjunctions, disjunctions,
implication conclusions and universal bodies use a checked proof transformation.
In the generic reachability fixture a match recovers the recursive premise at
the middle and final indices. The curried layer construction derives both
introduction and proof-only observation in the existing kernel. The compiler
adds no axiom or runtime representation. Anonymous proof search cannot inhabit
a self-repeating proposition with no base proof.

The independent Lean model verifies the curried layer, equivalence with the
indexed reachability layer, and observation with disjunction and dependent
universal premises. The Rust mutation that omits transport of a recursive
premise fails kernel checking on the accepted source fixture. Negative source
tests also reject nonpositive premises, recursive witness types, recursive
index arguments and mutual cycles. The first is a source type error. The latter
three remain implementation limits. Other logical types and bounds, inferred
proof-match results, witness destructuring in runtime bodies and automatic arm
views also remain open. The resolver's visibility rule is unchanged, with a
public proposition's imported alias and private lookup covered by source tests.
No decided litmus outcome changes.

Actual-kernel comparison checks 6,790 terms, rechecks 2,386 accepted terms
and checks 355 direct lambda/Pi contexts with zero disagreements. Source-fact
scope compares 4,054 requests, including 2,029 accepts, with zero disagreements.
Lean tests independently check the proof construction. The Lean source
frontend does not elaborate the recursive declarations. The core comparison
covers 890 fixed programs, 2,000 generated programs, eleven 1,000-case
certificate families and 2,000 proof-search questions with zero disagreements.
The native Lean suite includes 20,000 random programs and eleven certificate
families. The recursive fixture executes in both compilation profiles through
sanitized C, Cranelift and LLVM at O0/O3. All 208 logical tests and 46 generic
execution tests pass, as do the focused visibility check, formatting and
workspace Clippy.

`perf/generic-proof-recursive-propositions.json` pairs frozen optimized
binaries from 7d8d736 and the recursive implementation. Five unchanged
accepted workloads change between -0.014% and +0.031% in elaboration
instructions. The unchanged mixed package changes +0.079% with the same
diagnostics, and small-core checking changes -0.0175%. The new fixture
costs 66.64 million elaboration instructions and rejects at the baseline.
Exact sources, binary hashes, verdicts and all samples are recorded.
These measurements cover compiler work. Long-loop stress and generated
runtime speed were outside this measurement.

### 2026-12-04, P5 generic library and client

After #66 merged, the owner prioritized everyday frontend use. This increment
makes parameter-free transparent aliases reach checked core through their
actual targets. Unused aliases still check their targets, including associated
requirements. A declaration-pass cache shares completed targets within the same
interner. Cyclic expansions report the same source edge from any entry.
Extern aliases continue through their separate ABI checks.

Short associated paths with represented parameter-free implementations use
visible declarations across packages and modules, including transparent alias
receivers. Explicit qualification continues to name fully applied traits.
Concrete short trait calls respect the trait module's import scope before
counting candidates. Own methods and explicit qualification retain their
established rules. A selected declaration import does not import its enclosing
module. Renamed module imports preserve the module's identity.

A source library and client in separate packages exercise alias targets,
an out-of-module trait implementation, a short associated result, a qualified
application with an ordinary type argument, and a generic function called
across the package boundary. The program returns 42 with dictionaries and
specialization through C, Cranelift and LLVM. Negative UI cases cover a missing
module import and an unused alias with missing trait evidence. Weakening either
check fails its UI test. The Lean source reference independently checks the
represented associated lookup and method scope cases. Normative litmus
expectations are unchanged.

Parameterized alias declarations, parameterized or indexed short associated
paths, logical index transport, and complete requirement/signature diagnostics
remain open. Package loading uses the compiler's existing explicit input
packages. Associated ownership, logical lifetime indices and source permission
elaboration remain separate completion work.

The ordinary driver builds the fixture from its separate input packages, and
all six backend/profile executables return 42. The Lean litmus/random suite
passes. The core differential comparison reports no disagreements across
890 fixed programs, 2,000 generated programs, eleven 1,000-case certificate
families and 2,000 proof-search questions.

`perf/generic-frontend.json` records the frozen baseline and target. On the
unchanged accepted package the resolve, types and elab instruction deltas
are +0.019%, +0.042% and +0.032%. The 64-alias chain costs +0.200% in type
checking with the cache. The library now accepts and uses 1.11 million
elaboration instructions. Small core changes +0.016%.
