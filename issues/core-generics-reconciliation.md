# Reconcile the accepted generic-core decisions end to end

- **Kind:** task
- **Status:** open
- **Blocks:** runnable proof-capable generic source through development dictionaries and release specialization
- **Rules:** `core.syntax.decls`, `core.check.trait`, `gen.compile`, `elab.dict`, `gen.assoc`, `gen.impl.coherence`, `mod.std.trusted`, `fn.pointer.from`, `logic.rewrite`, `perm.index-eq`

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
