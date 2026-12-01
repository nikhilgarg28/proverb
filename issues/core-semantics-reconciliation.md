# Implement the core-semantics decisions together

- **Kind:** task
- **Status:** open
- **Blocks:** completion of core-semantics reconciliation
- **Rules:** `perm.resource.empty`, `perm.invariant`, `core.sound.statement`

## Goal

Bring the specification, Lean model and references, Rust compiler stages,
standard library, examples and tests into agreement with the owner's
accepted core-semantics decisions before opening the section's pull
request. Record decisions as they are made; batch dependent implementation
work at the end of the section. During the interactive review, only record
decisions and amend the local commit. Further specification edits,
generated indexes, implementation changes and validation wait until the
section is complete.

The owner's final instruction separates publication into a specification
PR first, followed by compiler/model implementation PRs. Keep one amended
commit for this section's decisions; implementation changes belong in
separate build commits, as required by the repository's PR boundary.

The interactive decisions C1-C16 and the C16a follow-up are now accepted.
The existing compiler fragments now implement the changes recorded in the
implementation log below. Full language coverage and the M5 proof kernel
remain pending. Keep those limits separate from the completed checks of
the represented fragment.

The later publication instruction supersedes that ordering: publish the
specification first and follow it with the implementation PRs.

## Required behavior

- C1: follow the independent Rust proof-kernel design and comparison with
  Lean in `design/compiler.md`. Keep the remaining M5 implementation work
  explicit; recording the choice does not implement a kernel.
- C2: add the empty-validity obligation to the Lean resource interface and
  resource instances; state and prove the ledger invariant including empty
  locations. Update Rust stages and library declarations wherever they
  represent or check the resource laws. Audit examples and add accepted
  and rejected cases for the new requirement, including an empty ledger
  and a resource with no valid values. Do not claim checks by a pipeline
  stage that does not yet cover them.
- C3: strengthen soundness to include permission-free linear values. No
  ownership is duplicated; every linear obligation is consumed or
  transferred on normal exit, including transfers in returned aggregates.
  Do not require termination or cleanup after abort. Reconcile the formal
  ownership accounting and affected checkers; add cases for lost and
  duplicated tickets and for valid consumption and transfer. Keep any
  additional bookkeeping in the formal/checking layers, not at runtime.
- C4: retain ordinary runtime move semantics without source invalidation
  or native runtime instrumentation. Add ownership-aware model checks
  and tests, coordinated with C3, that detect invalid moves even when raw
  execution does not get stuck. Cover permission-free values as well as
  cases whose later memory operations expose the misuse.
- C5: formalize field-by-field construction of structs holding permissions
  in an initially open, moved-out place, followed by `pack`; align the
  model, checkers and elaboration of surface literals. Preserve direct
  destination construction through erasure and lowering without runtime
  permission operations or extra allocations/copies forced by this core
  form. Check generated IR/C and representative native output. Cover
  successful construction, missing fields and reuse of transferred
  permissions; coordinate dependent-field checks with the C6 decision.
- C6: check sibling-dependent permission-field compatibility at `pack`,
  and standalone permission-local types at `put`. Preserve empty-target
  and single-transfer requirements and track actual field types while
  open, without assuming the whole-struct invariant. Cover construction
  with a permission installed before its sibling, valid repaired updates,
  rejection of an inconsistent `pack`, and attempts to exploit a declared
  field type before its invariant has been established.
- C7: allow an independent mutable field borrow to leave its enclosing
  struct whole, updating the whole's symbolic content along the path.
  Open every enclosing level where a sibling's type mentions the field
  the path traverses; allow shared field borrows from whole structs. Track
  new contents after mutation, retain old proofs at their old versions,
  and restore dependent relationships before whole-struct use. Allow
  repair while open. Cover independent writes, nested dependent writes,
  stale proof use before packing, stale proof fields at packing,
  successful repairs, valid old snapshots and shared borrows. PR #28's
  one-level field model does not validate nested dependent cases; retain
  that coverage gap until the model and pipeline support them. Symbolic
  updates and opening/packing add no runtime copies or ownership state.
- C8: preserve an enclosing struct's explicit `!Discard` obligation
  independently of its fields. Opening does not consume it; explicit
  by-value destructuring where fields are visible does, and moves/returns
  transfer it. Reject ending an unconsumed linear struct even when its
  remaining fields are plain or absent. After explicit consumption, plain
  field cleanup may be erased; other field, destructor and borrowed-value
  obligations remain. Tighten the model's current plain-field exception
  and align the pipeline with C3. Include plain-only and empty `!Discard`
  structs, automatic opening for mutation followed by an invalid exit,
  valid explicit destructuring, and retained linear-field obligations.
- C9: allow a whole/moved-out join mismatch only for owned plain locals
  with no outstanding borrow; merge as unavailable without runtime flags.
  Require availability on every reaching path before any later read,
  borrow or by-value use. Preserve assignment rules for reinitialization,
  nonplain/borrowed state agreement and C8's enclosing linear obligation.
  Test unused conditional moves of plain move-only structs, rejected
  post-join reads, valid reinitialization, borrowed locals, destructors and
  explicit `!Discard` structs with otherwise plain or absent fields.
- C10: define and preserve the invariant that whole values have every
  initialized component required by their type and active variant. Use
  it to discharge `init`'s operand obligation and align whole-value uses
  across the specification, Lean model and compiler. Cover rejection of
  incomplete aggregates, valid completed construction, payload-free
  variants and containers owning uninitialized spare capacity. Exclude
  padding, inactive variant storage and pointed-to memory from blanket
  initialization requirements; introduce no runtime checks or zero-fill.
- C11: retain changeable permission contents as logical state with stable
  type indices, and reconcile Lean and Rust with `perm.state` and the
  memory contracts. Support state changes through exclusive permission
  borrows and contracts relating entry and final state. Preserve the
  relationship between the state field, its dependent token and memory,
  coordinating with C6/C7. Cover reads after writes, generic borrowed
  updates, permissions stored in aggregates, rejection of stale-state
  proofs and attempts to claim new contents without the matching token.
  Permission state and proofs must remain erased without runtime
  bookkeeping.
- C12: reconcile with PR #27 at `e44edf8` and its model work in PR #28,
  adopting general `hold`/`release` and `enter` with ordinary explicit
  `exit` calls. Preserve token pinning, compatible shared access,
  exclusive access through the held name, agreement at joins and loops,
  restoration at release and the accessor-result transfer exception.
  Reject releasing a hold while another still depends on it. Preserve
  reverse surface cleanup order on every normal exit and no cleanup on
  abort. Cover hidden token escape, by-value helpers versus borrowed
  helpers, steps, missing cleanup on one branch, nested holds, mutation
  writeback and accessor final facts. Distinguish static bookkeeping from
  actual scope effects; no runtime ownership flags or token tracking.
- C13: make the key an explicit logical result of core `enter`; support
  both source-generated names and `using (k, name)` bindings, with types
  naming the key inside its scope. Do not confuse name binding with
  semantic freshness or introduce runtime key storage.
- C14: state semantic lifetime freshness on every dynamic entry, including
  repeated loop entries, as the promise of the trusted lifetime rule
  *New* and the lending declarations. Reconcile the trust table and
  soundness obligations and verify that later entries cannot revive old
  references. Distinct logical result names alone do not discharge this
  obligation. Keep the soundness issue open until reconciliation and
  validation are complete.
- C15: give each core runtime integer literal its resolved type, including
  width and signedness, and independently validate its representable
  range. The source type checker must report out-of-range source literals
  as soon as their type is resolved; a core rejection of elaborated code
  is a compiler defect. Align Lean, Rust, serialization, elaboration and
  lowering without conversions from a fixed `u32` representation. Cover
  inferred and suffixed types, values beyond `u32`, signed and unsigned
  boundaries, and malformed direct core input. Include negative minimum
  values under the surface's negation rules so validation does not reject
  a valid signed minimum merely because its positive magnitude is out of
  range. Preserve clear limits on unsupported arithmetic and target types;
  no silent truncation or runtime bookkeeping.
- C16: use size zero and alignment one for unit and empty runtime structs,
  including those whose fields all erase. Omit their payload storage from
  aggregates and arrays; do not expose M1's one-byte placeholder as the
  language layout or require C empty-struct extensions. Preserve C3/C8's
  linear obligations, distinct erased holdings and required runtime
  effects of operations on empty values. Align layout queries, erasure,
  C/native lowering and library behavior, retaining existing foreign
  eligibility restrictions. Test zero size, alignment, embedding, arrays,
  empty linear and permission-bearing values, and effectful operations.
  Apply the accepted C16a identity decision to the memory contracts.
- C16a: separate erased logical cell identity (origin and slot/path) from
  physical byte address. Preserve identity under pointer copies and
  distinguish adjacent zero-sized cells without extra payload bytes,
  pointer words or runtime counters. Keep identity separate from the
  authority to use a cell. Reconcile creation, offsets, casts, range
  splitting/rejoining, retyping and lending; cover equal byte addresses
  with distinct linear holdings and attempts to duplicate cell authority.
  Derive origin creation as an erased library resource step over the
  existing `Create` rule and its opaque locations. Create one origin plus
  ownership for a new logical storage region and index its cells beneath
  it, rather than adding an unconstrained `mint() -> Nat`. Verify
  freshness, provenance and erasure in the model; the existing ledger
  proof alone does not establish historical freshness. A ghost counter is
  permitted in the model; runtime ID machinery is not. No new trusted
  primitive is required by this mechanism.
- Extend this task with subsequent decisions and their implementation
  dependencies. Preserve the single local section commit by amending it.
- Complete the affected model proofs, differential and mutation checks,
  repository checks and required performance measurements before the PR.

## Out of scope

Deciding questions the owner has not answered. Name-binding and type-checker
decisions are reviewed in their own sections after core semantics.

## Verification

Report what each changed stage actually checks. Verify that the new
examples detect the intended rule, that Rust and Lean agree over the
covered fragment, and that any remaining coverage limits are explicit.

## Log

### 2026-11-30, owner, core-semantics review

The owner requested one local commit amended after each decision, a PR
after the section, and coordinated updates beyond the specification,
including the Rust/Lean pipeline and litmus examples. Implementation work
may be batched at the end to keep the interactive review moving.

### 2026-12-01, owner, review workflow and C3

The owner clarified that only decision recording and commit amendments
should happen during the interactive review; all other changes and checks
come later. C3's stronger linear-ownership guarantee was then accepted.

### 2026-12-01, owner, core-semantics review (C4)

Accepted ordinary runtime moves with separate ownership accounting, not
interpreter source invalidation. Native runtime ownership checks are not
part of the decision.

### 2026-12-01, owner, core-semantics review (C5)

Accepted field-by-field construction followed by `pack`, with no inherent
runtime overhead from the chosen core form. Record now; implement and
validate its lowering at the end of the section.

### 2026-12-01, owner, core-semantics review (C6)

Accepted dependent permission-field checks at `pack`, with standalone
permission-local checks remaining at `put` and actual types retained
while a struct is open.

### 2026-12-01, owner, core-semantics review (C7)

Accepted opening before mutable field borrows and explicitly required
that stale proofs cannot establish facts about new field contents or
justify whole-struct use before its invariants are restored.

### 2026-12-01, owner, core-semantics review (C8)

Accepted explicit accounting for the enclosing linear obligation rather
than automatically discarding an open struct whose remaining fields are
plain. Explicit destructuring consumes the enclosing obligation; opening
alone does not.

### 2026-12-01, owner, core-semantics review (C9)

Accepted merging a whole/moved-out mismatch as unavailable for owned plain
locals without outstanding borrows, with no runtime flags and no
relaxation for nonplain or borrowed places.

### 2026-12-01, owner, core-semantics review (C10)

Accepted a general whole-value initialization invariant rather than an
isolated precondition on `init`, with explicit boundaries for storage
that need not be initialized and no runtime initialization overhead.

### 2026-12-01, owner, core-semantics review (C11)

Accepted the specification's state-based memory permissions rather than
the model's extra stored-value index. Reconcile both implementations at
the end of the section, preserving state/token agreement and erasure.

### 2026-12-01, owner, C7 refinement after reviewing PR #27

Accepted leaving independent fields' enclosing structs whole and opening
only the enclosing levels with affected dependent siblings. Nested paths
must be checked at every level; old facts retain their old versions. The
review inventory's C7 corresponds to C8 in PR #27's separate record.
Keep nested dependent-field model coverage explicit during reconciliation.

### 2026-12-01, owner, core-semantics review (C12-C14)

The owner requested recording the revised PR #27 scope design after its
final release-order and equivalence clarifications were verified. Record
C12 and its already-settled consequences for explicit logical key binding
(C13) and semantic lifetime freshness (C14). Reuse the reviewed work during
section-end reconciliation; neither design review nor recording replaces
pipeline validation.

### 2026-12-01, owner, core-semantics review (C15)

Accepted explicitly typed integer literals in the core, including width
and signedness. The owner highlighted that source type checking should
diagnose out-of-range literals; retain independent core validation to
detect malformed IR and elaboration defects. Record only now.

### 2026-12-01, owner, core-semantics review (C16)

Chose genuine zero-sized runtime values, favoring zero-cost abstractions
over the one-byte public layout alternative. Record the accepted layout
and the C16a follow-up about cell identity in the address-based memory
model. The section's design remains open on that follow-up; implementation
has not started as part of this recording.

### 2026-12-01, owner, core-semantics review (C16a)

Accepted erased logical cell identity independent of byte address. The
owner asked about reusing `mint() -> Nat`; record that an unspecified
result is not a freshness guarantee and that the existing `Create`
resource step is a candidate foundation. No new trusted API is accepted,
and no implementation or validation is claimed by this record.

### 2026-12-01, owner, completion of the core-semantics decisions

Accepted the C16a identity-creation mechanism based on `Create`, opaque
origins and indexed cells. The interactive core section is complete.
Proceed to the deferred reconciliation and validation before its PR;
name-binding decisions are the next foreground section. Keep this section
as one amended commit and record later implementation status honestly.

### 2026-12-01, owner, section implementation

The owner accepted the Rust-style namespace direction and paused further
questions. Requested publication of the core specification PR first,
followed by changes throughout the compiler pipeline to bring it into
agreement. Specification and implementation now use separate PRs;
unanswered name-binding and type-checker choices remain deferred.

### 2026-12-01, implementation across the current fragments

Published the specification as PR #30, separate from the build work.
Reconciled #28 with current main and ported its explicit holds/scopes,
parts, function pointers and static reads into the Rust checker and native
pipeline. Added the fifth resource law, enclosing linear consumption,
plain-local availability joins, stable-index permission state, explicit
integer widths, and zero-sized runtime payloads. The source elaborator
preserves explicit linear declarations, emits destruct for patterns,
allows reinitializing unavailable plain locals and retains resolved integer
constants. Resolution/type-checker snapshots include the new spec litmus;
source integer overflow remains P0207 before core checking.

The former accepted `open` UI example consumed `Pair` by moving its fields
separately. C8 now requires explicit parent consumption, so that example
uses `let Pair { a, b } = p`; dedicated rejection fixtures retain the old
boundary. The empty-ticket core example similarly uses destruct. These
are intentional expectation/program updates under the owner's C8 decision.

The complete language is still not implemented. `lean/LOG.md` records the
remaining fragment limits and proof obligations. The optimized Rust checker
has not yet been ported to the revised forms; dispatch uses the readable
Rust checker compared directly with Lean. No second independent Rust
implementation of those forms, full ownership theorem, complete kernel,
or general source permission/accessor support is claimed. This task stays
open for those obligations; the build PR is reviewable progress through the
existing compiler stages, with validation recorded in its description.

### 2026-12-01, reconciliation validation

The model passes 190 litmus programs and 20,000 generated programs
(14,164 accepted, 5,836 rejected; no accepted undefined behavior). Rust
agrees with Lean on all 190 fixtures and all 20,000 generated verdicts.
All 81 accepted core fixtures run identically at -O0 and -O2 with
ASan/UBSan; another 200 generated programs yield 138 native executions
and no disagreement. Resolution compares 324 of 325 programs and typing
compares 325, with no disagreement and the documented reference exclusions.

Weakening parent-consumption, literal-range and permission-version checks
causes thirteen Lean tests to fail. Separately, removing exclusive
permission argument alias checks fails the Rust fixture test, and adding
storage for zero-sized fields fails the native layout test. All mutations
were restored. The benchmark exposed an unsupported-expression recursion
in elaboration; a diagnostic and regression example now cover it.

The instruction comparison against the specification branch measures core
checking at +3.91% (short functions) and +3.69% (long functions), below the
5% gate. Elaboration is +6.15% while translating the added integer and
ownership cases and preserving logical-field rejection. The build PR uses
the repository's `compile-time-change` label and reports this failed gate;
it does not claim a passing performance check. The before/after wall-time
log also includes a larger source corpus after integration, so source
timings alone are not a like-for-like comparison. The new reference path
runs across function workers; its interned optimization remains separate.


### 2026-12-01, owner acceptance and PR #34 integration

The owner accepted the compiler-time increase and requested that PR #34 be
rebased and made ready to ship. PR #30 has merged with the accepted core
design; #34 now builds directly on current main, including its runtime-IR
verifier, Cranelift backend and executable build/run commands. The model
work from #28 is included in this build change and no longer requires a
separate prerequisite merge. No additional language decisions were made.

The runtime verifier and Cranelift lowering now cover the represented
fixed-width integers, zero-sized values, arrays, slices, indirect calls and
immutable statics. Function-address references require trusted bindings
just as direct calls do. Public foreign-entry eligibility is unchanged;
test observers use an explicitly bound private adapter for wide integers.
Both backends erase zero-sized payloads while preserving calls and effects.
The compile-time-change label records the accepted cost; the independent
kernel and other fragment limits above remain separate implementation work.

After integration, all 190 Lean fixtures and 20,000 generated checker
comparisons agree. The runtime comparison executes 138 of 200 generated
programs through sanitized C and both Cranelift profiles, with no
disagreement; the workspace suite also runs all 81 accepted core fixtures
in both profiles. Source build/run regression checks cover fixed-width
helper calls and zero-sized arguments/results on both backends.
The added verifier/layout tests detect three deliberate mutations: removed
integer bounds, missing trusted function-address bindings, and nonzero
unit storage. Each mutation was restored and the affected tests passed.
