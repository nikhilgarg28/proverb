# Reconcile the accepted type and numeric decisions

- **Kind:** task
- **Status:** open
- **Blocks:** checked source-to-execution support for the accepted type/expression and numeric batch

## Goal

Implement the owner's [type-checking decisions](type-checking-choices.md),
T1-T21 including T12a/T12b, and preserve the N4 visibility cross-record and
the language design priorities in AGENTS.md. Closing that decision record
does not complete this task. T13a/T13b are delegated to RFC 0003, not new
accepted choices in this batch.

## Order and boundaries

1. In an isolated checkout, reconcile the specification, a numbered design
   RFC, decided surface examples, changelog and generated indexes. Preserve
   the accepted limits, one amended design commit, existing issue logs and
   upstream work. Open the design PR against main. No compiler/model code
   in that PR.
2. On a separate branch, follow the model-first workflow and reconcile
   Rust, independent Lean references, elaboration, core checking, standard
   library, erasure and both backends wherever affected. Open a separate
   build PR with its dependencies stated. Neither PR is merged by the agent.

The owner authorized background reconciliation while foreground discussion
continues to `using`, borrowing and cleanup. Do not modify the foreground's
checkout or branch. Resume existing work idempotently rather than open
duplicate PRs. Read the full accepted record, not only this checklist.

[PR #46](https://github.com/nikhilgarg28/proverb/pull/46) owns overlapping
needs/gives, fungibility, capabilities, assurance and cast policy;
[PR #50](https://github.com/nikhilgarg28/proverb/pull/50) tracks its build.
Inspect their current accepted decisions before integration. Their existence
does not accept every proposal. Do not build a competing assurance mechanism
or silently choose the conversion declaration/generic-call mechanism.
Integrate T12 and T15-T21's numeric requirements with that stream.

Inspect the current generic-core work in PR #44 and using work in PR #35.
Dependency availability does not authorize accepting their open semantics
or replacing T1's development/release compilation policy. RFC 0002 from
PR #45 is on main as a proposal; its remaining owner decisions belong to
the next foreground group.

## Required behavior and evidence

- Implement aggregate, Boolean and address comparisons with their stated
  bounds and contracts. Tuple implementations are std's, for `()` and
  1 to 12 components ([RFC 0064](../design/rfcs/0064-tuple-comparison-arity.md)). Address equality is not logical cell identity; unrelated C
  pointer ordering must not rely on undefined C relational operations.
- Require all struct fields, check proof holes, and transfer permissions
  lawfully. Preserve explicit discarding and linear-value requirements.
- Check multi-place accessor bodies and the full parent restoration rule,
  including nested holds, dependent invariants and stale proofs. Do not
  claim support while the checker rejects accessor bodies. Preserve lexical
  match aliases, opaque logical indices and operand modes.
- Make target width consistent through literal checks, constants, proof
  models, caches, elaboration and fixed-width output. Preserve source
  declaration/instance identity until its checks are complete. Validate
  each supported target instead of claiming one target's proof covers all.
- Use truncating logical division/remainder through explicit Lean
  `Int.tdiv`/`Int.tmod` definitions, with unbounded logical `Int`. Use a
  separate Euclidean remainder in wrapping/truncation contracts. Preserve
  T16's runtime signed remainder precondition even for constant operands.
  The existing [64-bit core-natural gap](core-naturals-are-64-bits.md)
  blocks terms such as `pow2(64)`; coordinate its repair without narrowing
  the accepted unbounded logical domain to match an implementation limit.
- Remove saturating shifts; implement the accepted shift, zero-count,
  truncation and rotation contracts. Complete the existing finite-bit
  population-count, byte permutation and target-endian conversion contracts
  across integer widths. Avoid C/LLVM undefined operations on edge inputs.
- Keep Rust and Lean reference logic independent; explicitly list omitted
  comparisons. Verify applicable frontend diagnostics, proof obligations,
  accepted/rejected litmus, runtime results and edge cases. Testing agreement
  is not a proof of source-to-core preservation. Do not weaken decided
  examples to obtain passing tests.
- Follow repository checks and measure affected compiler stages against the
  base on the same machine. Report necessary slowdown honestly and apply
  `compile-time-change` when required. Do not promise universally zero-cost
  lowering for bit methods whose target may need normalization or zero
  handling.

If an unresolved language question blocks a portion, record an owner
decision and finish independent work. Do not guess. Report actual PR links,
checks, omitted coverage and precise dependencies/blockers.

## Current implementation boundary

The first build is a bounded, independently testable increment. The task
stays open; frontend acceptance and mathematical contract tests do not
establish source-to-core preservation or complete runtime support.

| Decisions | Implemented in this increment | Remaining work |
|---|---|---|
| T1/T2 | Component eligibility in Rust and independent Lean; canonical comparison-trait identity through aliases; conditional Option/Result source bodies | Checked generic bodies/contracts, generated tuple implementations, array/slice implementations and runtime dispatch depend on generic core (#44) |
| T3 | Boolean ordering through logical evaluation, core checking, erasure, C and Cranelift; source truth-table test in both profiles | Full comparison-trait laws follow generic core |
| T4/T5 | Same-type pointer comparison eligibility without pointee bounds | Observable address model including reuse/zero-sized cells and defined unrelated-pointer C order; no ghost identity storage is added |
| T6 | All struct fields required; duplicates, unknown fields and pattern completeness compared independently | Proof holes, logical field values and lawful permission transfer need logical/proof and needs/gives integration |
| T7 | Unit-valued non-tail statements checked in both frontends; existing core rejects abandoning a linear value | General source ownership/drop elaboration remains incomplete |
| T8 | Decided positive/negative examples preserved; unsupported results remain visible | Accessor definitions, tuple places, parent restoration, nested holds and proof-dependent invariants remain unsupported. Existing type diagnostics P0217/P0220 and elaboration P0300 are not claimed as correct semantic verdicts |
| T9 | Existing lexical aliases and decided match examples retained | Borrowed matches are explicitly rejected as unsupported by elaboration; implement non-binding whole-place replacement and stale-fact invalidation with the ownership/hold model |
| T10 | User logical declarations remain nominal and erased where represented | Logical index identity/opacity and generic core representation remain incomplete; the reference reports the omitted signatures |
| T11 | Existing primitive arithmetic value modes and comparison borrowing retained | No new operator trait, implicit clone or generic arithmetic support |
| T12/T12a/T12b | Shared selected-target metadata, 32/64-bit literal bounds, target-specialized standard constants/byte lengths, concrete core widths, artifact compatibility checks | Full source constant/static initializer checking and logical Snap/proof integration remain incomplete. No persistent compilation cache exists; target is part of the artifact and hashable configuration, not a claim of cache validation |
| T13/T14 | Integer/char-to-u32 cast eligibility and unsigned negation including inferred negative zero | Existing checked-cast baseline remains; RFC 0003 owns its replacement and generic conversion-call machinery |
| T15/T16 | Explicit unbounded Int.tdiv/Int.tmod mathematical wrappers and runtime divisor precondition model | Typed logical Int integration and general signed runtime division/remainder with proof obligations depend on core/arithmetic integration; existing u32 arithmetic is not replaced |
| T17-T21 | Removed saturating-shift declarations; precise shift/count/rotation/wrapping/byte contracts; executable 8/16/32/64-bit mathematical matrix including all truncation width pairs and both byte orders | General integer method runtime lowering and all conversion declarations/calls remain incomplete. The matrix does not execute these source method bodies |

The Rust core-natural representation gap is repaired separately here; the
linear procedure's coefficient limit is unchanged. Concrete integer instance and declared associated
methods now use actual declarations, argument modes/counts/types, visibility
and result types, including user trait implementations. Generic-bound,
inferred-receiver and conversion-call support is
not complete. Universal place/static methods lacking declarations are
reported as outside comparison coverage.

### Dependency order

- Merge the specification [PR #53](https://github.com/nikhilgarg28/proverb/pull/53)
  before this build. The build is stacked against main as AGENTS requires.
- #44/RFC 0001 still owns open G1-G10, including core generic representation,
  generic contracts and intrinsic dispatch (G9). The accepted generic-core-first
  order prevents a temporary monomorphized using/accessor bridge. T1's
  development dictionary/release specialization policy is retained; the
  proposed always-specialize policy is not adopted.
- #46/RFC 0003 and #50 own needs/gives, fungibility, root capabilities,
  assurance arithmetic, casts and generic conversion declarations/calls.
  This build does not duplicate them or add a general conversion trait.
- #35's accepted E8 explicit trust marking and E9 `using mut` remain intact.
  No unchecked accessor restoration, new trusted primitive or proof bypass
  is introduced to make the missing cases pass.
- #48/#51 own the accepted spelling migration. This increment uses main's
  current parser spellings and requires a mechanical restack when #51 lands.
  RFC 0002's proposed try policy remains outside scope.

These are existing owner-decision/dependency queues, not new choices made
by the implementation. Remaining work must follow their accepted outcome.

## Log

### 2026-12-02, completion of the foreground type/numeric decisions

Created after T21 was accepted. The design/specification and implementation
work is authorized for the background; none is claimed complete by this
task's creation. The earlier T1-T11-only handoff must not be used.

### 2026-12-02, specification reconciliation

Reconciled T1-T21 in RFC 0005 and the affected spec/trust descriptions, with
80 new surface cases and two package cases. A fresh independent review and
follow-up found and corrected tuple result modes, parent-invariant timing,
explicit accessor place-return syntax and misleading test descriptions.
No new trusted entry or undecided generic/assurance/try policy was accepted.
Repository, syntax and committed-range checks pass; the full build and
semantic validation remain open. The new cases have expected paper outcomes
and do not yet establish pipeline support.

### 2026-12-02, integration after RFC 0004 landed

Rebased the specification branch onto main's trait/use/derive syntax. New
RFC 0005 examples and current record text use those spellings; historical
issue logs are unchanged. Design-only CI now runs unchanged implementation
regressions against the base fixture corpus in an isolated checkout while
repository, syntax and expectation checks inspect every proposed fixture.
The summary lists new semantic cases as pending. Any compiler, Lean, std or
core-fixture change requires the full proposed regression corpus. This
separation does not claim that the specification examples are implemented.

### 2026-12-02, first implementation increment

Added the target configuration and artifact checks, unbounded core naturals,
Boolean ordering, explicit struct fields, component comparison eligibility,
concrete integer method checking, independent Lean frontend checks and
integer mathematical contracts. The current boundary table records every
part that is not implemented instead of closing this task on green tests.
No decided surface outcome was weakened. Compiler snapshots record actual
stage diagnostics and unsupported bodies, not replacement expectations.

### 2026-12-02, validation and measured cost of the first build

- Repository check: 520 rules, 331 examples, 91 issues; zero errors and
  three existing coverage/pending-syntax warnings. The 31 pending RFC source
  fixtures, 324 rules without decided coverage and nine unmarked rejected
  lines remain reported.
- Rust workspace tests passed, as did formatting/clippy, target-width and
  incompatible-artifact tests, CLI target propagation, and source Boolean
  ordering through C and Cranelift in both profiles.
- Lean/core: 225 litmus cases; 20,000 random core programs (14,279 accepted,
  zero accepted stuck); 20,000 search questions; zero Rust/Lean disagreements.
  The integer edge/width matrix passes. Runtime comparison ran 200 core
  programs, 140 executed, with sanitized C and Cranelift and zero differences.
- Frontend comparison: at each of 32 and 64 bits, 495 programs, 6,435 types,
  151 errors, zero disagreements. Each width reports 64 skipped spans:
  36 constant/static initializers, three generic comparison-bound bodies,
  four deferred conversions, two logical-index signatures/bodies, four
  universal place-method bodies, and 15 using/witness constructs. Logical
  bodies/proofs, unfinished library bodies and existing type-level array
  lengths remain outside this runtime reference. The two RFC 0005 package
  fixtures remain paper semantic tests; no package semantic runner is claimed.
- Name comparison: 495 programs, 494 compared, 9,230 names and 141 errors,
  zero disagreements. One C-header import remains unsupported.
- Thirteen independently compiled Lean rule mutations and seven Rust/backend
  rule mutations were caught by their regressions. Comparison data preserves
  replacement standard sources and separately reports unsupported signatures.
  The initial repeated-library input failed at 984 MB; shared libraries and
  sequential target runs reduced the successful input to 65 MB per target.
- Before/after measurements are in perf/log.jsonl on the same machine. The
  final instruction gate against the design branch reports core small/long
  +0.11%/+0.09%, parse -0.52%, resolution +6.22%, types +0.98%, elaboration
  +2.25%. Resolution exceeds the 5% gate because it processes the added
  standard declarations/contracts; the build requires compile-time-change.
  No new resolution algorithm is introduced. The larger 200-copy record has
  resolution +4.59% instructions and elaboration +3.31%. Its initial 1,215 ms
  single-thread elaboration timing was an outlier: paired repeats reproduced
  a 1,058 ms base outlier, then 347 ms base and 337/355 ms head. All recorded
  samples are retained, not replaced by a selected favorable timing.

The full task remains open for the dependency-bound pipeline work above.
No positive differential verdict is represented as a proof of preservation.

### 2026-12-02, final build-range and comparison-input checks

A further isolated mutation that dropped replacement standard-library sources
from comparison input was caught, bringing Rust/backend/harness negative
controls to eight. The final input retains those replacements and compares
all declared primitive associated byte constructors. The missing-field UI
case now uses a resolved proposition, so its rejection is only P0205.

`pr-check` against the design branch: 115 files, zero errors and zero
expectation changes. Against main it reports 216 files and exactly the
mixed design/build error because this branch includes unmerged PR #53;
that design PR must land and this build must restack before the main-range
check can pass. No expectation guard or CI check was weakened.

### 2026-12-02, integration with landed RFC 0004 and refreshed validation

Rebased the implementation onto PR #53's `186f441` design revision, above
main `c068495`, retaining one build commit. Standard sources, Rust tests and
the independent Lean reference use `trait`, `use` and derive-class metadata.
The migrated independent comparison-identity test failed before the stale
`InterfaceItem` check was corrected to `TraitItem`, then passed. Existing
issue logs and accepted surface outcomes were preserved.

Full Rust workspace tests, formatting, clippy and repository checks pass
(522 rules, 331 examples, 94 issues; zero errors, three warning categories).
Lean's 225 litmus programs, 20,000 random programs and integer edge/width
matrix pass; none of the 14,279 accepted random programs is stuck. Core
comparison covers 225 litmus, 20,000 programs and 20,000 search questions
without disagreement. Runtime comparison checks 200 and executes 140 with
sanitized C and Cranelift, without disagreement. Each selected width, 32
and 64, compares 499 programs, 6,438 types and 151 errors without
disagreement; the same 64 omitted spans remain reported. Resolution compares
498 of 499 programs, 9,244 names and 141 errors without disagreement; the
C-header case remains omitted. These results do not close the boundary
matrix above or establish a preservation proof.

The fresh instruction gate against `186f441` measures core small/long
+0.12%/+0.10%, parsing +0.72%, resolution +6.32%, type checking +1.04%, and
elaboration +3.32%. Resolution's additional standard declarations/contracts
still exceed the 5% gate; the build retains `compile-time-change`. PR #53's
hosted repository, model and compile-time jobs all pass. This stacked build
still requires #53 to land and automatic restacking before its main-range
mixed design/build guard can pass.

Paired 200-copy measurements are appended to `perf/log.jsonl` (66,200 files,
548,800 lines each). Instruction changes are resolution 4.82%, types
0.60% and elaboration 2.73%. Wall times vary substantially: the
baseline single-thread resolution/elaboration samples were 835/1,025 ms,
versus 325/350 ms for the build. These samples are retained; they are not
claimed as a runtime or compiler speedup. The instruction comparison is the
basis for the cost report.
