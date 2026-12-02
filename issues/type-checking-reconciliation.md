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
  bounds and contracts. Checked generated tuple implementations have no
  arity cap. Address equality is not logical cell identity; unrelated C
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
