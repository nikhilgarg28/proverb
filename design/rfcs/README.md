# RFCs

An RFC proposes a change to what Proverb means and records the reasons for
the decision. The specification states the rules; accepted RFCs explain
why. This numbered process applies to new proposals. Existing design
records keep their paths, status and authority.

## Scope

Use an RFC for a change to syntax, typing, contracts, proofs, ownership,
erasure, interoperability or the trust model. Later changes to this
process also need an RFC. Refactoring, diagnostic wording, performance
work and tooling that change no language meaning do not.

The initial installation of this machinery is authorized by the owner's
request to adopt it. It changes no language rule or existing decision.

## Status

| Status | Meaning |
|---|---|
| `draft` | Being written or awaiting adversarial review |
| `proposed` | Complete and reviewed; ready for the owner's decision |
| `accepted` | The owner decided to accept it; its rules bind |
| `rejected` | The owner decided against it; retained for its reasoning |
| `superseded` | An accepted RFC replaced by the RFC on its `Superseded by` line |

Only the owner decides acceptance or rejection. An agent records that
decision only when asked. Merging a document still marked `proposed` does
not accept its semantics. Accepted and rejected records are immutable;
an accepted record may only gain a supersession status and replacement.

## Workflow

1. Copy [0000-template.md](0000-template.md) to `NNNN-slug.md`, using the
   next unused four-digit number. `0000` belongs to the template. Concurrent
   proposals may collide; the later PR renumbers before merge.
2. Start with programs users would write, alternatives and interactions.
   Add a decision issue in `issues/`, name it on the RFC's `Issue` line,
   and regenerate `QUESTIONS.md`. The issue is the owner's decision queue;
   the RFC is the detailed proposal.
3. Include the proposed rules and boundary examples in the same design PR.
   List every added or changed rule and its example paths in `## Rules`.
   Newly proposed rules live in a clearly marked proposed section or
   chapter of `spec/`. A proposed revision to an existing rule is reviewed
   as a patch; the accepted version remains the one on the accepted branch
   until the owner decides. Do not implement a draft or proposed rule.
4. Examples use the outcomes the RFC proposes and identify it with
   `//~ rfc: NNNN`, or `rfc` in a package case. Those proposed outcomes
   become binding only when the RFC is accepted. Existing decided examples
   retain their protection; an RFC cannot quietly reinterpret them.
5. Run `cargo xtask check`, commit, then run `cargo xtask pr-check --base
   origin/main` from `compiler/`. A fresh session reviews the proposal
   adversarially using the review playbook. Address its findings before
   changing `draft` to `proposed`. A separate review agent may perform
   this fresh review; it must not have written the proposal.
6. The owner decides. On acceptance, record `accepted`, update the
   changelog and any trust entries, and close the decision issue as
   instructed. A rejected proposal keeps its rationale, but removes its
   unaccepted rules and examples. Implementation follows in build PRs.

An unresolved choice is a decision issue, not an implicit implementation
choice. A proposal may recommend one option and make the consequence of
accepting that option precise. Every other unresolved choice lists what
it blocks. Acceptance does not settle questions explicitly left open.

## Traceability and checks

`cargo xtask rfcs` lists the numbered records. `cargo xtask context <rule>`
shows a rule's latest live RFC and status alongside its examples and issues.
`cargo xtask check` validates numbers, titles, statuses, issue references,
supersession targets, rule ownership and example citations. Proposed rules
need examples; a missing acceptance/rejection pair produces a warning and
needs an explanation in the RFC. A check of an artifact's structure is not
an execution of its example.

Single-file examples use [litmus/](../../litmus/README.md). Package
boundaries use [litmus-packages/](../../litmus-packages/README.md), whose
virtual trees and expected verdicts are design fixtures until a runner
implements the relevant stage. Never report them as compiler-tested.
An explicit per-file `unparsed` reason in that format holds new RFC syntax
until a parser build exists; checks and context report it as pending.

An RFC that renames rules lists each old identifier beside its new one in
a `## Renamed rules` table of two columns. The new identifier inherits the
old one's standing, so a rule renamed from the legacy inventory needs no
Rules row, and the old identifier may not remain in the specification. An
RFC that changes a rule's words and not its meaning lists the rule in a
`## Reworded rules` table of one column. Neither section is required.

`pr-check` requires added and changed spec rules to be listed in an RFC
changed in that PR, in its Rules, Renamed rules or Reworded rules, protects decided RFCs, and reports changes to package
example expectations. It preserves the existing design/build separation;
`compiler/xtask/` remains tooling, not language implementation.
An `expectation-change` label permits reported expectation changes in CI
through `--allow-expectation-changes`; structural guards still run and
still fail. New or newly accepted RFCs have their references checked at
acceptance, before they become immutable history.

## Migration

[legacy-rules.txt](legacy-rules.txt) freezes the rule IDs present at
`c6592da`, immediately before adoption. Their existing authority and open
decision issues are unchanged. This is an inventory, not a retroactive
acceptance and not a list to append to. `pr-check` rejects edits to it once
it exists on the base branch. Every later rule requires an RFC, and every
later change to a legacy rule requires a new RFC as well.

Existing accepted records and proposals are not renamed or silently
accepted. A substantive revision of a legacy proposal moves forward as a
numbered RFC with a link to its predecessor; its old record stays in place.
Historical accepted RFC rows may name rules or examples retired later;
their history is preserved rather than rewritten.

## Origin

The process is adapted from Locus's RFC discipline at
[47e1184](https://github.com/nikhilgarg28/locus/tree/47e11845938edaa9608f969ed99e8776f08ee903/design/rfcs).
Proverb keeps explicit owner acceptance, its existing decision queue and
its model-first implementation order. It adds a legacy inventory because
its specification predates numbered RFCs.
