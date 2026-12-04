# Visibility of logical operation bodies while proving implementation laws

- **Kind:** decision
- **Status:** open
- **Blocks:** source implementations of dependent logical trait laws and proved generic max
- **Rules:** `gen.trait.default.contract`, `gen.trait.contract`, `logic.fn.opaque`, `core.check.generic-logic`, `mod.check`, `mod.signature`

## Question

The current proposal is [RFC 0008](../design/rfcs/0008-explicit-logical-unfolding.md):
a common implementation context and explicit, scoped logical unfolding. Earlier
options below explain the discussion; they have not been accepted.


May a supplied implementation law use that implementation's logical operation
bodies while constructing its checked witness, before the witness is sealed?

For example, a trait declares a logical relation `le` and a law returning
`@(Self::le(a, a))`. An implementation for `u32` defines `le(a, b)` as `a <= b`.
A proof of reflexivity can use the checked definition of that relation, but
cannot establish it from the opaque signature `le: Nat -> Nat -> Prop` alone.

The existing trait rule says a caller knows only the declared contract and
never the body, even when it defines the method itself. The general rule for
logical functions allows same-file body visibility; it does not explicitly
exempt implementation-law checking from the stronger trait rule. G1 requires
checked laws but does not settle this visibility boundary. G2 retains exact
source signatures and does not authorize exporting stronger contracts.

## Current decision status

The owner agreed with the rest of RFC 0008, then requested module wording for
free logical helpers and asked for child modules to qualify. The revised rule
uses the defining module and descendants for both free helper access and
implementation bodies; implementations additionally require the same canonical
receiver constructor. The direction is downward only, not reciprocal parent or
sibling access. All openings remain explicit and normal visibility still applies.

The wording does not prescribe file-private defaults. It is expressed against
resolved module ancestry and the language's ordinary visibility rules, to align
with the parallel Rust-like organization work. PR #57's current O4 recommendation
explicitly excludes descendant unfolding; that overlapping proposal needs this
same decision before integration. We do not rewrite the owner's parallel branch.

The revised direction is proposed for review, not a claim that the complete
RFC has been implemented. No parent/sibling body grant, inherited-default
transparency or cross-crate ancestry is inferred. Compiler reconciliation
continues separately in PR #59.

## Options

A. Permit a supplied implementation law to use previously checked logical
operation definitions from that same implementation during witness admission.
Check dependencies and totality before sealing; never assume the law being
proved. Callers, generic bodies and trait defaults still use only declared
contracts and laws. This permits ordinary relation/law implementations with
no runtime work or added trust, but adds an explicit source-proof visibility
exception. This is the recommendation.

B. Keep trait operations opaque even to implementation laws. Such a law must
follow solely from the declared interface. This keeps the visibility rule
uniform but the example cannot be implemented as written. A separately
approved explicit operation/witness construction mechanism or richer declared
contracts would be required for ordinary relation/law implementations; neither
is silently introduced by this option.

An ordinary dependent kernel pair can soundly contain an operation and a proof
about it. That fact does not itself authorize the source visibility exception.
The generic-core build can continue model, signature and independent pipeline
work while this source-proof choice is pending.

## Scope clarification under discussion

The owner has asked about folding, implementations outside the type's module,
and default bodies; no option has been accepted. The narrower recommendation
for A is:

- Permit definition conversion in both directions for already checked logical
  operations explicitly supplied by the same trait implementation. This is
  available while establishing that implementation's declared laws and method
  contracts, including a runtime comparison's agreement with its logical
  relation. It grants no logical interpretation of a runtime function body.
  General rewriting with propositional equalities still follows `logic.eq.use`
  and `logic.rewrite`; this proposes no automatic rewriting of arbitrary facts
  and no new fold/unfold syntax. Generic implementations are checked with
  their parameters abstract and their declared bounds only; operations reached
  through those bounds stay opaque.
- Tie this permission to the exact implementation being checked, not every
  method on its receiver or every declaration in its file/module/package.
  It grants no field, name or helper-body visibility. Ordinary logical helper
  visibility remains file-based under `logic.fn.opaque`; an ordinary helper
  checked separately does not inherit its caller's implementation privileges.
- Keep calls through generic bounds and trait defaults abstract. A default
  cannot unfold another overridable default: a supplied implementation may
  replace it. Required contracts and previously established laws remain usable;
  no law may assume itself or a cyclic witness while being established.
- Keep an inherited default opaque even when checking a particular
  implementation, including when an explicitly supplied operation calls it.
  Forwarding through a local definition does not reopen an opaque dependency.
  An alternative would unfold the actual selected logical
  default with all overridden dependencies correctly bound. That is a broader
  proposal, not an automatic consequence of A: it introduces cross-file and
  possibly cross-package body dependencies and would require an explicit
  exception to `mod.signature`. A richer declared contract or an explicitly
  supplied local operation avoids that extra dependency at a boilerplate cost.
- Ordinary `impl Type` placement remains the defining package under N5;
  trait implementations remain in the module of the trait or type. Neither
  gains special access to the type's private fields. Other implementations for
  that type do not become transparent merely because the receiver is the same.
- A proof using a permitted body must be invalidated when that body changes,
  even if its signature does not. Thus A also requires a narrow exception to
  `mod.check`'s unconditional claim that a body change rechecks nothing else.
  Clients using only the unchanged declared contracts/laws keep signature-only
  checking; implementation proofs must be checked before their evidence is
  admitted. The existing ordinary same-file logical visibility rule also needs
  consistent dependency wording. None of this adds runtime state or trust.

## Log

### 2026-12-02, PR #59 implementation and owner discussion

Raised while implementing model-dependent logical interfaces. Independent
adversarial review found no accepted record or decided fixture settling the
exception. The existing accepted law/default example proves a closed fact and
does not unfold a trait operation. No source unfolding exception has been
implemented. The owner is asked to choose the admission boundary.

### 2026-12-03, owner follow-up on proof visibility

The owner requested examples and then asked about fold/unfold, implementations
outside the type's defining module, and inherited/default members. Recorded the
scope refinements above as proposals only. Reading `mod.check` and
`mod.signature` exposed the required local proof-dependency exception and the
additional dependency cost of inherited-default unfolding; fresh review
confirmed the latter. The question remains open and no opacity exception has
been enabled in either checker.

### 2026-12-03, explicit contexts requested by the owner

The owner requested a generalized context for inherent and trait implementations,
and an explicit operation that can diagnose unauthorized body access. RFC 0008
proposes a context keyed by declaring module and canonical receiver constructor,
with `unfold f(args);` on one captured application. It also makes ordinary
same-file logical unfolding explicit, retains opaque inherited defaults and
separate privacy, and records proof-body dependencies for invalidation.
All rules and fixture outcomes remain proposals. No acceptance or implementation
is recorded; the generic build must not implement them until the owner decides.


### 2026-12-03, RFC 0008 independent review

A fresh reviewer examined the proposed rules and 36 paper boundary cases.
Refined call obligations, named declaration selection, exact type/capture
identity, private helper closure and cache-test requirements; re-review found
no remaining design blocker. Marked the RFC proposed, not accepted. The owner
has not selected a context boundary or approved implementation.

### 2026-12-03, owner agrees with the rest and questions file scope

The owner asked why ordinary free logical helpers are restricted to their file
rather than their module, said "The rest of it looks good", and asked whether
this is a separate PR. Recorded agreement with the rest of the presented
proposal and kept the helper boundary open. Explained that file scope was
inherited from the prior rule, not required for soundness; recommended module
scope with ordinary visibility and explicit dependency tracking. Design PR #65
is separate from generic implementation PR #59. No module-scope rule or fixture
outcome has been substituted without the owner's answer.

### 2026-12-03, module wording and descendants

The owner asked whether child modules qualify and requested module instead of
file wording while preparing Rust-like code organization in parallel. Revised
free helpers to module/descendant scope and described implementation access as
same receiver plus downward module ancestry. Parent/sibling permission is not
introduced. Updated only this proposal, neutralized assumptions about default
private visibility, added child/grandchild/sibling controls and changed the
proposed cross-file free-helper outcome to accept. The earlier exact-module and
file-only proposals remain in the history above. No existing accepted example
is changed by this revision. PR #57's O4 has the narrower competing wording and
must be reconciled before integration. The RFC remains proposed pending review
of this precise revised boundary; no implementation has been made.

### 2026-12-03, descendant revision review

Independent re-review found no remaining material issue in the directional
ancestry rule and 44 cases, followed by review of three additional import-alias
cases. All 47 cases are paper requirements. Current-main repository validation
reports zero errors and the pending-syntax/coverage warnings. Cross-crate and
re-export integration remains explicitly pending with the organization proposal;
no semantic execution or compiler support is claimed.

### 2026-12-03, implementation authorization and proof-producing refinement

The owner declared #65 tentatively final and authorized #59 to proceed assuming
acceptance, with #65 merged first. They then selected proof-producing unfolding
expressions and authorized updating RFC and implementation. Revised the source
form to `unfold!(call)`, returning a regular `===` proof with no ambient effect;
ordinary rewrite and equality lemmas supply its uses. The separate
`unfold-proof-result.md` decision is closed by that selection. The full RFC
remains proposed; this records implementation authorization without asserting
formal acceptance or completion of the compiler work.
