# RFC 0047: The `linear` procedure

- **Status:** accepted
- **Issue:** issues/linear-procedure.md
- **Supersedes:** none

## Summary

This RFC states what the hole procedure `linear` (`logic.hole.linear`)
decides, how far it searches and what proof it writes. Before it, the rule
said that `linear` "decides linear arithmetic over `Int` and `Nat` with the
propositional connectives", which has no bound and would grow toward an
SMT solver. The owner chose a narrow, bounded procedure (2026-12-10 01:54Z):

- the facts are found by reach from the goal's atoms;
- the only case splits are on `!=` and `Nat` subtraction;
- the method is Fourier–Motzkin with integer tightening;
- the result is a certificate that the kernel checks with a handful of
  prelude lemmas.

The procedure is not trusted. This RFC records that decision; the build
follows in the elaboration PR (#126).

## Motivation

Contracts on indices and lengths need small linear steps that no single
fact states. For example, `get(rest, i - 1)` needs `i - 1 < len(rest)` from
`i < len(rest) + 1` and `i != 0`. Writing each such step by hand is noise,
and an unbounded procedure costs compile time and becomes unpredictable.

## Design

See `logic.hole.linear` and its sub-rules in `spec/05-logic.md`. In short:

- **Terms.** Numerals, atoms, `+`, `-` and numeral products. Everything
  else is an atom, compared as written once numerals are evaluated.
- **Facts.** The closure from the goal's atoms over the comparisons in
  scope, plus `0 <= x` for `Nat` atoms. At most 64 facts and 64 atoms
  (amended 2026-12-24; 32 of each as accepted).
- **Splits.** On `!(a === b)` and on `Nat` `a - b`. At most 3 splits.
- **Method.** Omega's equality step (gcd check, then substitution through a unit coefficient), then Fourier–Motzkin with gcd tightening; no dark or grey shadows, as Lean's `omega` also does without them. At most 256 rows. Complete
  over the rationals with tightening. Refutations that need the omega
  test's shadows are not found.
- **Certificate.** Each fact is restated in a `Nat` normal form
  `Σ c·x + a <= Σ d·x + b` by normal-form lemmas. The facts are combined
  with numeral multipliers and tightened with checked quotients. The result
  is refuted by `Lin.farkas`, because atoms are non-negative.
- **Never.** No opening of definitions, library lemmas, quantifiers,
  products of atoms, or `||`/`==>` facts.
- **Failure.** The error names the goal, lists the facts considered, says
  why it stopped (a named cap was reached; non-linear terms were read as
  atoms; an inexact elimination would need integer case splits; or the
  facts do not imply the goal) and suggests `by`. The caps are generous:
  ordinary code should not reach them.

## Rules

| Rule | Examples |
|---|---|
| `logic.hole.linear` | `litmus/logic-hole/linear-nonlinear.reject.prvb` |
| `logic.hole.linear.goal` | `litmus/logic-hole/linear-tightening.accept.prvb` |
| `logic.hole.linear.facts` | `litmus/logic-hole/linear-multi-hop.accept.prvb`, `litmus/logic-hole/linear-pow-numerals.accept.prvb` |
| `logic.hole.linear.split` | `litmus/logic-hole/linear-nat-sub-split.accept.prvb`, `litmus/logic-hole/linear-ne-split.accept.prvb` |
| `logic.hole.linear.method` | `litmus/logic-hole/linear-combination.accept.prvb`, `litmus/logic-hole/linear-tightening.accept.prvb`, `litmus/logic-hole/linear-omega-shadow.reject.prvb` |
| `logic.hole.linear.certificate` | `litmus/logic-hole/linear-combination.accept.prvb` |
| `logic.hole.linear.never` | `litmus/logic-hole/linear-no-unfold.reject.prvb`, `litmus/logic-hole/linear-implies-fact.reject.prvb` |
| `logic.hole.fact` | `litmus/logic-hole/or-fact-cases.accept.prvb`, `litmus/logic-hole/constructor-facts.accept.prvb` |
| `logic.hole.linear.fail` | `litmus/logic-hole/linear-nonlinear.reject.prvb` |
| the limit of 64 atoms (`logic.hole.linear.facts`) | `litmus/logic-hole/linear-64-atoms.accept.prvb`, `litmus/logic-hole/linear-65-atoms.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. |
| Contracts, logic and proofs | Holes prove more linear steps. Facts must still be in scope; nothing is opened. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | None. Proofs are erased. |
| Modules, compilation and caching | Bounded cost per hole; the caps bound compile time. |
| C interoperability | None. |
| Diagnostics | A failed hole lists the facts `linear` considered and the reason it stopped. |
| Trust model and Lean model | The certificate is checked by both kernels. The normal-form and Farkas lemmas are proved in Lean and exported to the prelude. The search is untrusted. |

## Alternatives

- **The previous unbounded wording**, i.e. propositional structure plus
  arithmetic. Rejected: it is an SMT solver in scope and cost.
- **Difference constraints only** (the first cut, b2b49008). These are
  cheap but miss sums of two atoms and multipliers.
- **The full omega test with shadows.** Complete over the integers, at the
  cost of exponential case splits. Deferred (issue D2).
- **A trusted solver without certificates.** Rejected: only checking is
  trusted.

## Prior art

Lean 4's `omega` (a decision procedure, with proofs by reflection), Pugh's
omega test, and Dafny's and Verus's use of Z3 for linear integer
arithmetic. Unlike those, this procedure reads no boolean structure and
stops at fixed caps.

## Unresolved questions

- D2, the omega shadows: decided 2026-12-10, not searched for now; the
  failure says when they would have been needed. Optimization later.
- D3, order of work: `Nat` first, then signed `Int` atoms.
