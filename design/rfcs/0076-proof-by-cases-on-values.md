# RFC 0076: Proof by cases on a value

- **Status:** proposed
- **Issue:** issues/proof-by-cases-on-values.md
- **Supersedes:** none

## Summary

The programmer decides where to split on a value. A proof hole can
use a constructor already fixed by the context. It cannot try all
constructors to prove a common conclusion. Core retains dependent
`cases` for checking explicit case analyses.

## Motivation

Suppose a function promises a result of 1 for `Left` and 2 for `Right`.
Both results are at most 2. To establish that bound from the conditional
promise, the programmer can match on the direction and leave the local
proofs to search. A function can also expose the bound directly with
`gives` so every caller can reuse it.

## Design

**Known constructors** (`logic.hole.fact`). A sameness equation or the
current arm of a written match fixes a constructor. Search can then read
a matching fact at that constructor, including facts about its payload.
The refinement is local to the arm. An ordinary comparison does not
authorize substitution. When the constructor is unknown, search leaves
the obligation to the programmer. This rule does not change existing
reasoning about disjunctions or booleans.

When `replace` returns an option previously known to be `Some`, its
`None` arm is impossible. This requires reasoning about the snapshot
before replacement. Its `gives` clause identifies the returned model with
the original in one step. For a written union match, Core requires the
snapshot tag and the caller supplies the corresponding model predicate.
An identity proof at each arm of that same tag test can bridge the two
representations without invoking search on any arm.

An opaque predicate such as `is_full()` still
requires the programmer to expose the relevant fact.

**Dependent `cases`** (`core.syntax.terms`). `cases t : R {a1, .., an}`
eliminates `t`, a snapshot of an enum, into `R`, a function of the enum's
snapshots to types; each arm is a function of its variant's payload to
`R` at the snapshot made of it, and the analysis is of type `R t`. The old
form is the case `R = fun _ => A`. `R` may be a family of propositions,
which makes the analysis a proof. In the snapshot encoding it lowers to
`Bool.rec` whose motive is `b ↦ Π(p: fam b), R ⟨b, p⟩`; arms agree with
their case by `PSigma`/`PUnit` eta.

## Rules

| Rule | Examples |
|---|---|
| `logic.hole.fact` | `litmus/logic-hole/match-value-cases.accept.prvb`, `litmus/logic-hole/match-value-case-fails.reject.prvb` |
| `logic.eq.use` | `litmus/logic-hole/snapshot-cases.accept.prvb`, `litmus/logic-hole/snapshot-cases.reject.prvb` |
| `core.syntax.terms` | `litmus/logic-hole/snapshot-cases.accept.prvb`, `litmus/logic-hole/snapshot-cases.reject.prvb` |

The kernel tests also reject a proof for another variant and a family
of propositions placed at the sort of types.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. |
| Contracts, logic and proofs | Search uses the facts of a known arm. The programmer supplies any required case analysis. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | None: proofs and `cases` on snapshots are erased. |
| Modules, compilation and caching | No speculative branch contexts or split budget. |
| C interoperability | None. |
| Diagnostics | An unproved hole still reports P0312. |
| Trust model and Lean model | `cases` changes in the Lean kernel model first; the Rust checker mirrors it and the exported corpus is compared. Search proofs stay checked by the kernel. |

## Alternatives

- Automatically enumerate variants. Even with a depth limit of three,
  three independent ten-way matches can require a thousand leaves.
  A branch budget would also make success depend on search order.
- Keep `cases` non-dependent and prove a variant's case with an equation
  carried into each arm (`t === C(..)`): it needs a separate equality
  proof per arm, and the core would restate what the dependent eliminator
  gives directly.

## Prior art

Lean's and Coq's `cases`/`destruct` tactics split a value and rewrite the
hypotheses that mention it; dependent elimination (`rec` with a motive) is
the standard eliminator of inductive types in both.

## Unresolved questions

P3 remains separate. This RFC leaves the rules for `linear` unchanged.
