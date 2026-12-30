# Proof-valued explicit logical unfolding

- **Kind:** decision
- **Status:** closed
- **Closed by:** owner decision in the 2026-12-03 conversation: proof-producing expression, update RFC and implementation
- **Blocks:** final source form and scope semantics of RFC 0008 explicit unfolding
- **Rules:** `logic.unfold.application`, `logic.unfold.scope`, `logic.unfold.privacy`, `logic.unfold.checked`, `logic.eq.use`, `logic.eq.replace`

## Question

Should `unfold f(args)` produce an ordinary equality proof, with rewriting
requested separately, instead of installing an equation for the rest of the
enclosing block?

The owner authorized PR #59 to proceed assuming PR #65 will be accepted, with
#65 merged first. The current build implements #65's statement-based opening.
The owner subsequently suggested returning a regular proof object usable by
ordinary rewriting helpers. This record retains that refinement and the owner's later selection. It does
not withdraw the earlier implementation authorization.

## Accepted direction

The owner selected expression-only unfolding and authorized its implementation.
The spelling is `unfold!(call)`, a built-in expression usable directly as a
rewrite proof. Existing access rules remain. The options below retain the
reasoning; the appended log records the choice.

## Original proposal

Proposed syntax, not an implementation claim:

```proverb
logic fn next(n: Nat) -> Nat { n + 1 }
logic fn next_is_larger(n: Nat) -> @(next(n) > n) {
    let h = unfold next(n); // @(next(n) === (n + 1))
    rewrite next(n) => n + 1 using h;
    _
}
```

The result is a proof of logical equality `===`, at the call's result type,
between the exact checked application and one instantiated outer body layer.
It is neither overloaded `==` nor an assertion that the returned proposition
holds. For a function returning Prop it proves equality of propositions;
ordinary equality transport can use it without adding propositional
extensionality or a new trusted principle. Nested named calls remain opaque.

All existing call obligations, resolved declaration/implementation identity,
captured argument versions, totality, dependency checks and context access
rules apply before producing the proof. A body access error remains located
at `unfold`. Producing the equation does not install a comparison rule or make
an unrelated proof hole rewrite automatically; `logic.eq.use` continues to
govern ordinary use of known equalities.

The proof may be named, passed to helpers, composed, reversed with `sym`, or
returned under ordinary proof and signature rules. No separate primitive
`fold` is needed. The existing `rewrite ... using h` supplies lexical rewrite
scope. An equation that leaves the original block remains valid; it grants no
right to obtain another equation or inspect another body. Deliberately
exporting a body equation requires a valid public signature, including all
names in that signature. Source privacy is not widened. An equation concerns
its captured arguments; equalities relating other captures may be used through
the ordinary explicit proof rules, not by treating different versions as the
same capture. Proof-body dependencies remain tracked and proofs erase.

## Options

A. Return only the ordinary equality proof, with no ambient comparison change.
This is recommended: obtaining a fact and choosing how to use it are separate,
and the existing equality/rewrite rules define the rest. It adds some explicit
boilerplate and requires revising #65's source examples and #59's source
elaboration. The current build already constructs checked equality evidence
internally, so its kernel mechanism can be reused without new trust.

B. Keep #65's block-scoped statement and optionally add a proof-valued form.
This preserves shorter existing examples but retains two ways to request an
opening's effect, and requires a precise distinction between them. The owner subsequently selected A. No new shorthand, automatic rewrite search
or wildcard body revelation is inferred from that selection.

## Log

### 2026-12-03, owner follow-up while implementing PR #59

The owner suggested sharpening unfolding to return a regular proof of the
call's equivalence to its expanded body, usable by ordinary helpers. Examined
RFC 0008, `logic.eq.use`, `logic.rewrite`, and the implemented checked pointwise
equations. Recommended proof-producing-only `unfold` with explicit rewriting
and ordinary symmetry for folding. Recorded the question without changing
the proposed rules, fixture expectations or implementation while awaiting the
owner's selection. Independent generic pipeline work remains authorized.

### 2026-12-03, owner selects the expression and authorizes reconciliation

The owner requested an expression such as `unfold!(next(n))`, explicitly usable
in `rewrite next(n) => n + 1 using unfold!(next(n));`, asked that `===` be checked
for validity and ergonomic rewrite/substitution use, and authorized updating
both RFC #65 and build #59 while continuing generic implementation. Adopted the
expression-only direction and the suggested built-in spelling. No general macro
system is introduced. Logical equality already supports substitution and
rewriting at ordinary logical types and Prop; generated equations are checked
against their definitions, not justified by a new extensionality axiom.

### 2026-12-03, independent expression-form review

An independent reviewer examined all 56 paper cases and the revised rules.
Fixed the abstract-dispatch case so it asks for an otherwise trivial result,
and clarified that existing linear equal-atom reasoning remains available.
No remaining material design blocker was reported. The reviewer independently
checked Prop equality, reversal, transport and composition against Lean 4.36;
the resulting examples have no axioms and an equation cannot be used as a proof
of the returned proposition. These checks establish the mechanism, not semantic
execution of all source fixtures or source-to-core preservation. Repository
validation reports 547 rules, 362 examples, 101 issues, zero errors and two
existing warning categories. New expression syntax remains marked pending in
this design branch; implementation lives separately in #59.
