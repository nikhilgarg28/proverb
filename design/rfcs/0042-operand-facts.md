# RFC 0042: naming the fact the left operand of `&&` and `||` gives

- **Status:** draft
- **Issue:** issues/operand-facts.md
- **Supersedes:** none

## Summary

`logic.facts.flow` already says that the right operand of `&&` is
checked knowing the left is true, and the right operand of `||` knowing
it is false. On 2026-12-09 the owner confirmed that rule, Dafny's, for the
proofs the checker finds as well: a hole in `b` of `a && b` may use `a`.
That fact has no name today, which breaks the standing principle that
every fact the checker uses implicitly can be named by the user.

This RFC adds one form, `(h: c)`, a name on a condition. Written as the
left operand of `&&`, `||` or `==>`, it binds `h` in the later operands:
to a proof of `c` after `&&` and `==>`, and to a proof of `!c` after `||`.
It follows `if h: c` (`ops.match.named`) and the named `let` forms of
RFC 0039: the name goes before the condition. Accepting it authorizes
the rule `logic.facts.flow.named` and its examples. Nothing here is
implemented; the examples are design fixtures and have not run.

## Motivation

```
fn pick(v: &[u32], i: usize) -> u32 needs(@(i < v.len())) { v[i] }

fn f(v: &[u32], i: usize) -> bool {
    i < v.len() && pick(v, i) > 0          // the hole finds i < v.len()
}
```

The search finds the proof, because the left operand is a known fact.
A user who wants to pass it explicitly, as `pick(v, i)#(h)`, or who
needs it where search does not look (as an argument of a lemma, or to
make a proof stable against a change in what search finds) has nothing
to name. Today's ways around it are clumsy: restate the fact with
`prove!(i < v.len())`, or rewrite the condition as
`if h: i < v.len() { pick(v, i)#(h) > 0 } else { false }`.

std's integer contracts are the immediate case (36 sites, for example
`self > 0 ==> r < 32 && pow2(32 - r - 1) <= self`, where `32 - r - 1` is
an `Int` converted to `Nat` with a proof that uses `r < 32`).

## Design

```
fn f(v: &[u32], i: usize) -> bool {
    (h: i < v.len()) && pick(v, i)#(h) > 0                 // h: @(i < v.len())
}
fn g(x: u32) -> bool {
    (h: x == 0) || inverse(x)#(h) > 1                       // h: @(!(x == 0))
}
logic fn bounded(x: Nat, y: Nat) -> Prop {
    (h: y > 0) ==> ratio(x, y)#(h) <= x                     // h: @(y > 0)
}
fn k(v: &[u32], i: usize) -> bool {
    (h: i < v.len()) && pick(v, i)#(h) > 0 && pick(v, i)#(h) < 9
}
```

**Syntax.** `( name : expr )` is a named condition. It is allowed only
as the first operand of a chain of `&&`, of `||`, or as the left operand
of `==>`, with the parentheses always written. Anywhere else, including
a right operand, it is an error ("a name on a condition goes on the left
operand of `&&`, `||` or `==>`"). Inside the parentheses there is a
single name; patterns are not allowed. Proverb has no type ascription on
expressions, so `(x: T)` in expression position has no other meaning.

**Scope.** In the chain `(h: c) && d1 && .. && dn`, which parses as left
associated `&&`s, `h` is in scope in every later operand `d1 .. dn`; the
same holds for a chain of `||`. It is not in scope across a different
operator: in `((h: c) && b) || d`, `h` is not in scope in `d`. It is not
in scope after the expression either, or in the branch of an `if` whose
condition contains it; `if g: (h: c) && d { .. }` names the whole
condition `g` for the branch, as today. A named condition is an ordinary
local, so a later binding of the same name hides it.

**Meaning.** `h` is a proof: of `c` after `&&` and `==>`, of `!c` after
`||`. `c` is a Boolean expression in run-time code and a proposition in
logical code, as for `if h: c`; a run-time `bool` gives its proposition
as a comparison does. The value of the whole expression is that of the
same expression without the name. The name is erased and changes no
evaluation: `&&` and `||` still short-circuit.

**Unnamed facts are unchanged.** `logic.facts.flow` stays as it is: every
later operand knows the left one, named or not, and the hole search may
use it.

## Rules

| Rule | Examples |
|---|---|
| `logic.facts.flow` | `litmus-packages/operand-facts/unnamed-and.accept.json`, `litmus-packages/operand-facts/unnamed-or.accept.json`, `litmus-packages/operand-facts/unnamed-and-later-operand.accept.json`, `litmus-packages/operand-facts/unnamed-and-else.reject.json` |
| `logic.facts.flow.named` | `litmus-packages/operand-facts/named-and.accept.json`, `litmus-packages/operand-facts/named-or.accept.json`, `litmus-packages/operand-facts/named-implies.accept.json`, `litmus-packages/operand-facts/named-chain.accept.json`, `litmus-packages/operand-facts/named-in-contract.accept.json`, `litmus-packages/operand-facts/named-not-in-branch.reject.json`, `litmus-packages/operand-facts/named-right-operand.reject.json`, `litmus-packages/operand-facts/named-alone.reject.json`, `litmus-packages/operand-facts/named-other-operator.reject.json` |

`logic.facts.flow` keeps its text; its examples are added so that the
owner's confirmation of it has boundary cases.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `h` is typed `@c` or `@(!c)`. No new types. |
| Contracts, logic and proofs | Allowed in contracts and logic bodies. In elaboration `a && b` with proofs in `b` lowers with `a` as a binder over `b` (`And a (a -> b)`), `a || b` with `!a` (agent 3's plan); the name is that binder. |
| Ownership and permissions | None: proofs are duplicable. |
| Erasure and runtime behavior | None: the name is erased, evaluation and short-circuiting unchanged. |
| Modules, compilation and caching | None. |
| C interoperability | None. |
| Diagnostics | A name on a condition anywhere but a left operand is a new error. An out-of-scope use is the existing "nothing named `h` is in scope". |
| Trust model and Lean model | The Lean reference parser and checker model the form with the build. |

## Alternatives

- **No syntax; restate with `prove!(c)`** in the right operand. Works
  today, but restates the fact and depends on search, which is what the
  name avoids.
- **Rewrite as `if h: c { d } else { false }`.** Works today; verbose,
  and in a contract it changes the proposition's shape.
- **Name after the operator, `c &&[h] d`.** Puts the name away from the
  fact it names, unlike `if h: c`.
- **`h: c && d` without parentheses.** Ambiguous with `if h: c && d`,
  which names the whole condition.
- **Scope only over the immediate right operand.** Simpler to state, but
  `(h: c) && d && e` would hide `h` from `e`, which reads wrongly.

## Prior art

Dafny checks the right operand of `&&`, `||` and `==>` assuming what
short-circuiting guarantees, without naming it. Lean's dependent `if`
(`if h : c then .. else ..`) names a condition for its branches; this
RFC uses the same `name : condition` shape for operands. F* and Liquid
Haskell treat `&&` refinements as path conditions, unnamed.

## Unresolved questions

The decisions are in [issues/operand-facts.md](../../issues/operand-facts.md):
F1 spelling, F2 scope over a chain, F3 whether `==>` takes it. Each has
a recommendation. Implementation sequence after acceptance: parser
(agent 1), resolution and typing (agent 2; Lean reference first),
elaboration lowering with the binder (agent 3), each with the fixtures
above turning from `unparsed` into run cases.
