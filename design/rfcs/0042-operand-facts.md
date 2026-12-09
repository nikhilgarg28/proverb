# RFC 0042: facts of the left operands of `&&`, `||` and `==>`, and their names

- **Status:** proposed
- **Issue:** issues/operand-facts.md
- **Supersedes:** none

## Summary

`logic.facts.flow` says that the right operand of `&&` is checked
knowing the left is true, and the right operand of `||` knowing it is
false. On 2026-12-09 the owner confirmed that rule, Dafny's, for the
proofs the checker finds, and extended it to `==>`: in `a ==> b`, `b` is
checked knowing `a`. That fact has no name today. The owner asked that
it be nameable, as `if h: c` names a condition (`ops.match.named`) and
RFC 0039 names `let` links.

This RFC revises `logic.facts.flow` to cover `==>` and adds one form,
`(h: c)`, a name on a condition. Written as an operand of a chain of
`&&`, of `||` or of `==>`, it binds `h` in the later operands of that
chain: to a proof of `c` for `&&` and `==>`, and to a proof of `!c` for
`||`. Accepting it authorizes the two rules and their examples. Nothing
here is implemented; the examples are design fixtures and have not run.

## Motivation

```
fn pick(v: &[u32], i: usize) -> u32 needs(@(i < v.len())) { v[i] }

fn f(v: &[u32], i: usize) -> bool {
    i < v.len() && pick(v, i) > 0          // the hole finds i < v.len()
}
```

The search finds the proof because the left operand is a known fact. A
user who wants to pass it explicitly, as `pick(v, i)#(h)`, or who needs
it where search does not look (an argument of a lemma, or a proof made
stable against changes in what search finds) has nothing to name. The
ways around it today restate the fact (`prove!(i < v.len())`) or change
the shape of the condition (`if h: i < v.len() { pick(v, i)#(h) > 0 }
else { false }`).

std's integer contracts are the first users, for example
`self > 0 ==> r < 32 && pow2(32 - r - 1) <= self` in `std/prim.prvb`,
where `32 - r - 1` is an `Int` converted to a `Nat` with a proof that
uses `r < 32`.

## Design

```
fn f(v: &[u32], i: usize) -> bool {
    (h: i < v.len()) && pick(v, i)#(h) > 0                    // h: @(i < v.len())
}
fn g(x: u32) -> bool {
    (h: x == 0) || inverse(x)#(h) > 1                          // h: @(!(x == 0))
}
logic fn bounded(x: Nat, y: Nat) -> Prop {
    (h: y > 0) ==> ratio(x, y)#(h) <= x                        // h: @(y > 0)
}
fn k(v: &[u32], i: usize) -> bool {
    v.len() > 0 && (h: i < v.len()) && pick(v, i)#(h) > 0      // a middle operand
}
fn m(v: &[u32], o: Option<usize>) -> u32 {
    if let Some(i) = o && (h: i < v.len()) && pick(v, i)#(h) > 0 { 1 } else { 0 }
}
```

**Chains.** A chain is a maximal run of one operator, `&&`, `||` or
`==>`, read without regard to its associativity: `a && b && c` is one
chain of three operands, and so is `a ==> b ==> c`. A parenthesized
operand is a chain of its own, so `(a && b) && c` has the operands
`(a && b)` and `c`. The operands of a tighter operator are inside one
operand: in `a || b && c` the `||` chain has the operands `a` and
`b && c`. The links of an `if` or `while` condition (`ops.match.if-let`)
are a chain of `&&` whose operands may be `let` links.

**The revised flow rule.** Every operand of a chain is checked knowing
the operands before it: true for `&&` and `==>`, false for `||`. For
`==>` this is new text; it is what the owner chose and what Dafny does.

**Syntax of a name.** `( name : expr )` is a named condition. `name` is
a single identifier: no `_`, no `mut`, no pattern. The parentheses are
the form and are always written. A named condition is allowed only as
an operand of a chain, other than its last, or as a test link of an
`if` or `while` condition other than its last. Anywhere else it is an
error ("a name on a condition goes on an operand of `&&`, `||` or `==>`
that has a later operand"): alone, as the last operand, under `!`, as an
operand of `<==>` or a comparison, or with more parentheses around it
(`((h: c)) && d`). Proverb has no type ascription on expressions, so
`(x: T)` has no other meaning in expression position.

**Scope.** `h` is in scope in every later operand of its chain,
everything inside them included, and nowhere else: not in earlier
operands, not after the chain, and not in the branch of an `if` or the
body of a `while` whose condition contains it. `if g: (h: c) && d { .. }`
names the whole condition `g` for the branch, as today. A `let` link's
bindings still reach the branch; a name on a test link does not. A name
is an ordinary local, so a later binding of the same name hides it.

**Meaning.** `h` is a proof of exactly `c` (for `&&` and `==>`) or of
`!c` (for `||`), with `c` as written. A comparison chain names its
conjunction, as `if h: 0 <= i < n` does (`ops.compare.chain`). In
run-time code `c` is a `bool` and gives its proposition as a condition
does (`logic.facts.flow`). Passing `h` where another proposition is
expected follows the existing rules for proof arguments.

The name changes neither the value nor the proposition: the
proposition of `(h: c) && d` is `c && d`, and evaluation still
short-circuits. The name is erased. For `||`, a proof of `c || d` built
from `d` checked under `!c` needs `c` to be decided: a run-time `bool`,
a comparison, or any proposition the logic can decide. Whether
undecided propositions may be named this way is decision F4.

## Rules

| Rule | Examples |
|---|---|
| `logic.facts.flow` | `litmus-packages/operand-facts/unnamed-and-after.reject.json`, `litmus-packages/operand-facts/unnamed-and-later-operand.accept.json`, `litmus-packages/operand-facts/unnamed-implies.accept.json`, `litmus-packages/operand-facts/unnamed-or.accept.json` |
| `logic.facts.flow.named` | `litmus-packages/operand-facts/named-alone.reject.json`, `litmus-packages/operand-facts/named-and.accept.json`, `litmus-packages/operand-facts/named-chain.accept.json`, `litmus-packages/operand-facts/named-implies.accept.json`, `litmus-packages/operand-facts/named-in-contract.accept.json`, `litmus-packages/operand-facts/named-last.reject.json`, `litmus-packages/operand-facts/named-let-chain.accept.json`, `litmus-packages/operand-facts/named-middle.accept.json`, `litmus-packages/operand-facts/named-not-in-branch.reject.json`, `litmus-packages/operand-facts/named-or-nested.accept.json`, `litmus-packages/operand-facts/named-or.accept.json`, `litmus-packages/operand-facts/named-other-operator.reject.json`, `litmus-packages/operand-facts/named-under-not.reject.json`, `litmus-packages/operand-facts/named-wildcard.reject.json` |

`litmus/logic-facts/short-circuit-fact.accept.prvb` already covers `&&`
without a name and is unchanged.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `h` is typed `@c` or `@(!c)`. No new types. |
| Contracts, logic and proofs | Allowed in contracts and logic bodies. Elaboration lowers `a && b`, when `b` has proofs to find or names `h`, with `a` as a binder over `b`; the name is that binder. The proposition is still `a && b`. |
| Ownership and permissions | None: proofs are duplicable. |
| Erasure and runtime behavior | None: the name is erased, and evaluation and short-circuiting are unchanged. |
| Modules, compilation and caching | None. |
| C interoperability | None. |
| Diagnostics | A name on a condition in a place it is not allowed is a new error. An out-of-scope use is the existing "nothing named `h` is in scope". |
| Trust model and Lean model | The Lean reference parser and checker model the form with the build. |

## Alternatives

- **No syntax; restate with `prove!(c)`** in the later operand. Works
  today, but restates the fact and depends on search, which a name avoids.
- **Rewrite as `if h: c { d } else { false }`.** Works today; verbose,
  and in a contract it changes the proposition's shape.
- **Name after the operator, `c &&[h] d`.** Puts the name away from the
  fact it names, unlike `if h: c`.
- **`h: c && d` without parentheses.** Ambiguous with `if h: c && d`,
  which names the whole condition.
- **Scope over the immediate right operand only.** Follows the grammar,
  but `(h: c) && d && e` would hide `h` from `e`, and `a && (h: b) && c`
  would be an error.

## Prior art

Dafny checks the right operand of `&&`, `||` and `==>` assuming what
short-circuit evaluation guarantees, without naming it. Lean's dependent
`if` (`if h : c then .. else ..`) names a condition for its branches;
this RFC uses the same `name : condition` shape for operands. F* and
Liquid Haskell treat `&&` refinements as path conditions, unnamed.

## Unresolved questions

The decisions are in [issues/operand-facts.md](../../issues/operand-facts.md):
F1 spelling, F2 scope, F3 `==>`, F4 undecided propositions under `||`.
Each has a recommendation. The build order after acceptance is: the
parser and its Lean model, then resolution and typing (Lean reference
first), then elaboration with the binder. At each stage the fixtures
above move from `unparsed` to run cases.
