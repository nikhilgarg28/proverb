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
`||`. A name on a link of an `if` or `while` condition or a match guard
also reaches the branch, body or arm, as a `let` link's bindings do, and
composes with `if g: c`, which still names the whole condition. Accepting it authorizes the two rules and their examples. Nothing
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
logic fn bounded(x: Nat) -> Prop {
    forall |y: Nat| (h: y > 0) ==> ratio(x, y)#(h) <= x        // h: @(y > 0)
}
fn k(v: &[u32], i: usize) -> u32 {
    if g: (h: i < v.len()) && v.len() > 1 {
        pick(v, i)#(h)                                         // h: @(i < v.len())
        + both(v, i)#(g)                                       // g: @(i < v.len() && v.len() > 1)
    } else {
        0                                                      // g: @!(..); h not in scope
    }
}
```

### Chains and what each operand knows

A *chain* is a maximal run of one operator, `&&`, `||` or `==>`, read
without regard to its associativity: `a && b && c` is one chain of three
operands, and so is `a ==> b ==> c`. A parenthesized operand is a chain
of its own: `(a && b) && c` has the operands `(a && b)` and `c`. A
tighter operator's expression is one operand: by `ops.precedence`,
`a || b && c` is the `||` chain `a`, `b && c`, and `(h: a) ==> b && c`
the `==>` chain `(h: a)`, `b && c`. The links of an `if` or `while`
condition and of a match guard (`ops.match.if-let`, RFC 0029) are a
chain of `&&` whose operands may be `let` links.

`logic.facts.flow` (as RFC 0028 revised it) gains: every operand of a
chain is checked knowing the operands before it, true for `&&` and
`==>`, false for `||`. For `==>` this is new text, as the owner chose;
Dafny does the same.

### A name on an operand

`( name : expr )` names a condition. `name` is one identifier: no `_`,
no `mut`, no pattern. The parentheses are the form. It is allowed as an
operand of a chain other than its last. Anywhere else it is an error, "a
name on a condition goes on an operand of `&&`, `||` or `==>` that has a
later operand": alone, as the last operand, under `!`, as an operand of
`<==>`, of a comparison or of any other operator, or inside extra
parentheses (`((h: c)) && d`).

`h` is a proof of exactly `c` for `&&` and `==>`, and of `!c` for `||`,
with `c` as written. A run-time `bool` gives its proposition as an `if`
condition does (`ops.match.named`, `b === true` for a plain `bool`). A
comparison chain names the conjunction of its links (`ops.compare.chain`).
Passing `h` where another proposition is expected follows the existing
rules for proof arguments.

### Scope

`h` is in scope in every later operand of its chain, everything inside
them included (closures and quantifier bodies too), and in no earlier
operand. After the chain it is out of scope, with one exception that
follows `let` links (F5):

- **A link of a condition reaches what the condition guards.** A name
  on a link of the top-level `&&` chain of an `if` condition is in scope
  in its then branch, of a `while` condition in its body, and of a match
  guard in its arm. That is where a `let` link's bindings reach, and
  every link is true there. It is not in scope in an `else` branch,
  after the `if`, or after the loop, where the links are not all known.
- A name inside a `||` chain, under parentheses, or in a non-top-level
  operand reaches no branch, since its fact is not known there:
  `if (h: a) || b { .. }` and `if b && ((h: a) && c) { .. }` do not bind
  `h` in the branch.

### Naming the whole condition and its links

`if g: c` names the whole condition (`ops.match.named`); a name on a link
names that link. The two compose: in `if g: (h: a) && b { X } else { Y }`,
`g` is `@(a && b)` in `X` and `@!(a && b)` in `Y`, and `h` is `@a` in
`b` and in `X` and is not in scope in `Y`. This matches RFC 0039: a
named `if let` proves the conjunction of its links while the `let`
bindings reach the branch, and a named arm with a guard proves the
pattern's proposition `&& G` (M9) while names on guard links reach the
arm. `while g: ..` (RFC 0040) and `h: p if (k: c) && d =>` compose the
same way. One condition, guard or chain binds each name once: `if h:
(h: a) && b` is an error ("`h` is named twice"); otherwise a name is an
ordinary local and hides an outer binding.

### What the proposition is

The name changes neither the value nor the evaluation: `&&` and `||`
still short-circuit, and the name is erased. When the later operand
`d` does not depend on the proof of `c` (no `#(h)` or filled hole there
mentions it), the proposition of `(h: c) && d` is `c && d`. When it does,
`d` is only meaningful where `c` holds, so the proposition is the
dependent one, `c && (c ==> d)` with `d` under the binder. This is how
elaboration lowers any `&&` whose right side needs the left, named or
not. Likewise `(h: c) || d` with `d` depending on `!c` is `c || (!c ==> d)`,
which for a decided `c` is equivalent to `c || d` (F4).

### Grammar

After `(`, the tokens `name :` begin a named condition. A single `:`
after a name never begins anything else in an expression: Proverb has
no type ascription on expressions; `::` is its own token; struct literals
and `#{name: e}` put `name :` inside braces; closure and quantifier
parameters put `pattern : type` inside `|..|`; contract entries
`needs(h: @P)` and named results `-> (item: T)` are not expressions. So
the parser decides with two tokens of lookahead, as it does for
`if h: c`. The generic-argument pre-scan (`syntax.expr.generic-args`)
is unchanged: `(h: a < b) && c` reads `a < b` as a comparison.

### Interactions with other forms

| Form | Example | Reading |
|---|---|---|
| `if h: c` | `if g: (h: a) && b` | `g` the whole, `h` the link; above |
| `if let` chain | `if let Some(i) = m && (h: i < n) && f(i)#(h)` | a named test link; in scope in later links and the branch |
| match guard | `Some(i) if (h: i < n) && ok => f(i)#(h)` | in the arm |
| `while`, `while h:` | `while (h: i < n) && s < 9 { f(i)#(h) }` | in the body, not after the loop |
| `==>` in a quantifier | `forall |y: Nat| (h: y > 0) ==> r(y)#(h) <= 1` | the common logic case |
| comparison chain | `(h: 0 < i < n) && m(i)#(h)` | `h: @(0 < i && i < n)`; a link alone cannot be named |
| `by` slot (RFC 0036) | `(h: i < v.len()) && (v[i] by h) > 0` | `h` is the slot's proof |
| `#` arguments | `f(x)#((h: a) && g(x)#(h))` | an expression like any other |
| mixed operators | `(h: a) && b \|\| c` | `h` in `b` only |
| `<==>`, `!`, comparisons | `(h: a) <==> b`, `!(h: a)`, `(h: a) == b` | errors |
| logic and run-time code | both | same rule; in run-time code the name is erased |

## Rules

| Rule | Examples |
|---|---|
| `logic.facts.flow` | `litmus-packages/operand-facts/unnamed-and-after.reject.json`, `litmus-packages/operand-facts/unnamed-and-later-operand.accept.json`, `litmus-packages/operand-facts/unnamed-implies.accept.json`, `litmus-packages/operand-facts/unnamed-or.accept.json` |
| `logic.facts.flow.named` | `litmus-packages/operand-facts/named-alone.reject.json`, `litmus-packages/operand-facts/named-and.accept.json`, `litmus-packages/operand-facts/named-by-slot.accept.json`, `litmus-packages/operand-facts/named-chain.accept.json`, `litmus-packages/operand-facts/named-comparison-chain.accept.json`, `litmus-packages/operand-facts/named-comparison-operand.reject.json`, `litmus-packages/operand-facts/named-duplicate.reject.json`, `litmus-packages/operand-facts/named-forall.accept.json`, `litmus-packages/operand-facts/named-guard.accept.json`, `litmus-packages/operand-facts/named-implies.accept.json`, `litmus-packages/operand-facts/named-in-contract.accept.json`, `litmus-packages/operand-facts/named-last.reject.json`, `litmus-packages/operand-facts/named-let-chain.accept.json`, `litmus-packages/operand-facts/named-middle.accept.json`, `litmus-packages/operand-facts/named-nested-not-in-branch.reject.json`, `litmus-packages/operand-facts/named-not-in-else.reject.json`, `litmus-packages/operand-facts/named-or-nested.accept.json`, `litmus-packages/operand-facts/named-or-not-in-branch.reject.json`, `litmus-packages/operand-facts/named-or.accept.json`, `litmus-packages/operand-facts/named-other-operator.reject.json`, `litmus-packages/operand-facts/named-reaches-branch.accept.json`, `litmus-packages/operand-facts/named-under-not.reject.json`, `litmus-packages/operand-facts/named-while-body.accept.json`, `litmus-packages/operand-facts/named-whole-and-link.accept.json`, `litmus-packages/operand-facts/named-wildcard.reject.json` |

`litmus/logic-facts/short-circuit-fact.accept.prvb` already covers `&&`
without a name and is unchanged.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `h` is typed `@c` or `@(!c)`. No new types. |
| Contracts, logic and proofs | Allowed in contracts and logic bodies. Elaboration lowers `a && b`, when `b` needs a proof of `a`, as `a ∧ (a → b)` with the name as the binder, and `a \|\| b` as `a ∨ (¬a → b)`. |
| Ownership and permissions | None: proofs are duplicable. |
| Erasure and runtime behavior | None: the name is erased, and evaluation and short-circuiting are unchanged. |
| Modules, compilation and caching | None. |
| C interoperability | None. |
| Diagnostics | New errors: a name on a condition in a place it is not allowed, and a name bound twice in one condition. An out-of-scope use is the existing "nothing named `h` is in scope". |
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
- **Never in scope in the branch.** Simpler, but a test link's name
  would reach less far than a `let` link's bindings, and `if (h: a) && b`
  would need `g` and a projection to use `a` in the branch.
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
F1 spelling, F2 scope in a chain, F3 `==>`, F4 the meaning of a dependent `||`, F5 names reaching the guarded branch.
Each has a recommendation. The build order after acceptance is: the
parser and its Lean model, then resolution and typing (Lean reference
first), then elaboration with the binder. At each stage the fixtures
above move from `unparsed` to run cases.
