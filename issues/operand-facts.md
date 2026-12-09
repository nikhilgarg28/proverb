# Facts of the left operands of `&&`, `||` and `==>`, and their names

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner’s acceptance of RFC 0042 on 2026-12-09, recorded on PR #150
- **Blocks:** RFC 0042; explicit proofs in later operands of `&&`, `||` and `==>`
- **Rules:** `logic.facts.flow`, `logic.facts.flow.named`

## Scope

The owner confirmed `logic.facts.flow` (Dafny's rule) for proof search,
extended to `==>`, and asked that the fact be nameable.
[RFC 0042](../design/rfcs/0042-operand-facts.md) proposes `(h: c)`.

## Decision

| # | Question | Options | Recommended |
|---|---|---|---|
| F1 | How is an operand's fact named? | (a) `(h: c) && d`, parentheses required, the name before the condition as in `if h: c`; (b) `c &&[h] d`; (c) no syntax: `prove!(c)` or `if h: c { d } else { false }` | (a) |
| F2 | Where may a name go, and where is it in scope in its chain? | (a) any operand of a chain of one operator but the last; in scope in the later operands; (b) the first operand only, in scope in the immediate right operand | (a) |
| F3 | Does `==>` give and name its left operand? | (a) yes: `logic.facts.flow` revised to cover `==>`, and `(h: c) ==> d` binds `h: @c`; (b) `==>` gives the fact but takes no name | (a) |
| F4 | What does `(h: c) \|\| d` mean when `d` uses `h`? | (a) `c \|\| (!c ==> d)`, any `c`, equivalent to `c \|\| d` when `c` is decided; (b) allowed only for a decided `c` | (a) |
| F5 | Does a name on a link of an `if`/`while` condition or a match guard reach the branch, body or arm? | (a) yes, from the top-level `&&` chain only, as a `let` link's bindings do; (b) no: only later operands of its chain; the branch gets the whole condition's proof (`if g:`) | (b), the owner's choice |
| F6 | How is a part of a named whole condition projected in the branch? | (a) `prove!(a)`, found from the facts in scope (every link is one in the then branch), and std lemmas `and_left(g)` / `and_right(g)` in the lemma library for an explicit `by`; (b) built-in syntax such as `g.0` | (a) |

## Log

### 2026-12-09, RFC 0042

The owner chose the Dafny rule for search: the left operand of `&&` is
known in the right, `!a` for `||`, and the same for `==>`. He asked
that the fact be nameable. Raised with RFC 0042.

### 2026-12-09, review

A fresh review found these problems, all fixed:
- `==>` was named but not covered by `logic.facts.flow`. That rule is now revised.
- A middle operand could not be named. Scope is now over the flattened chain.
- `let` link chains had no rule.
- The `||` proof needs `c` to be decided. This is now F4.
- Several placement cases had no rule: under `!`, extra parentheses, `_`, and the last operand.
- One fixture cited the wrong rule.
- One fixture duplicated `litmus/logic-facts/short-circuit-fact.accept.prvb`.

### 2026-12-09, edge cases

The owner asked for the edge cases with other syntax, and with naming
the whole condition of an `if` or `match`, to be explored. They are now
in the RFC:
- The grammar needs two tokens of lookahead and does not collide with tuples, struct literals, closures, contract entries or the generic-argument scan.
- `if g: (h: a) && b`: `g` is the whole condition in both branches; `h` is the link, in the then branch only.
- Names on links reach the branch, body or arm, as `let` links do (F5).
- A name bound twice in one condition is an error.
- Precedence with mixed operators.
- Comparison chains, `by` slots, quantifiers and match guards.
- Elaboration's reading of a dependent `&&` and `||` changes F4: `c || (!c ==> d)` is sound for any `c`.

### 2026-12-09, simpler scope

The owner agreed with the rules but preferred a simpler scope: an
operand's name is visible only within the rest of its expression, never
in the branch. The branch gets the whole condition's proof. F5 is now
(b) and the RFC says so. The RFC now shows how to name a part of `g` in
the branch: `prove!(a)` from the facts in scope, or an explicit std
lemma (new F6). `let` bindings still reach the branch. They are values,
not proofs, so the split is deliberate, and the RFC explains why. F4
stays (a). The dependent reading `c || (!c ==> d)` is sound for any `c`
and is how elaboration lowers it, so limiting it to a decided `c` would
add a rule without making anything sounder. Fixtures: the three
names-reach-branch accepts are now rejects, a later-guard-link accept
was added, and the projection accept was added (31 in all).

### 2026-12-09, acceptance

The owner accepted RFC 0042 as it stands: F1 (a), F2 (a), F3 (a), F4 (a),
F5 (b), his own choice, and F6 (a). In logic and run-time code alike, a
name `(h: c)` reaches only the later operands of its chain, and the
branch a condition guards gets the whole condition's proof.
