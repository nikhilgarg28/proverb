# Which propositions does `decide!` take, and what replaces it elsewhere?

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-23, accepting RFC 0113 (PR #528)
- **Blocks:** RFC 0113; removing the hand-written deciders of the Heap branch (pull request 463)
- **Rules:** `logic.decide`, `logic.decide.decider`, `logic.decide.itself`, `logic.decide.computes`, `logic.decide.known`, `logic.decide.forms`, `logic.decide.range`, `logic.decide.fn`, `logic.decide.fn.proof`, `logic.decide.facts`, `logic.classical`, `gen.std.decidable-eq`, `gen.derive.decidable-eq`, `logic.if`, `logic.choice`, `logic.unfold.scope`, `syntax.attr`, `syntax.expr.builtin`, `gen.derive.model.relations`, `builtin.syntax`

## Question

[RFC 0113](../design/rfcs/0113-deciding-propositions.md) extends `decide!` the way
Lean's `Decidable` works. Lean leaves these choices to us:

| # | Question | Options | Recommended |
|---|---|---|---|
| D1 | How does a logic fn that returns `Prop` declare its decider? | (a) an attribute on the fn, `#[decidable]` to build it from the body and `#[decidable(proof)]` to name a proof about a `bool` fn; (b) an implementation, `impl Decidable for even { .. }`, like Lean's `instance` | (a): the compiler finds the decider with one lookup by fn, and a fn has at most one |
| D2 | How does a proof split on a proposition with no decider? | (a) a separate word, `classical!(P)`, that takes any proposition and never computes; (b) `decide!` itself, but only in proofs, like Lean's `by_cases`; (c) not at all | (a): both (a) and (b) need the axiom "every proposition is true or false", and (a) covers definitions too and shows which values do not compute |
| D3 | Accept RFC 0113? | accept; reject | accept |

The owner chose (a) for D1 and D2, and accepted the RFC (D3).

## Fixed by the owner

- 2026-12-23 10:23Z: "I want to follow what lean does", in answer to the choice
  between a `decide!` of every proposition by an axiom and one that needs a
  decider.
- 2026-12-23 11:09Z: D1 (a), an attribute on the fn.
- 2026-12-23 11:21Z: D2 (a), the separate word `classical!(P)`.
- 2026-12-23 11:36Z: D3, accept.

## Settled by Lean's behavior

- A type has a decider for `===` only when it asks for one with a derive.
- A proposition with no decider is an error, in generic code too.
- A `forall` is decided only when its `Nat` variable is bounded.

The RFC goes past Lean in what it can decide: a `match` whose arms have deciders;
the right side of `&&`, `||` and `==>` that uses the left; and a `forall` whose
premise has other parts beside the bound.

## Log

- 2026-12-23: opened with RFC 0113. D1 and D2 asked of the owner at 10:30Z.
- 2026-12-23 11:09Z: the owner chose D1 (a).
- 2026-12-23 11:21Z: the owner chose D2 (a).
- 2026-12-23: a fresh review found 15 points, five of them serious. The rules
  `logic.decide.itself`, `logic.decide.computes` and `logic.decide.known` come from
  it, as do the bound of the derive on models and `same` at `Nat`.
- 2026-12-23 11:36Z: the owner accepted RFC 0113 on a decision card. The three rules
  added after the review had had no second review, and the card's message said so.
