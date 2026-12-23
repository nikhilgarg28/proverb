# Which propositions does `decide!` take, and what replaces it elsewhere?

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0113; removing the hand-written deciders of the Heap branch (pull request 463)
- **Rules:** `logic.decide`, `logic.decide.decider`, `logic.decide.forms`, `logic.decide.range`, `logic.decide.fn`, `logic.decide.fn.proof`, `logic.decide.facts`, `logic.classical`, `gen.std.decidable-eq`, `gen.derive.decidable-eq`, `logic.if`, `logic.choice`, `builtin.syntax`

## Question

[RFC 0113](../design/rfcs/0113-deciding-propositions.md) extends `decide!` the way
Lean's `Decidable` works. Lean leaves these choices to us:

| # | Question | Options | Recommended |
|---|---|---|---|
| D1 | How does a logic fn that returns `Prop` declare its decider? | (a) an attribute on the fn, `#[decidable]` to build it from the body and `#[decidable(proof)]` to name a proof about a `bool` fn; (b) an implementation, `impl Decidable for even { .. }`, like Lean's `instance` | (a): the compiler finds the decider with one lookup by fn, and a fn has at most one |
| D2 | How does a proof split on a proposition with no decider? | (a) a separate word, `classical!(P)`, that takes any proposition and never computes; (b) `decide!` itself, but only in proofs, like Lean's `by_cases`; (c) not at all | (a): both (a) and (b) need the axiom "every proposition is true or false", and (a) shows where it is used |
| D3 | Accept RFC 0113? | accept; reject | accept, once D2 is chosen |

D1 is chosen: (a). D2 and D3 are open.

## Fixed by the owner

- 2026-12-23 10:23Z: "I want to follow what lean does", in answer to the choice
  between a `decide!` of every proposition by an axiom and one that needs a
  decider.
- 2026-12-23 11:09Z: D1 (a), an attribute on the fn.

## Settled by Lean's behavior

- A type has a decider for `===` only when it asks for one with a derive.
- A proposition with no decider is an error, in generic code too.
- A `forall` is decided only when its `Nat` variable is bounded.

The RFC departs from Lean in one place: a `match` whose arms have deciders has
one.

## Log

- 2026-12-23: opened with RFC 0113. D1 and D2 asked of the owner at 10:30Z.
- 2026-12-23 11:09Z: the owner chose D1 (a).
