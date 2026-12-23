# Proof strategies written in Proverb

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0101; a library of proof strategies in std; shorter proofs about code, such as the proved compiler stages of pull request 438
- **Rules:** `logic.prove.strategy`, `logic.prove.due`, `logic.strategy.goal`, `logic.strategy.term`, `logic.strategy.names`, `logic.strategy.equation`, `logic.strategy.steps`, `logic.strategy.auto`, `logic.strategy.run`, `logic.strategy.package`, `logic.strategy.erase`, `logic.prove`, `logic.prove.procedure`, `logic.hole.narrow`, `logic.unfold.scope`, `logic.unfold.open`, `logic.unfold.dependencies`, `ops.by`, `ops.match.exhaustive`, `mod.signature`

## Question

[RFC 0101](../design/rfcs/0101-proof-strategies.md) proposes that a proof
strategy is a `logic fn` from a goal to a proof or nothing. Nine choices are
open. The first four shape the public interface, so changing them later breaks
people's strategies.

| # | Question | Options | Recommended |
|---|---|---|---|
| S1 | What marks a strategy after `by`? | (a) its type, `Goal -> Option<Proof>`: `prove!(P) by \|g: Goal\| g.linear()`; (b) a word: `prove!(P) by strategy g => g.linear()`; (c) an attribute on the fn, which then gets the goal by itself: `prove!(P) by step(names)` | (a): no new word, and nothing else has that type |
| S2 | How does a proof ask for "whatever is due here"? | (a) `prove!(_) by ..`, as `assume!(_)` does; (b) the strategy stands where the proof is due, `let h: @(P) = \|g: Goal\| ..`; (c) the proposition is always written | (a) |
| S3 | How much of `Goal` and `Proof` is public? | (a) their fields are private: steps make them, `g.want()` and `g.facts()` read a goal; (b) all fields and forms are public, as in the spike | (a): the compiler can change them, and a wrong proof can only come from a bug in a step. The cost: a strategy can do only what some step does |
| S4 | May a strategy look inside a proposition? | (a) yes, by `match` on `Term`, with an arm for the forms not listed; (b) no, `Term` is closed and only steps look; (c) yes, and the list of forms never changes | (a) |
| S5 | Where may definitions and lemmas be named? | (a) only at the proof, with `names!(..)`, and passed on as a parameter; (b) in any strategy, so that one can bring its own lemmas | (a): the proof shows all it depends on, and (b) can be added later |
| S6 | Is the large search `auto` one of the steps? | (a) yes, built into the compiler, with its order left open; (b) yes, written in Proverb in `std::proof`, where anyone can read and copy it, and slower; (c) no | (a): 24 of the spike's 60 proofs use it, and it searches the most |
| S7 | What does a strategy return? | (a) `Option<Proof>`; the compiler's error shows the goal that the last step was left with; (b) `Result<Proof, Stuck>`, so that a strategy can write the message | (a) |
| S8 | May a package run a strategy of another? | (a) yes: a package's signature holds the bodies of its logic fns, to run and not to open; (b) only strategies of std; (c) no, and std has built-in steps only | (a): one rule for std and everyone else, and no proof depends on such a body. The cost: larger signatures, and a new version of a package may find fewer proofs |
| S9 | Accept RFC 0101? | accept; reject | accept, once S1 to S8 are chosen |

## Fixed by the owner

From the discussion on 2026-12-23 (UTC):

- `_` does not get more complex, because of compile time. Heavier search is
  asked for at the place that needs it.
- The programmer composes a library of procedures and controls the order, as
  with Lean's tactics.
- There is no new kind of function for it. The owner suggested a regular
  `logic fn` that is given the facts and the goal and returns a proof or none.

## Log

### 2026-12-23

Raised with the draft of RFC 0101. Pull request 455 is a spike of the design
with S3 (b), and pull request 445 one of `auto` alone.

A fresh review of the draft raised 15 points. It led to S8, to `fact.at`, to
the rule for cycles through names, and to a limit that counts the work of the
built-in steps.
