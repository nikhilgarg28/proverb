# Proof by cases on a value (RFC 0076)

- **Kind:** decision
- **Status:** open
- **Blocks:** the builds of RFC 0076
- **Rules:** `logic.hole.fact`, `core.syntax.terms`, `logic.hole.linear.facts`

## Decisions

| # | Question | Decision |
|---|---|---|
| P1 | May proof search reason by cases on an enum or struct value that a fact matches on? | Yes: the owner, 2026-12-13 06:03Z ("Yes, split by cases"). |
| P2 | May the core's `cases` on a run-time enum value take a motive, so proofs can split on it? | Yes: the owner, 2026-12-13 09:20Z ("Yes, dependent cases"). |
| P3 | Does `linear` read a primitive operation's result as its value? | Proposed by the build (recommended): it is the core's own definition of the result, read one result at a time. Awaiting the owner. |

## Log

- 2026-12-13: opened with RFC 0076 (proposed).
