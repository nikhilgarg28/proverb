# Proof by cases on a value (RFC 0076)

- **Kind:** decision
- **Status:** open
- **Blocks:** only the separate proposal P3
- **Rules:** `logic.hole.fact`, `core.syntax.terms`, `logic.hole.linear.facts`

## Decisions

| # | Question | Decision |
|---|---|---|
| P1 | May proof search reason by cases on an enum or struct value that a fact matches on? | No. Use known constructors and programmer-written matches only (2026-12-19). |
| P2 | May the core's `cases` on a run-time enum value take a motive, so proofs can split on it? | Yes: the owner, 2026-12-13 09:20Z ("Yes, dependent cases"). |
| P3 | Does `linear` read a primitive operation's result as its value? | Deferred pending a separate decision. RFC 0076 leaves arithmetic unchanged. |

## Log

- 2026-12-13: opened with RFC 0076 (proposed).
- 2026-12-19: the owner reversed P1 and retained P2. See [explicit value cases](../design/decisions/explicit-value-cases.md).
