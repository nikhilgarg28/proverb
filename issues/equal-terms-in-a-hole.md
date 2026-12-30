# Are terms that the facts make equal the same term to a hole?

- **Kind:** decision
- **Status:** closed
- **Closed by:** Nikhil, 2026-12-30
- **Blocks:** nothing
- **Rules:** `logic.hole.equal`

## Question

When a hole knows `x === y`, should it treat `x` and `y` as the same term everywhere in
the goal and the facts, as
[RFC 0201](../design/rfcs/0201-equal-terms-are-the-same-to-a-hole.md) says?

## Options

1. Yes, by one rule. Recommended.
2. No. `_` keeps the four special cases of RFC 0104, 0110 and 0141, and the table is not
   used.

## Log

### 2026-12-30, Nikhil

Asked "Let `_` treat terms known to be equal as the same term everywhere?" on a card in
the project thread "Redesign the term store for speed", Nikhil chose "Yes, and go on to
stage 2" at 02:04Z, which asks for this RFC.

### 2026-12-30, review

A fresh review of the first draft found six more decided examples whose outcome changes,
that `p <==> q` cannot count as sameness, and that arms, evaluation and predicates needed
exact text. The RFC has the changes.

### 2026-12-30, Nikhil accepted the text

Asked "Accept RFC 0201, equal terms are the same to a hole?" on a card in the same
thread, Nikhil chose "Accept it" at 02:58Z.
