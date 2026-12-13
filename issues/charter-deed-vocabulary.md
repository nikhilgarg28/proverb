# Charter, asset, deed and stake; `perm` records

- **Kind:** decision
- **Status:** open
- **Blocks:** nothing
- **Rules:** `perm.record`, `perm.charter`, `perm.asset`, `perm.deed`

## Question

[RFC 0017](../design/rfcs/0017-charter-deed-vocabulary.md) renames the
permission algebra's vocabulary and declares permission records with
`perm`. The owner requested the rename and chose its spellings. Two things
remain for the owner.

1. Accept the RFC, so that its status can be recorded.
2. Decide whether a redundant `#[derive(Logical)]` on a `perm` record is
   an error. The compiler accepts it today. The recommendation is to reject
   it, so that a permission record has one spelling.

## Log

### 2026-12-08, the rename's design pull request

The owner asked for `Resource`, `Location`, `Token` and "contribution" to
become `Charter`, `Asset`, `Deed` and "stake", and for
`struct Name(indices) { .. }` to become `perm Name(indices) { .. }`. In the
same conversation the owner chose `Asset<C>` over keeping `Loc`, decided
that a permission record is always `Logical`, that every permission-sense
"token" becomes "deed", that "resource step" becomes "permission step",
and that the old record spelling is an error with no deprecation period.

### 2026-12-13, acceptance

The owner accepted RFC 0017 (question 1). Question 2, whether a redundant
`#[derive(Logical)]` on a `perm` record is an error, stays open.
