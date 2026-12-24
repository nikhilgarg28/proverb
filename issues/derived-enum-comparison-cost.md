# Checking a derived `==` on an enum is slow

- **Kind:** task
- **Status:** open
- **Rules:** `gen.derive.impl`, `gen.derive.model.relations`

## Goal

Checking a type with `#[derive(PartialEq, Eq)]` takes time in proportion to
its variants and fields. Today each doubling of the variants makes it about
20 times slower:

| Type | `proverb check`, std cached, one thread |
|---|---|
| 4 unit variants | 0.3 s |
| 8 unit variants | 1.8 s |
| 16 unit variants | 36 s |
| 8 variants with up to three `u32` each | 25 s |
| a struct of three `u32` | 0.2 s |

The derived `eq` is a `match` in a `match`, so it has a leaf for each pair of
variants. At each leaf the proof search has to find
`r <==> self == other`, and it reads the whole `match` that `==` unfolds to.
On an enum of five variants the search is 90% of the work.

## Required behavior

- The derive writes the proof at each leaf, so that nothing is searched.
- If possible, a leaf for each variant and not for each pair, with run-time
  code that is as fast as today's.
- The same program is accepted, and an error is still shown at the derive.
- Measured for 4, 8, 16, 32 and 64 variants, with and without fields, and
  for the other derives that compare.

Out of scope: the cost of the search itself on a large `match` that is
written by hand.

## Log

### 2026-12-24, converting the derived laws

Found while measuring derived relations. The laws themselves are cheap: a
logical enum of eight variants takes 0.6 s with all of `PartialEquiv`,
`Equiv` and `ExactEquiv`.
