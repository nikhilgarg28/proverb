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

### 2026-12-24, laws without search, `eq` by numbers

Time of `proverb check --threads 1` for one derived enum, std cached,
release build. "Before" is main at 72ff69a1c; it takes 0.15 s for a file
without derives.

| Type | Before | After |
|---|---|---|
| 8 variants without fields | 0.45 s | 0.23 s |
| 16 | 2.0 s | 0.36 s |
| 32 | 14.4 s | 0.76 s |
| 64 | not measured | 2.8 s |
| 8 variants with up to three `u32` each | 0.59 s | 0.57 s |
| 16 | 2.9 s | 1.9 s |
| 32 | 24 s | 11 s |

- In the laws, an arm with two different variants takes the assumed relation
  itself as its proof, or `unreachable(refute(h))` with std's new `refute`.
  Nothing is searched there. All laws of 64 variants, `ExactEquiv`'s
  too, take 1.4 s.
- `eq` numbers the variants without fields when there are at least four:
  one function reads the number of a value, one lemma says that equal
  numbers mean equal values, and `eq` compares two numbers. For three or
  fewer the nested `match` is less work to check. The release code gets
  smaller, because LLVM sees a comparison of two tags.
- For small types, twenty of each in a file, the whole check takes between
  1% (a struct) and 60% (four variants without fields) fewer instructions.

Left: a variant with fields still has a leaf for every variant of the other
side. Core's `case` has no default arm, so `_` is expanded once for each
variant that is left. At each of those leaves the search moves the claim
along `self === ..` and `other === ..`. That is nearly all of the 11 s.
