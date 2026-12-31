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

### 2026-12-31, the relation and its laws by the variants' numbers

Found by a trial of an enum with 259 variants, which ran out of memory at 4 GB.
Elaboration now writes a derived relation, its laws and the proof of `eq`'s
numbers itself, as it did for `DecidableEq`: two values are equivalent when
their variants have the same number and their fields are equivalent. So none of
them has an arm for each pair of variants.

Whole `proverb check` of one enum with `PartialEquiv` and `PartialEq`, on four
cores, in a development build, with the most memory it used. In "fields", every
second variant has a `u8` and a `bool`.

| Variants | Before | After | Fields, before | Fields, after |
|---|---|---|---|---|
| 40 | 0.71 s, 245 MB | 0.21 s, 237 MB | 1.1 s, 311 MB | 0.7 s, 253 MB |
| 80 | 2.5 s, 422 MB | 0.27 s, 236 MB | 6.2 s, 805 MB | 2.4 s, 321 MB |
| 160 | not measured | 0.40 s, 262 MB | not measured | 12.6 s, 474 MB |
| 259 | not measured | 0.74 s, 310 MB | not measured | 43 s, 869 MB |

- A program sees one difference: `==` no longer unfolds to a `match`. So a law
  or a call is P0312 now if one side of `==` is a value whose variant isn't
  known and the other proposition is written as a `match`, in both directions,
  inside an `impl` and outside:

  ```rust
  logic fn l(a: K, h: @(a == K::B)) -> @(match a { K::B => true, _ => false }) { h }
  ```

  Of 36 laws in a review, 12 broke, and 3 of 20 run-time functions. Two
  rewrites work, whatever the number of variants: `match a { _ => h }` as the
  proof (one such `match` for each unknown value), which was accepted before
  too, and `a == K::B` in place of the `match` in the statement.
- A derived relation on a logical enum that contains itself is no longer
  refused.

- Small enums, 100 of each kind in one file (60, 50 and 30 for the last
  three), with all of `PartialEquiv`, `Equiv`, `PartialEq` and `Eq`. Time for
  one enum, both ways in one development build, on four cores:

  | One enum | Before | After |
  |---|---|---|
  | 3 variants | 2.5 ms | 2.9 ms |
  | 3, two of them with fields | 4.7 ms | 4.6 ms |
  | 5 variants | 4.0 ms | 4.4 ms |
  | 8, half with fields | 11.9 ms | 11.0 ms |
  | 16 variants | 14.7 ms | 9.7 ms |
  | 16, half with fields | 36 ms | 26 ms |

  A first version took up to twice the old time for 3 to 5 variants. Two
  things brought it back: what every type needs is now stated once, in the
  prelude (`Variant.check`, `Variant.sound`), and the laws are checked on all
  workers, as the searched ones were.

Left: the run-time `eq` still has a leaf for each pair of variants of which the
first has fields. Written with `matches!` or `if let`, it has as many. Core's
`select` takes the fields of a union once a proof says which variant it holds.
The same for enums would leave one arm for each variant; that changes a rule of
the core.
