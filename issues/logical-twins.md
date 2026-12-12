# Logical twins of native types

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance of RFC 0065; the repository check of the std build branch
- **Rules:** `core.check.bound`, `types.logical.snapshot`, `types.logical.model.structural`, `logic.hole.fact.length`

## Scope

[RFC 0065](../design/rfcs/0065-logical-twins.md) records where the logical
type of a native type's contents lives (its twin), which twin arrays and
slices have, and who knows an array's length.

## Decision

| # | Question | Options | Recommended |
|---|---|---|---|
| T1 | Where does a twin live? | (a) Core's prelude, with a readable `std` declaration checked to be exactly the prelude's; (b) only `std`, found by language item; (c) only the prelude, re-exported by `std` | (a), decided |
| T2 | What do arrays and slices snapshot and model to? | (a) `List`, an array's with the proof of its length; (b) `Seq`; (c) a function from indices | (a), decided |
| T3 | Who knows that `[T; N]` has `N` elements? | (a) proof search, as a built-in fact; (b) elaboration's hole step; (c) a `std` lemma offered to search | (a), decided |
| T4 | Do `Nat`, `Int` and `bool` get readable `std` declarations bound the same way? | (a) yes, later; (b) no | (a), open, blocks nothing |
| T5 | Are some prelude types reserved, so that no program builds or takes apart their values (`Asset`)? | (a) yes, Core refuses their constructors and recursor; (b) no, elaboration keeps them private | (a) |

## Log

### 2026-12-11, array model

The owner chose the std list as the snapshot and model of arrays and
slices, with the array's length proved in the snapshot (T2 (a)).

### 2026-12-12, length and twins

At 06:30Z the owner placed the array length in proof search (T3 (a)), and
set a standing rule that new knowledge goes into search, not elaboration
or Core. At 06:43Z he chose "all in the prelude" for twins. At 06:53Z he
confirmed the middle path: a readable `std` declaration, checked to be
exactly the prelude's (T1 (a)). `Nat`, `Int` and `bool` get the same
treatment later (T4). The owner then approved one shared Core check for
every bound declaration (`List` first, then `Charter`, `Asset` and the
deed rules).

### 2026-12-12, reserved types

T5 was built with its recommendation, for `Asset`. It awaits the owner's
confirmation at acceptance.
