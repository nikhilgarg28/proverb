# Logical twins of native types

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-13, accepting RFC 0065
- **Blocks:** nothing
- **Rules:** `core.check.bound`, `core.check.reserved`, `types.logical.snapshot`, `types.logical.model.structural`, `logic.hole`, `logic.hole.length`, `logic.index.list`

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
| T6 | Is an array's length also a fact for `linear`, so `h: @(i < len(b))` proves `i < 4`? | (a) yes, a later search step; (b) no, the goal rewrite only | (a), blocks nothing |
| T7 | Do contiguous cells (`Range.values`, `mem.lend.slice`) use `List` instead of `Seq`? | (a) yes, in RFC 0061; (b) keep `Seq` there and add a bridge | (a), blocks lending slices of ranges (not built) |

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

### 2026-12-12, review

A fresh review found 2 high and 6 medium problems. Fixes:

- The new rules moved to the proposed chapter 65, and the RFC says they
  were built before it.
- Reserved types have their own rule, `core.check.reserved`.
- The length step is a goal rewrite before `logic.hole`'s three, and it
  amends that rule. Facts are read as written (T6).
- "Same" is defined.
- Logical indexing has its own rule, `logic.index.list`, with the language
  item `list.get`.
- False claims about the type checker and the language items were
  corrected.
- The trust argument for the length proof is stated.
- `Seq` and `List` both describing cells is now question T7.

### 2026-12-12, slice length

The owner chose (in agent 4's thread) that a slice's snapshot carries the
proof that its length is below `2^W`, so `len(&p)` fits `usize`. Chapter 2
and the RFC now say so.

### 2026-12-13, acceptance

The owner accepted RFC 0065 on 2026-12-13, after its build had landed on main.
