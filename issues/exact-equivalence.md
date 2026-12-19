# Should a type be able to state that its `==` is `===`?

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance of RFC 0083
- **Rules:** `gen.std.exact-equiv`, `gen.std.exact-equiv.helper`, `logic.hole.exact`, `gen.std.logical`, `logic.eq.equiv`, `logic.hole.fact`

RFC 0083 proposes `std::logical::ExactEquiv`. The owner decided D1-D7 on
2026-12-19; the RFC text follows each decision. Acceptance of the RFC as
a whole is still open.

| # | Question | Options | Recommendation |
|---|---|---|---|
| D1 | Supertrait | `Equiv`; `PartialEquiv` | **Decided 2026-12-19: `Equiv`** ([record](../design/decisions/exact-equiv-requires-equiv.md)), as Lean's `LawfulBEq` extends `ReflBEq` |
| D2 | Form of the law | Lean's split: `ExactEquiv::exact(a, b, h: @(a == b)) -> @(a === b)` plus a new `Equiv::refl(a) -> @(a == a)`; one `<==>` member; marker checked by the relation's shape (PR #253) | **Decided 2026-12-19: Lean's split** ([record](../design/decisions/exact-equiv-law-lean-split.md)) |
| D3 | What search does | four rules (exact: fact `a == b` gives `a === b`, fact `!(a === b)` gives `!(a == b)`; Equiv: goal `a == b` from `a === b`, fact `!(a == b)` gives `!(a === b)`); exact fact rules only; nothing | **Decided 2026-12-19: all four** ([record](../design/decisions/exact-equiv-search-rules.md)), each once, no chaining |
| D4 | Rewriting | `rewrite` unchanged plus std helper `exact(h)`; `rewrite` accepts `==` proofs at exact types | **Decided 2026-12-19: unchanged plus helper** ([record](../design/decisions/exact-equiv-rewrite-unchanged.md)) |
| D5 | std implementations | Nat, Int, bool, (), tuples, List, Option/Result models, integer and char models; floats never; `Total<F>` once built | **Decided 2026-12-19: full list in the first build** ([record](../design/decisions/exact-equiv-std-impls.md)) |
| D6 | Derive | macro derive on structural relations, proof emitted and checked; no derive | **Decided 2026-12-19: macro derive** ([record](../design/decisions/exact-equiv-macro-derive.md)) |
| D7 | Runtime trait | none, bound `where ModelOf<T>: ExactEquiv`; a runtime `ExactEq: Eq` | **Decided 2026-12-19: none** ([record](../design/decisions/exact-equiv-no-runtime-trait.md)) |

Not decided here: `PartialEquiv`'s symmetry and transitivity are still
checked by the shape of the relation (`crates/types/src/founded.rs`) and
have no names. A companion RFC from the equivalence-laws thread proposes
members `symm` and `trans` (Lean's `PartialEquivBEq`) and reuses this
RFC's `Equiv::refl` as defined here.

## Log

### 2026-12-19

Drafted RFC 0083, replacing the RFC 0075 draft of PR #253 (renumbered:
0075 is the accepted wrapping-conversions RFC). No decision recorded.

### 2026-12-19, D1

Owner chose `Equiv` as the supertrait, following Lean (`LawfulBEq`
extends `ReflBEq`; there is no class for the one-way law without
reflexivity). `PartialEquiv` would have admitted more types; the owner
preferred Lean's shape.

### 2026-12-19, D2

Owner chose Lean's split (card): `ExactEquiv::exact` is one-way and
`Equiv` gains `refl`, as `LawfulBEq.eq_of_beq` and `ReflBEq.rfl`. Every
`Equiv` implementation now defines `refl`; RFC text and examples revised.

### 2026-12-19, D3

Owner chose all four search rules (card). The RFC text already states them.

### 2026-12-19, D4

Owner chose to keep `rewrite` unchanged and add the `exact(h)` helper (card).

### 2026-12-19, D5

Owner chose the full std list in the first build (card).

### 2026-12-19, D6

Owner chose the macro derive (card).

### 2026-12-19, D7

Owner chose no runtime trait (card). All of D1-D7 decided.
