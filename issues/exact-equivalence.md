# How are the equivalence laws established, and can a type state that its `==` is `===`?

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-19, accepting RFC 0084
- **Blocks:** acceptance of RFC 0084
- **Rules:** `gen.std.logical.laws`, `gen.std.logical.refl`, `gen.derive.exact-equiv`, `gen.std.exact-equiv`, `gen.std.exact-equiv.helper`, `logic.hole.laws`, `gen.std.logical`, `logic.eq.equiv`, `logic.hole.fact`

RFC 0084 proposes the equivalence laws as checked members and
`std::logical::ExactEquiv`. On 2026-12-19 the owner asked for a single RFC,
so the equivalence-laws draft (PR #296, thread "Kernel-check equivalence relation
laws", whose issue was issues/equivalence-laws.md on that branch) is
folded in here. The owner decided E0-E3 and D1-D7 and the
text follows each decision. Acceptance of the RFC as a whole is
still open.

| # | Question | Options | Recommendation |
|---|---|---|---|
| E0 | How the laws are established | laws as kernel-checked members (Lean's split); form check that emits proofs; keep today's check | **Decided 2026-12-19 02:07Z: members** ([record](../design/decisions/equivalence-laws-as-members.md)) |
| E1 | `PartialEquiv` member signatures | `symm(a, b, h: @(a == b)) -> @(b == a)` and `trans(a, b, c, h1: @(a == b), h2: @(b == c)) -> @(a == c)` (Lean's `PartialEquivBEq`); one member stating both | **Decided 2026-12-19: Lean's two members** ([record](../design/decisions/equivalence-laws-lean-signatures.md)) |
| E2 | Default bodies for the members | none, every impl writes them; trait defaults `{ _ }` | **Decided 2026-12-19: none** (same card and record as E1) |
| E3 | What search does with `symm`/`trans` | goal `b == a` from fact `a == b` (S), and goal `a == c` from facts relating `a`-`b` and `b`-`c` in either direction, one step (T); S only; nothing | **Decided 2026-12-19: S and T, goal-directed, one step** ([record](../design/decisions/equivalence-laws-search-rules.md)) |
| E4 | Enum proofs | a catch-all arm gives `!matches!` facts and search reduces matches they exclude (`logic.match.rest`), so `O(n)` arms; spell out `n^2` arms | **Decided 2026-12-19 03:29Z: the catch-all rule** ([record](../design/decisions/catch-all-arm-excludes-earlier-patterns.md)) |
| D1 | Supertrait | `Equiv`; `PartialEquiv` | **Decided 2026-12-19: `Equiv`** ([record](../design/decisions/exact-equiv-requires-equiv.md)), as Lean's `LawfulBEq` extends `ReflBEq` |
| D2 | Form of the law | Lean's split: `ExactEquiv::exact(a, b, h: @(a == b)) -> @(a === b)` plus a new `Equiv::refl(a) -> @(a == a)`; one `<==>` member; marker checked by the relation's shape (PR #253) | **Decided 2026-12-19: Lean's split** ([record](../design/decisions/exact-equiv-law-lean-split.md)) |
| D3 | What search does with `refl`/`exact` | four rules (exact: fact `a == b` gives `a === b`, fact `!(a === b)` gives `!(a == b)`; Equiv: goal `a == b` from `a === b`, fact `!(a == b)` gives `!(a === b)`); exact fact rules only; nothing | **Decided 2026-12-19: all four** ([record](../design/decisions/exact-equiv-search-rules.md)), each once, no chaining |
| D4 | Rewriting | `rewrite` unchanged plus std helper `exact(h)`; `rewrite` accepts `==` proofs at exact types | **Decided 2026-12-19: unchanged plus helper** ([record](../design/decisions/exact-equiv-rewrite-unchanged.md)) |
| D5 | std implementations | Nat, Int, bool, (), tuples, List, Option/Result models, integer and char models; floats never; `Total<F>` once built | **Decided 2026-12-19: full list in the first build** ([record](../design/decisions/exact-equiv-std-impls.md)) |
| D6 | Derive | macro derive on structural relations, proof emitted and checked; no derive | **Decided 2026-12-19: macro derive** ([record](../design/decisions/exact-equiv-macro-derive.md)) |
| D7 | Runtime trait | none, bound `where ModelOf<T>: ExactEquiv`; a runtime `ExactEq: Eq` | **Decided 2026-12-19: none** ([record](../design/decisions/exact-equiv-no-runtime-trait.md)) |

## Log

### 2026-12-19

Drafted RFC 0084, replacing the RFC 0075 draft of PR #253 (renumbered:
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

### 2026-12-19, single RFC

Owner asked for one RFC covering this and the kernel-checked laws
(02:32Z, project chat). The equivalence-laws draft and its fresh review were
folded in; review findings addressed: a law cannot prove itself through
its own impl's evidence, S/T are goal-directed, helper relations unfold
the helper, the migration list is complete, there is no Lean model of
elaboration's search. History from that thread: the form check came from
PR #254 (12-14), was widened by M1-404 and mirrored in Lean by M1-411; no
unsound program was found. RFC back to draft until E1-E3 were decided.

### 2026-12-19, E1 and E2

Owner chose Lean's `symm` + `trans` with no defaults (one card covering both).

### 2026-12-19, E3

Owner chose both search rules, goal-directed, one step (card). All decisions made.

### 2026-12-19, combined review

A fresh review of the combined text found 12 issues (migration sites,
enum arm counts, recursive derives, tuple proofs, goal-rule placement,
X2/R2 termination wording, exclusion limits); all addressed. RFC marked
proposed.

### 2026-12-19, E4

Owner asked whether generated enum proofs could use `n` arms plus one
catch-all, and chose the catch-all rule (card): `logic.match.rest`.

The owner accepted RFC 0084 on 2026-12-19 at 04:44Z (written as "RFC 0083", its number before the renumber) and asked for the build to start.
