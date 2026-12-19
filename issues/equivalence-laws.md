# How are the laws of `PartialEquiv` and `Equiv` established?

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance of RFC 0084
- **Rules:** `gen.std.logical`, `gen.std.logical.laws`, `logic.hole.equiv-laws`, `logic.hole.fact`, `gen.derive.model.relations`

Today a relation's laws are accepted when its body has one of a few
forms (`compiler/crates/types/src/founded.rs`, mirrored in
`lean/Reference/Check.lean`), and std is skipped. No rule reads the
laws, so they cannot be used either. The 12-16 consistency audit flagged
it (A7). RFC 0084 proposes the laws as members, beside RFC 0083's
`Equiv::refl`. The RFC text follows each recommendation below.

| # | Question | Options | Recommendation |
|---|---|---|---|
| E0 | The approach | laws as kernel-checked members (Lean's split); form check that emits proofs; keep today's check | **Decided 2026-12-19: members** ([record](../design/decisions/equivalence-laws-as-members.md)) |
| E1 | Member signatures | `symm(a, b, h: @(a == b)) -> @(b == a)` and `trans(a, b, c, h1: @(a == b), h2: @(b == c)) -> @(a == c)` (Lean's `PartialEquivBEq`); one member stating both | Lean's two members |
| E2 | Default bodies | none, every impl writes them (as RFC 0083's `refl`); trait defaults `{ _ }` | none |
| E3 | What search does with the laws | fact `a == b` gives `b == a` by `symm`, and a goal `a == c` holds from known facts `a == b`, `b == c` by `trans`, one step, no chaining; `symm` rule only; nothing (users call the members) | both rules, one step each |

## Log

### 2026-12-19

Investigation in the thread "Kernel-check equivalence relation laws":
the form check came from PR #254 (12-14) and was widened by M1-404 and
mirrored in Lean by M1-411. No unsound program found: the check is
conservative, and nothing consumes the laws. On #270's compiler, generic
`refl` under `T: Equiv`, `symm` under `T: PartialEquiv`, and `refl` at
`(Nat, Nat)` are all P0312; `(a.key == b.key)` and a helper-fn relation
are P0225. Owner chose E0 = members (02:07Z). RFC 0084 drafted.
