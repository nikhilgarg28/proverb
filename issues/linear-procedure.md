# The `linear` procedure

- **Kind:** decision
- **Status:** open
- **Blocks:** nothing; D1 and D2 are decided
- **Rules:** `logic.hole.linear`, `logic.hole.linear.method`

## Question

D1 (decided by the owner on 2026-12-10 at 01:54Z) fixes the scope:

- Linear `= != < <=` over `Nat` and `Int` with `+`, `-`, numeral
  multiplication and numerals. Every other subterm is an opaque atom.
- The facts are the multi-hop closure from the goal's atoms, plus
  `x >= 0` for each `Nat` atom.
- Splits happen only on `!=` and on `Nat` `-`.
- The method is Fourier–Motzkin with integer tightening.
- The output is a certificate that the kernel checks.
- It never unfolds, uses lemmas, instantiates quantifiers, reasons
  non-linearly or handles general boolean structure.
- It fails fast, listing the facts and suggesting `by`. See
  [RFC 0047](../design/rfcs/0047-linear-procedure.md).

D2 (decided by the owner on 2026-12-10 at 02:06Z) asks whether the omega
test's dark and grey shadows should be searched. They are not, for now:
the caps stay generous, and a failure says which limit stopped it (a cap,
non-linear terms, or integer case splits that would be needed), each
suggesting `by`. Optimization comes later. `litmus/logic-hole/linear-omega-shadow.reject.prvb`
pins the current answer.

The build comes in two steps. `Nat` goals come first, together with `Int`
terms built from `Nat` (`Int.subNatNat`, `Int.ofNat`). Signed `Int` atoms
follow.

## Log

### 2026-12-10, PR #126
The scope was decided on the decision card. The RFC and the examples were
written by agent 3.

### 2026-12-10 02:06Z, owner

D2 decided: no shadows for now; generous caps; failures name the limit
reached. `logic.hole.linear.fail` updated.
