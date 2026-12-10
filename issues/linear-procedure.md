# The `linear` procedure

- **Kind:** decision
- **Status:** open
- **Blocks:** nothing; D1 is decided, D2 is a later extension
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
  [RFC 0045](../design/rfcs/0045-linear-procedure.md).

D2 (open) asks whether the omega test's dark and grey shadows should be
searched. That would make the procedure complete over the integers, at the
cost of further case splits. The recommendation is not yet: add them only
when real code needs them. `litmus/logic-hole/linear-omega-shadow.reject.prvb`
pins the current answer.

The build comes in two steps. `Nat` goals come first, together with `Int`
terms built from `Nat` (`Int.subNatNat`, `Int.ofNat`). Signed `Int` atoms
follow.

## Log

### 2026-12-10, PR #126
The scope was decided on the decision card. The RFC and the examples were
written by agent 3.
