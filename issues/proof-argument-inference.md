# May a logic call leave out the parameters its proof arguments determine?

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance of RFC 0088
- **Rules:** `logic.call.infer`, `logic.call.infer.proposition`, `logic.call.infer.agree`

RFC 0088 states that the type and logical parameters of a logic call can be
found by matching proof arguments' propositions, and moves the type part into
type checking so that bounds resolve. The owner agreed to the direction
on 2026-12-19 ("yep okay let's do it", answering the `exact(h)` question in
the RFC 0084 build thread). The questions below remain open.

| # | Question | Options | Recommendation |
|---|---|---|---|
| Q1 | How propositions are compared | as written, first-order, no unfolding; up to unfolding (Lean's definitional unification) | **As written.** It is cheap and predictable, and it doesn't look through sealed bodies (RFC 0063). |
| Q2 | Errors | new P0281 (not determined) and P0282 (found twice, differently); keep the kernel's P0312 | **New codes.** Each names the parameter and the arguments involved. |
| Q3 | Ordinary value parameters | out of scope; may also be omitted when proofs determine them (`T::symm(h)` for `T::symm(a, b, h)`) | **Out of scope.** That changes call arity, a separate question. |

## Log

### 2026-12-19

The owner agreed to the direction ("yep okay let's do it") and RFC 0088 was
drafted, with Q1-Q3 open.
