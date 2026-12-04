# Where an exposed variable's name comes from

- **Kind:** decision
- **Status:** open
- **Rules:** macro.value.var

## Question

`Var::exposed(n)` lets argument code placed in the variable's scope refer to it as `n`. As written, `n` may be any `str` the macro computes, and the call may be made on some paths and not others. Then whether a caller's `n` means the macro's variable depends on the macro's computation, which the caller cannot see. Should the name be restricted?

## Proposal

The argument of `Var::exposed` is a `str` parameter of the macro or a string literal, and the call is made on every path of the macro's code before its first template. A macro that does otherwise is rejected where it is declared. The owner kept `Var::exposed` in the body, rather than moving exposed variables into the signature (discussed 2026-12-03); this is the one gap that discussion found.

## Log

### 2026-12-03

Opened after the owner chose to keep `Var::exposed` as it is.
