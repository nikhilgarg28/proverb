# Move built-in bang forms to library macros

- **Kind:** design
- **Status:** later
- **Rules:** `builtin.syntax`, `builtin.assert`, `logic.forms`, `ops.abort`

## Scope

Chapter 20 fixes eleven bang forms as compiler-known syntax: `snap!`,
`model!`, `final!`, `held!`, `prove!`, `unfold!`, `cfg!`, `debug!`,
`abort!`, `assert!` and `assert_eq!` (RFC 0011 proposes `assume!`). The
owner decided (2026-12-09) that built-ins and macros share the `name!`
spelling, that all of these stay built-in for now, and that the list of
built-ins should become small once macros exist, by moving forms to
library macros or functions.

When macros land, decide for each form whether it needs the compiler.
The recommendation of 2026-12-09, to revisit then:

- stay built-in: `cfg!` (selection precedes resolution), `final!` (names
  a state that does not exist yet), `prove!` (proof-term syntax),
  `unfold!` (chapter 22 authority), `assume!` (trusted-body authority);
- library macros: `assert!`, `assert_eq!` and `debug!`, which capture
  source text and evaluate their message lazily;
- library functions or macros: `snap!`, `model!` and `held!`, which
  take a place without moving it or consume a value, and could take `&x`
  or `x` as ordinary arguments;
- `abort!()` takes nothing and has type `!`: an ordinary function
  returning `!`, once RFC 0003's Abort permission governs who may call it.

Whether built-ins should look different from macros was raised and left
open; the recommendation was one `name!` form, with keywords as the
alternative if a distinction is wanted.

## Where

[spec/20-builtin-forms.md](../spec/20-builtin-forms.md),
[spec/05-logic.md](../spec/05-logic.md); the macros RFC (PR #61).

## Log

### 2026-12-09, planning the RFC 0006 parser gaps

Raised by the owner while planning the RFC 0006 parser gaps. Recorded as
later until macros are supported.
