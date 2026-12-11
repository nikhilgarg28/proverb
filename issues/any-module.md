# The modules that declare `Any` and `Closed`

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance of RFC 0059; the repository check of the trait values build branch
- **Rules:** `mod.prelude`, `mod.std.builtin`

## Scope

RFC 0012 made `Any` a prelude name without a module of `std`.
[RFC 0059](../design/rfcs/0059-any-module.md) gives it one.

## Decision

| # | Question | Options | Recommended |
|---|---|---|---|
| A1 | Which module of `std` declares `Any`? | (a) a new module `std::any`; (b) `std::marker`; (c) `std::logical` | (a) |
| A2 | Which module declares `Closed` (RFC 0053 gave it none)? | (a) `std::marker`, in the prelude; (b) `std::any`, not in the prelude; (c) a builtin name of no module | (a) |

## Log

### 2026-12-11, decision card

The owner chose A1 (a), a new module `std::any`. The issue stays open
until RFC 0059 is accepted.

### 2026-12-11, review

A fresh review found 10 problems (2 high). Fixed: chapter 16 now says every
path or import reaching `std::any::Any` is the prelude's `Any` of RFC
0057's rules, and that no `impl` names it; `Any` has its own sentence in
`mod.std.builtin`; the reject example tests shadowing instead of a
missing import; the qualified example shows one type, constructor and
pattern; RFC 0054 is named as reserved, not written; the repository
check's two-sided error is explained.

### 2026-12-11, `Closed`

Building `gen.any.closed` found that RFC 0053 gives `Closed` no module.
Decision A2 was put to the owner on a card (recommended (a)); the RFC and
chapter 16 are written with (a) until the owner chooses.
