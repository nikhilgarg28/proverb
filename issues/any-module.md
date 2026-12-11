# The module that declares `Any`

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0059; the repository check of the trait values build branch
- **Rules:** `mod.prelude`, `mod.std.builtin`

## Scope

RFC 0012 made `Any` a prelude name without a module of `std`.
[RFC 0059](../design/rfcs/0059-any-module.md) gives it one.

## Decision

| # | Question | Options | Recommended |
|---|---|---|---|
| A1 | Which module of `std` declares `Any`? | (a) a new module `std::any`; (b) `std::marker`; (c) `std::logical` | (a) |

## Log

- 2026-12-11: the owner chose A1 (a), a new module `std::any`, on a decision card.
