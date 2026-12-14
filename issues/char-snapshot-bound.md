# A char's snapshot carries its bound

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance of RFC 0078; a value for `c as u32`
- **Rules:** `types.logical.snapshot`, `core.syntax.types`, `core.check.prim`

## Scope

[RFC 0078](../design/rfcs/0078-char-snapshot-bound.md) makes Core's
snapshot of `char` its scalar with the proof that it is at most
`0x10FFFF`, so a char-to-integer conversion keeps the value.

## Decision

| # | Question | Options | Recommended |
|---|---|---|---|
| R | How does a `char`'s snapshot let `c as u32` have a value? | (a) it carries `n <= 0x10FFFF`; (b) the value is `n mod 2^32`; (c) no value | (a), owner deferred, taken 2026-12-13 |
| C1 | Does the snapshot also exclude surrogates? | (a) no, the bound only; (b) yes, full scalar validity | (a): no Core operation needs the gap; add it with `char::from` if a proof needs it |
| C2 | Which integer types may a `char` convert to in Core? | (a) those holding every scalar value, never failing; (b) every integer type, wrapping as Rust's `c as u8` does | (a): the surface admits only `u32`; (b) would need a `text.char` change first |

## Log

- 2026-12-13 23:45Z: owner deferred R to the build thread; (a) taken and logged in the review log.
- 2026-12-14: RFC 0078 drafted. PR #247 admits char conversions without a value under `text.char`.
