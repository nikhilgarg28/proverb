# A char's snapshot carries its bound

- **Kind:** decision
- **Status:** closed
- **Closed by:** owner approval of full scalar validity and exact conversion, 2026-12-19
- **Blocks:** acceptance of RFC 0078; a value for `c as u32`
- **Rules:** `types.logical.snapshot`, `types.logical.model`, `core.syntax.types`, `core.check.prim`

## Scope

[RFC 0078](../design/rfcs/0078-char-snapshot-bound.md) makes Core's
snapshot of `char` its scalar with the proof that it is at most
`0x10FFFF`, so a char-to-integer conversion keeps the value.

## Original options

| # | Question | Options | Recommended |
|---|---|---|---|
| R | How does a `char`'s snapshot let `c as u32` have a value? | (a) it carries `n <= 0x10FFFF`; (b) the value is `n mod 2^32`; (c) no value | (a), owner deferred, taken 2026-12-13 |
| C1 | Does the snapshot also exclude surrogates? | (a) no, the bound only, and `types.logical.snapshot` says so; (b) yes, full scalar validity, so `Snap<char>` is exactly the image of `char` | (a): no Core operation needs the gap, and (a) is what the owner's choice named. (b) remains open for when a proof needs it |
| C2 | Which integer types may a `char` convert to in Core? | (a) those holding every scalar value, never failing; (b) every integer type, wrapping as Rust's `c as u8` does | (a): the surface admits only `u32`; (b) would need a `text.char` change first |

## Decision

Keep the upper bound and exclude surrogates (C1b). Keep conversion lossless
(C2a). The implementation on main has a dedicated `char_code` to `u32`.
Other widths remain outside the source rule.

## Log

- 2026-12-13 23:45Z: owner deferred R to the build thread; (a) taken and logged in the review log.
- 2026-12-14: RFC 0078 drafted. PR #247 admits char conversions without a value under `text.char`.
- 2026-12-14: fresh adversarial review. The fixes: the model of `char` is stated (`types.logical.model`, `modelOfTy`); a named `char.fits`; the examples test the value relation instead of the bound (proof search does not read snapshot bounds); the surrogate gap is stated in the spec; and the comparison paragraph names `char`.
- 2026-12-14: review findings fixed; RFC 0078 marked proposed.
- 2026-12-19: Owner chose full scalar validity and lossless conversion. RFC updated to match Chapter 13.
