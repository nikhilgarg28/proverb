# Checked byte views of str

- **Kind:** task
- **Status:** open
- **Rules:** `text.str`, `text.str.valid`, `text.bytes`, `text.mut`, `core.ctx.unsized`

## Goal

Implement the two shared place conversions from chapter 15. A caller can
read the original bytes of a borrowed string and lend a validated byte
slice as text, including an empty slice. Both views retain the source
loan, byte length and model.

## Current limit

The library can prove `utf8(b)` with `std::text::utf8_check`. It can also
return the byte slice of its own `StringIn<A>`. The built-in `str` and
`[u8]` have different place types. Reborrowing alone fails with P0200.

```proverb
fn bytes(s: &str) -> (b: &[u8]) gives(@(b === s)) { &s }
```

Track the projections through Lean, checked Core, erasure and the native
backends. Account for the validity fact of a string literal and preserve
that fact on every producer of text. Cover a non-ASCII literal, embedded
zeroes and a validated subslice. Reject an unchecked byte-to-text call,
a loan outliving its source and a mutable byte view of text. The shared
representation alone does not establish validity.

## Log

### 2026-12-29, work on std text
A direct reborrow failed type checking while implementing the shared view.
