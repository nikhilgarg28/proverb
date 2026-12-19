# RFC 0078: Character snapshots preserve Unicode scalar validity

- **Status:** accepted
- **Issue:** issues/char-snapshot-bound.md
- **Supersedes:** none

## Summary

Every character snapshot contains a natural number `n` and a proof of
`n <= 0x10FFFF && (n <= 0xD7FF || 0xE000 <= n)`. Its model remains
the number alone. The proof is erased. A character still occupies four bytes.

## Motivation

A contract can rely on the exact value of a character conversion.

```
fn code(c: char) -> (r: u32)
    gives(@(r === c))
{
    c as u32
}
```

The upper bound proves the scalar fits in a `u32`. The second condition
preserves the information needed to reconstruct a character from that value.
For instance, `0xD800` fits in a `u32` but cannot denote a character.

## Design

Core already implements this dependent pair in `charRange` and `charSnap`.
Constants supply a decided proof. Comparisons and generic models project
the first component. The dedicated `char_code` operation builds a `u32`
snapshot by transitivity of the upper bounds. The inverse `char_from`
requires the full scalar predicate. Neither operation truncates.
Only `c as u32` is exposed. The rule for integer conversions remains
independent. Automatic search for arbitrary primitive range facts is
a separate question.

## Rules

| Rule | Examples |
|---|---|
| `types.logical.snapshot` | `litmus/text-char/as-u32-keeps-the-scalar.accept.prvb` |
| `types.logical.model` | `litmus/text-char/as-u32-keeps-the-scalar.accept.prvb` |
| `core.syntax.types` | `litmus/text-char/as-u32-keeps-the-scalar.accept.prvb` |
| `core.syntax.terms` | `litmus/text-char/as-u32-keeps-the-scalar.accept.prvb` |
| `core.check.trait` | `litmus/text-char/as-u32-keeps-the-scalar.accept.prvb` |
| `core.check.prim` | `litmus/text-char/as-u32-keeps-the-scalar.accept.prvb`, `litmus/text-char/as-u32-is-not-the-next-scalar.reject.prvb` |

`types.logical.snapshot`, `types.logical.model` and `core.syntax.types`
have an accepting example only. They change a representation that a
program observes only through what a conversion gives. The rejecting side
of that boundary, a value other than the scalar, belongs to
`core.check.prim`, and its reject example covers it. A program rejected
because of the snapshot or model rules alone would need logic operations
on `Snap<char>`, and this RFC adds none.

## Interactions

Source contracts gain the exact conversion equality. The representation,
erasure and proof rules match the existing Chapter 13 implementation.
There are no new trusted operations or runtime checks.

## Alternatives

A bare natural loses the bound needed for conversion. Keeping only the
upper bound would admit surrogate snapshots. A general wrapping cast would
lose information for narrow destinations. The dedicated operation suffices
for the accepted source language.

## Prior art

Rust characters have the same scalar invariant. Rust also allows narrowing
casts. Lean characters carry a proof of validity.

## Unresolved questions

None for this conversion.
