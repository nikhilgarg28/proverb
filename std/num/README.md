# ASCII and integer parsing

The public ASCII signatures live in [api.prvb](../ascii/api.prvb).
The numeric spec and implementation are generated from
[api.template](api.template) and [body.template](body.template).
Run `cargo xtask std` in `compiler/` after editing templates.
The ASCII spec and implementation are ordinary source files. Primitive
methods must be declared in `std::prim`, so [prim.template](../prim.template) forwards calls
to the two modules.

## Byte slices

```proverb
use std::num::IntErrorKind;

fn parse_hex(bytes: &[u8]) -> Result<u32, IntErrorKind> {
    u32::from_ascii_radix(&bytes, 16u8)
}
```

All signed and unsigned integer widths accept a borrowed byte slice.
`from_ascii` uses base ten. A radix outside 2 through 36 returns
`InvalidRadix` before reading input. A leading plus is optional. A minus
is accepted only for signed destinations. A sign alone is an invalid
digit. Empty input has its own error. No trimming, separators, radix
prefixes or UTF-8 decoding are implicit. An overflow stops at the digit
that caused it. Both bounds of each signed type are representable because
a negative parse subtracts each digit directly.

Each nonzero integer type has the same `from_ascii` and
`from_ascii_radix` entry points. The parser preserves ordinary parse
errors. A successfully parsed zero, including signed negative zero,
returns `IntErrorKind::Zero`. On success `get()` proves the value is
nonzero.

`std::ascii::make_ascii_lowercase` and `make_ascii_uppercase` update a
mutable byte slice in place. They change only ASCII letters of the
opposite case. An empty slice is valid.

The ASCII classification contracts describe both answers. The digit
decoder maps case-insensitively to 0 through 35 and uses 255 for a
non-digit. Successful parses expose facts about input length and radix.
A theorem about the mathematical value of the whole sequence and
equivalence of each error to its cause remains open.

`Char::from_ascii` and `NonZeroU32::from_nonzero` require caller proofs.
For unvalidated input use `Char::from_byte` and `NonZeroU32::new`, which
return options. The fields carry the range and nonzero proofs into
`as_byte` and `get`. No niche representation is assumed.

## Testing

Run `proverb test --std` from the checkout, or select `ascii::tests`
or `num::tests` by name. Add `--release` to test the optimized build.

The ASCII tests check each byte, escape sequence and byte pair directly.
The numeric tests check ordinary and nonzero results for every integer
width, including both endpoints and values just outside the range.
The driver's compile-fail fixtures cover the invalid proof arguments.
