# ASCII and integer parsing

`std::ascii` holds what is about bytes as ASCII, and `std::num` reads
integers from them. Their signatures are in [ascii/api.prvb](../ascii/api.prvb)
and [api.prvb](api.prvb).

The methods of `u8` are in [prim-u8.template](../prim-u8.template) and those
of the integer types in [prim.template](../prim.template), since only
`std::prim` gives a primitive type methods.

## Integers from bytes

```proverb
use std::num::IntErrorKind;

fn parse_hex(text: &[u8]) -> Result<u32, IntErrorKind> {
    u32::from_ascii_radix(&text, 16)
}
```

`from_ascii` reads base ten. `from_ascii_radix` needs a proof that the radix
is from 2 to 36. A leading `+` is allowed, and a `-` for the signed types.
Nothing else is skipped: no spaces, separators or prefixes such as `0x`.

The contract says which number the text is written for:

- `Ok(v)` means that `unsigned_value(text, radix)`, or `signed_value` for a
  signed type, is `Some(v)`.
- `Err(_)` means that the text is written for no number, or for one the type
  does not hold. Which `IntErrorKind` it is has no contract. It is the one
  Rust gives: the first byte that decides.

`unsigned_value` and `signed_value` are plain recursive functions on the
list of bytes, and are what a reader has to trust to be the right meaning.

## How it is proved

One loop, `digits`, reads every type. It is generic in `Magnitude`, which
`u64` and `u128` implement, and takes the greatest value it may reach. The
128-bit types read as `u128` and the others as `u64`, so a program holds at
most two copies of the loop. Its invariant is that the digits not read yet,
after the value so far, are worth what the whole text is. A signed type
reads the number without its sign, up to `-MIN` after a minus.

The step from the 64-bit or 128-bit number to the type asked for is also
one function for all unsigned types and one for all signed ones,
`read_unsigned` and `read_signed`. An integer type only gives its limits and
its conversions (`Reads` and `ReadsSigned`), so `from_ascii_radix` of each
type is one call.

## Nonzero integers

`NonZero<T>` holds a value with a proof that it is not zero. `new` tests the
value, `from_nonzero` takes a proof, and `get` gives one back, so a division
by it needs no other proof:

```proverb
use std::num::NonZero;

fn share(total: u32, among: NonZero<u32>) -> u32 { total / among.get() }
```

Reading a zero gives `IntErrorKind::Zero`. `Option<NonZero<T>>` has the
size of `T` for an integer type `T`.

`T` is any type with a zero (`Zeroable`), which every integer type is. A
type of your own can be one too, but its zero is not visible to callers
until logic functions can be `open` (RFC 0063). They then pass on facts
about `T::zero_value()` and cannot compute it.

A comparison such as `3 < x` does not yet prove that `x` is not
`u32::zero_value()`. State the step first, as in
`let _h: @(!(x === 0)) = _;`.

## Bytes and byte slices

The slice methods keep Rust's names and say what holds of each element:
`is_ascii` and `eq_ignore_ascii_case` for both answers, and
`make_ascii_lowercase` and `make_ascii_uppercase` for every byte they write.
`trim_ascii`, `trim_ascii_start` and `trim_ascii_end` return
`trimmed_end(trimmed_start(text))`, `trimmed_start(text)` and
`trimmed_end(text)`, which are recursive functions on the list of bytes.

What the proofs had to work around in the compiler is in
[an issue](../../issues/text-parsing-proof-gaps.md).

`Char` is a byte with a proof that it is below 128.

## Tests

`proverb test --std ascii::tests num::tests`, with `--release` for the
optimized build. The compile-fail cases are the driver fixtures
`ascii-invalid`, `nonzero-invalid` and `radix-invalid`.
