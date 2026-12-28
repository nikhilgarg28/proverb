# Pass a byte string to a shared byte slice parameter

- **Kind:** task
- **Status:** closed
- **Closed by:** PR #973
- **Blocks:** readable JSON and LZ4 fixtures
- **Rules:** `syntax.lex.strings`, `types.slice`, `text.lit.byte`, `text.lit.bare`

## Reproducer

Check this file. P0300 says the compiler cannot read the string literal.
The type checker recognizes the byte prefix. The typed export path sends
the token to the ordinary text literal reader.

```proverb
fn first(b: &[u8]) -> bool { b.len() > 0 && b[0] == b'a' }
pub fn example() -> bool { first(b"abc") }
```

## Done when

Check and run fixtures for empty, ASCII, escaped and embedded zero bytes.
Check the byte count and each value. Reject invalid escapes at the token
and preserve ordinary UTF-8 text handling. Keep byte storage immutable.
No new literal syntax is needed.

## Log

### 2026-12-28, PR #952

Found while writing the [five examples](https://github.com/nikhilgarg28/proverb/pull/952) with the driver from `6537054ed`.

### 2026-12-28, PR #973

A bare byte string passed to `&[u8]` now uses the byte escape reader
and retains its bytes in the typed tree. The backing array is immutable.
Elaboration borrows its full range with the usual bounds obligation.
A separate literal name keeps the bytes distinct from a text place.

The driver tests `byte_string_places_keep_length_zeroes_and_non_utf8_bytes`
and `byte_string_escapes_are_checked_and_storage_is_immutable` cover empty
and ASCII strings, zero bytes, escapes above 127, ordinary UTF-8 text,
a malformed escape (P0003) and a mutable borrow (P0220). Changing one
byte in a second LLVM build changed the program's exit code. The restored
file passed `check --verify-incremental`. This fix is scoped to the shared
slice case. It does not add by-value byte-array expressions.
