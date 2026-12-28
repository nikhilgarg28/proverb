# Pass a byte string to a shared byte slice parameter

- **Kind:** task
- **Status:** open
- **Blocks:** readable JSON and LZ4 fixtures
- **Rules:** `syntax.lex.strings`, `types.slice`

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
