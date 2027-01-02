# Constants (RFC 0138, accepted, partly on main)

2026-12-25

- A `const` follows the same rules in a module, a function, an `impl` and a trait. A type and a contract may
  name one, and its value may use operators, `if`, `size_of`, fields and `len()`
  (`const.item`, `const.expr`, `const.trait`, `types.arg.const`).
- A text constant is `const NAME: Static<str> = "north";`, passed as `&NAME.*`.
