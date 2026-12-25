# Whether a closure written without `move` may escape

- **Kind:** decision
- **Status:** open
- **Rules:** `fn.closure`, `fn.closure.second-class`, `fn.closure.no-consume`, `fn.closure.move`, `values.second-class`

## Question

A closure written without `move` captures places by `&` or `&mut` and
does not escape: it is passed and called, and cannot be stored, returned
or kept after the call it was passed to (`fn.closure.second-class`). Only
a `move` closure, which owns what it captures, is an ordinary value.

Does Proverb need to support a closure that borrows its captures and
still escapes?

It would be a value that holds borrows, which `values.second-class` rules
out for every other value. The lifetime library is how a borrow is stored
today, so one option is that such a closure is a `move` closure over
library references and nothing is added to the language.

Options: no, as now; yes, through the lifetime library with no language
change, documented as the way to do it; yes, as a language feature.

## Log

### 2026-12-02, noted by the owner

Raised while listing where Proverb departs from Rust for constructs with a
close Rust analog. The owner asked whether escaping closures without
`move` need to be supported. Nothing is decided.

### 2026-12-25, a proposal

[RFC 0133](../design/rfcs/0133-keeping-closures-that-borrow.md) (draft) lets
a closure that borrows be kept in a struct while what it borrows is still
there. The struct doesn't store the borrow, so `values.second-class` stays.
