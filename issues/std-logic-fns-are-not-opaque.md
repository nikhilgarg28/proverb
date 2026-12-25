# `_` opens the logic fns of std

- **Kind:** task
- **Status:** open
- **Rules:** `logic.fn.opaque`

## Goal

A `logic fn` is opaque at calls: a proof opens it with `unfold!` or with the step
`open`. For a function of the program's own that is so. For one of std it isn't,
because the search records only a user's declarations as opaque
(`Env::source` in `elab`), so `_` compares through its body:

```proverb
use std::logical::{pow, shl};

logic fn a(a: Nat, n: Nat) -> @(shl(a, n) === a * pow(2, n)) {
    _                                       // accepted: `shl` is opened
}
```

With the same two functions declared in the program, `_` gives P0312.

A change to the body of a std function can therefore stop a user's proof from
checking, though its signature is the same. A search can also spend its time in
std's bodies.

## Required behavior

- `_`, `check` and every unwritten proof treat a std function as they treat the
  program's own.
- std's proofs, the examples and the litmus files name what they open.
- Checking std from nothing takes no longer than before.

## Question for the build

Which functions of std stand for an operator or a derived relation, as `get` does
for `e[i]`, and so stay open to `_`? They are to be listed by a rule, not by
name.

## Log

### 2026-12-24
Found while converting proofs that used `rewrite` (RFC 0120), and again by the
work on arenas. Nothing wrong is accepted: the kernel checks each proof either way.
