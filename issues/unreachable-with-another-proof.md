# `unreachable(h)` where `h` doesn't prove `False`

- **Kind:** task
- **Status:** open
- **Rules:** `logic.unreachable`, `logic.unreachable.logic`

## Goal

The argument of `unreachable` is a proof of `False`. A program that passes a proof
of something else is wrong, and the error says so at the argument. In run-time
code it is reported as a bug of the compiler instead:

```proverb
fn b(n: u32) needs(h: @(n < 3)) gives(@(n < 2)) {
    unreachable(h)
}
```

> error[P0907]: the compiler produced a program its own checker rejects (rule
> `core.check.absurd`: the term does not prove False)

In a `logic fn` the same call gives P0312, "this proof could not be checked against
the declared result", on the whole call. That names the result, which is not what
is wrong.

## Required behavior

- Both forms report a source error at `h`: what `h` proves, and that `False` is
  needed.
- For a proof that `_` can turn into `False`, such as `h: @(1 < 0)`, the help says
  to write `unreachable(_)`.

## Out of scope

Taking any contradictory proof in place of one of `False`.

## Verification

A test in `types/tests/ui` or in the elaborator for each of the two forms.

## Log

### 2026-12-24
Found while converting proofs that used `rewrite` (RFC 0120). Nothing wrong is
accepted: the kernel refuses the program in both cases.
