# Translate structural recursion in a `match` that is only part of the body

- **Kind:** task
- **Status:** open
- **Rules:** `logic.fn.total.nested`

## Goal

`logic.fn.total.nested` allows these, and elaboration refuses them (P0300):

```proverb
1 + match xs { List::Nil => 0, List::Cons(_x, rest) => total(rest) }

let n = size(xs);
match xs { List::Nil => 0, List::Cons(_x, rest) => n + sums(rest) }

match kind {
    Kind::A => match xs { List::Nil => 0, List::Cons(_x, rest) => f(Kind::B, rest) },
    Kind::B => 100,
}
```

The recursor's hypothesis stands for its own `match`, not for the fn
([what went wrong](logic-recursion-other-value.md)). The recursor has to be
the outermost term, with the rest of the body inside its arms: the body once
per constructor, with the parameter replaced by that constructor.

## How it is verified

The equation of `unfold!` for each fn above, stated with the source body, is
accepted. `recursion-inside-part-of-body.accept.prvb` leaves the list of
programs the compiler cannot build yet.

## Out of scope

`#[decreases(..)]` fns, which do not use a recursor's hypothesis.

## Log

### 2026-12-23, the correction of the wrong meaning

Until this is done, moving the code around the `match` into its arms works.
