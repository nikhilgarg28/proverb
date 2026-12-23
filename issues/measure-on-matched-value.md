# Accept a recursive call where a `match` refines the measured value

- **Kind:** task
- **Status:** open
- **Rules:** `logic.fn.total`

## Goal

This is refused (P0312, located at the declaration), though `less` is the
proof its recursive call needs:

```proverb
#[decreases(size(xs))]
logic fn count(xs: List<Nat>) -> Nat {
    match xs {
        List::Nil => 0,
        List::Cons(x, rest) => {
            let less: @(size(rest) < size(List::Cons(x, rest))) = smaller(x, rest);
            1 + count(rest)
        }
    }
}
```

In the arm the bound of the recursion is still stated for `size(xs)` as it
was before the `match`, while everything else there is read at the
constructor. The same happens to a `needs` proof about a matched parameter
when the `match` is not the whole body.

The motive of such a `match` has to take the bound, and each proof that
mentions the value, so that every arm has them at its constructor. No step is
added to the search.

## How it is verified

The program above, one with two lists and the measure `size(xs) + size(ys)`,
and a lemma of each are accepted. A call at the whole `xs` stays refused.

## Out of scope

[Structural recursion](logic-recursion-in-part-of-body.md) in part of a body.

## Log

### 2026-12-23, the correction of lemmas by a measure

Found while correcting the statement a recursive call has in such a lemma.
A `match` on a value the measure does not mention works, and so does
structural recursion, without a measure.
