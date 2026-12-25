# Accept a recursive call where a `match` refines the measured value

- **Kind:** task
- **Status:** closed
- **Closed by:** the build PR of 2026-12-25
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

### 2026-12-25, done

Each arm of such a `match` now takes the bound, "the measure here is at most the
measure at the fn's own parameters", and the fn's proofs that mention the value,
all stated at the arm's constructor. A call in the arm is shown to be below the
measure there. A `match` inside another one's arm carries both on, also when it is
on a part of the first value.

The equation of `unfold!` was missing for any measured fn that matches on a
`List`, whatever its measure. It is proved now.

Not covered: a `match` whose arms have nested patterns, and a `let` of a proof
before the `match`, which keeps the statement it was given.
