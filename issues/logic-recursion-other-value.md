# A recursive call of a logic fn could mean another value

- **Kind:** soundness
- **Status:** closed
- **Closed by:** the pull request that added `whole_matches` to elaboration
- **Rules:** `logic.fn.total.nested`

## What was accepted

```proverb
logic fn dot(xs: List<Nat>, ys: List<Nat>) -> Nat {
    match xs {
        List::Nil => 0,
        List::Cons(x, more) => match ys {
            List::Nil => 0,
            List::Cons(y, rest) => x * y + dot(more, rest),
        },
    }
}
```

`dot([2], [3, 4])` is 6. The compiler accepted a proof that it is 14 and
refused one that it is 6: `dot(more, rest)` meant `dot([x, ..more], rest)`.

## Why

A structural recursive call becomes the hypothesis of a recursor. A `match`
gives one for each recursive field, and it stands for that `match` at the
field, with everything around the `match` as it is. That is the fn at the
field only when the `match` is the whole body. Elaboration instead asked
whether the `match` has the fn's result type. It was wrong in three places:

- under a `match` on another parameter, when the call passes something else
  for that parameter, as `dot` does. The call takes the innermost
  hypothesis, so this was the usual way to recurse on two lists;
- with anything computed around the `match`: `1 + match xs { .. }`,
  `if c { match xs { .. } } else { .. }`;
- after a `let` that uses the parameter: `let n = size(xs); match xs { .. }`.

The core checker cannot notice. The term it is given is well typed; it is
not what the source says.

## Impact

Any theorem about such a logic fn was about another function, including one
in a `needs` or `gives`. A lemma was not affected: its hypothesis is a proof,
whose proposition the core checker compares. No logic fn of std was affected.

## The correction

A hypothesis is used only where it is the fn's value at the call. The first
kind now means what it says. The other two are refused as unsupported until
[they can be translated](logic-recursion-in-part-of-body.md).

## Log

### 2026-12-23, writing proof strategies as logic fns

Found when a logic fn that searches a term found nothing below its root.
