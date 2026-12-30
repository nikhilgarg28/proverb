# Is `!(a === a)` a contradiction for `_`?

- **Kind:** decision
- **Status:** closed
- **Closed by:** [the decision](../design/decisions/write-unreachable-in-an-impossible-arm.md): (b), written `unreachable(_)`
- **Rules:** `logic.hole.goal`, `logic.hole.fact`, `logic.match.refine`

## Question

A `match` that is there to rule variants out has arms whose facts contradict each
other. In the arm for `E::B` below, `h` says `!(E::B === E::B)`. `_` doesn't use it,
so the arm is refused with P0312:

```proverb
#[derive(Logical, Copy)]
enum E { A, B, C }

logic fn only_a(e: E, h: @(!(e === E::B)), g: @(!(e === E::C))) -> @(e === E::A) {
    match e {
        E::A => _,
        E::B => _,                          // P0312; `unreachable(h(_))` works
        E::C => _,                          // P0312; `unreachable(g(_))` works
    }
}
```

Chapter 104 lets a denied proposition contradict a fact, and `a === a` is not a
fact but follows with no fact at all. With a variable of type `Nat` or `Int`,
`!(x === x)` is already a contradiction, because `linear` finds it.

| | Option | Effect |
|---|---|---|
| D1 | (a) a fact `!(a === b)` whose sides are the same after evaluation is a contradiction | the arms above check with `_` |
| | (b) as now | the programmer writes `unreachable(h(_))` |

**Recommendation:** (a). It meets both conditions of `logic.hole.principle`: there
is nothing to tell it, and it proves nothing twice. It compares two terms for each
denied equation in scope, and only where nothing else proved the goal.

## Log

### 2026-12-24
Found while converting proofs that used `rewrite` (RFC 0120).

### 2026-12-26
Closed: an arm that the facts rule out is written `unreachable(_)`, and `_` alone
stays refused there. The question was wrong in one point: `unreachable(h(_))` is
not needed. The goal of the inner `_` is `False`, and `h` proves it from
`E::B === E::B`, so `unreachable(_)` is accepted in both arms above today.

Also tried: a search that uses a fact and its denial only for the goal `False`. It
refuses 4 of 3,367 example programs and the lemma `lex_total` in `std::tuple`,
where the contradiction is under a premise of the goal (`p ==> s` from `!p`) and
there is no arm to write `unreachable` in. It is not proposed.
