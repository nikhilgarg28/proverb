# Open `decide!(f(x))` where a proof names the decider of `f`

- **Kind:** task
- **Status:** open
- **Blocks:** nothing
- **Rules:** `logic.decide.known`, `logic.decide.fn.proof`

## Goal

`decide!(f(args))` opens where `f(args)` does, and is then `decide!` of the body
(`logic.decide.known`). A strategy does that, by `names!(f)`, where `#[decidable]`
writes the decider from the body of `f`. It does not where `#[decidable(p)]` names
a proof about a `bool` fn `d`:

```proverb
#[decidable(ok)]                                     // is_even(n) === true <==> even(n)
logic fn even(n: Nat) -> Prop { n % 2 === 0 }
logic fn half(n: Nat) -> Nat { if decide!(even(n)) { n / 2 } else { 0 } }

logic fn four() -> @(half(4) === 2) {
    prove!(_) by |g: Goal| g.open(names!(half, even)).check()       // P0312 today
}
```

The program can prove what it needs of `f` first:

```proverb
logic fn four() -> @(half(4) === 2) {
    let e: @(even(4)) = prove!(_) by |g: Goal| g.open(names!(even)).check();
    prove!(_) by |g: Goal| g.open(names!(half)).simplify(names!()).check()
}
```

## Required behavior

Where the body of `f` has a decision, `names!(f)` also gives the equation of the
stated decider with `decide!` of the body. Both decide one proposition, so the
equation follows from `p` and from the decision of the body, and the kernel checks
it like any other. Where the body has no decision, as with an `exists`, the decider
stays closed.

## Out of scope

Opening `d` itself, which has a name that the program can give.

## Verification

The program above, accepted, and one whose body has no decision, rejected with P0312.

## Log

### 2026-12-24, PR #560

Found when the examples of RFC 0113 moved from `rewrite` to strategies.
