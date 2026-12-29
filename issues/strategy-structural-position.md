# Which decreasing argument lets a strategy open a call?

- **Kind:** decision
- **Status:** open
- **Blocks:** determining whether a named definition gives an equation when several arguments decrease and only some have known constructors
- **Rules:** `logic.strategy.equation`, `logic.fn.total.nested`

## Question

Both arguments of [dot](../litmus/logic-fn/recursion-on-two-parameters.accept.prvb)
decrease at every recursive call. Should a strategy naming `dot` get its
equation for `dot(xs, List::Nil)` when `xs` is unknown? What about
`dot(List::Nil, ys)` with unknown `ys`?

[Chapter 33](../spec/33-proposed-recursive-logical-types.md) requires
one position common to all calls. Both positions qualify here.
[Chapter 101](../spec/101-proposed-proof-strategies.md) requires a
known constructor at the parameter of structural recursion. It gives
no tie breaker. A compiler can prove termination using either list.
The same choice becomes observable if it also controls `g.equation`.

Here is a case where the proof after opening is immediate even when
the first argument is unknown. The function scrutinizes the second
list first.

```proverb
logic fn paired(xs: List<Nat>, ys: List<Nat>) -> Nat {
    match ys {
        List::Nil => 0,
        List::Cons(_, yr) => match xs {
            List::Nil => 0,
            List::Cons(_, xr) => 1 + paired(xr, yr),
        },
    }
}

logic fn none(xs: List<Nat>) -> @(paired(xs, List::Nil) === 0) {
    prove!(_) by |g: Goal| g.open(names!(paired)).check()
}
```

## Options

1. Open if **any** position that decreases at every call has a known
   constructor. Both calls of `dot` get an equation. The example above
   can use that equation. This keeps the result independent of the
   termination witness and the order of parameters.
2. Pick a canonical position, for example the first qualifying parameter
   in declaration order. Of the two calls only `dot(List::Nil, ys)`
   gets an equation. Reordering parameters can affect a proof.
3. Require a known constructor at **every** qualifying position. Neither
   call gets an equation. Making an additional argument decrease could
   prevent a previously available opening.

These choices leave explicit `unfold!`, declared measures and the
arguments of recursive calls unchanged. The question is about the
availability of one equation. Further simplification can still be
blocked on the other argument.

## Log

### 2026-12-28, grounding review for PR #933

The two termination witnesses leave the actual call and its value
unchanged. The proof of equation availability is parameterized by
the recursion position pending a decision. No decided example changes.
