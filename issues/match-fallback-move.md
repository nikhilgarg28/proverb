# Matching a nonplain place with a bare fallback

- **Kind:** decision
- **Status:** open
- **Blocks:** closing the move rule against the accepted nested match examples
- **Rules:** `values.match.move`, `ops.pat.linear`, `ops.match.order`

## Question

If a by-value arm binds a part of a nonplain place, does a bare
`_ => ...` fallback still have the whole place for its body?

[Chapter 3](../spec/03-values-and-places.md) and the
[recorded decision](../CHANGELOG.md#moves-on-some-paths-only-owner-decisions)
say every arm moves the scrutinee. In the accepted
[nested transfer](../litmus/values-match/nested-linear-transfers-once.accept.prvb),
the fallback of `unpack` immediately matches the original `d` again.

```proverb
match d {
    Delivery::Boxed(Reading::Ready(t)) => t,
    Delivery::Boxed(Reading::Later(t)) => t,
    _ => match d {
        Delivery::Direct(t) => t,
        Delivery::Boxed(r) => finish(r),
    },
}
```

## Options

1. Reserve the whole place for a bare wildcard fallback. The body
   can move or return it. A constructor pattern that inspects the value,
   including `Delivery::Boxed(_)`, still consumes it when another arm
   moves it. An ignored linear payload then fails at the arm boundary.
   This fits the accepted fallback, the
   [ignored nested payload rejection](../litmus/values-match/nested-linear-transfers-once-variant-3.reject.prvb)
   and the reading in [M1-201](chapter13-migration-expectations.md).
2. Apply the move to every arm including the fallback. The second
   match cannot use the original place. The accepting examples would
   need a whole-value binding or an explicit constructor for the remaining
   case and a separate test rejecting reuse through the old name.

The first reading seems closest to the decided programs. It requires
saying that a bare wildcard which leaves the original place available
does not discard a linear part under [the pattern rule](../spec/31-proposed-patterns-and-matching.md).
A fresh temporary still has to be consumed or legally dropped.
Under either reading the guard inspects shared borrows before any move.
A failed guard must leave the same ownership for the next pattern.

## Log

### 2026-12-29, PRs #933 and #951

The two readings agree on patterns that inspect a constructor. They
differ for the fallback above. The [Lean comparison](https://github.com/nikhilgarg28/proverb/blob/spike-rule-derivations/lean/Reference/Validity/MatchMove.lean)
keeps the choice explicit. No decided examples have changed.
