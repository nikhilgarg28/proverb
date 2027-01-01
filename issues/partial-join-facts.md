# Which terms survive a partial join?

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance of RFC 0240
- **Rules:** `core.check.join`, `core.check.loop`

Should a surviving field keep its pre-join term when every incoming
path supplies exactly that term and its type still matches, including
at a loop exit? Today every
whole field of an inferred partial shape gets a fresh variable. That
can lose a fact such as `v.n === 3` when only v.a was moved.

[Draft RFC 0240](../design/rfcs/0240-partial-join-facts.md) recommends
keeping the original term under this test. Alternatives are to keep
freshening every field, or to accept any equality provable on all paths.

Nikhil's decision concerns retaining terms. The separate type repair
checks the declaration at each jump, then falls back to a common type
in scope. When neither works, a logical component becomes unavailable
and any other component prevents the merge.

## Log

- 2027-01-01: Opened for [#1284](https://github.com/nikhilgarg28/proverb/issues/1284).
