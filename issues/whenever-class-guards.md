# Can a compiler-checked bound trigger a conditional implementation?

- **Kind:** decision
- **Status:** closed
- **Closed by:** RFC 0178, accepted 2026-12-28
- **Blocks:** checking the Copy case of cloning
- **Rules:** `gen.trait.condition`, `gen.trait.omission`, `gen.trait.super`

## Question

Should a guard use any positive, receiver-only trait bound including
`Copy`? [RFC 0178](../design/rfcs/0178-compiler-checked-bounds.md)
recommends this. Keeping the exclusion in RFC 0173 would require a
second marker for every such bound, with a separate check that the
marker covers all eligible types. Neither choice supplies conditional
evidence implicitly.

## Log

### 2026-12-28, Clone and Borrow discussion

The owner requested compiler-checked guards on the two existing
`whenever` PRs and deferred implicit use.

The owner accepted guards and ordinary supertraits with a regression
test for [M1-37](chapter13-migration-expectations.md). Check the
move-only implementation itself and accept a valid declaration.

### 2026-12-28, PR #920

RFC 0183 replaces the conditional trait rules. Ordinary compiler-checked
supertraits remain in chapter 7. Earlier decisions and examples are
retained in the history of this branch at fb631cfd9.
