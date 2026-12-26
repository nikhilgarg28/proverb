# `search` by its name after `by`

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-25, agreeing to `by search` (RFC 0144)
- **Blocks:** the build that adds the name
- **Rules:** `logic.prove.strategy`, `logic.strategy.steps`, `mod.prelude`

## Question

May `by search` stand for `by |g: Goal| g.search(names!())`?

1. **Yes, as `by linear` does** (chosen).
2. Keep the long form only.

## Log

### 2026-12-25, project thread "Brainstorm compiler verification"
The owner asked why a strategy is always written with `|g: Goal|`, and why
`names!()` is there when it is empty. The answer proposed `by search` for the
case with no names, and the owner agreed.
