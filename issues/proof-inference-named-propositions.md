# Infer a proposition parameter through the bare proof spelling

- **Kind:** task
- **Status:** closed
- **Closed by:** PR #973 (00c8aed21)
- **Blocks:** generic helpers that take evidence of an arbitrary proposition
- **Rules:** `logic.call.infer.proposition`, `logic.call.infer`

```proverb-loose
logic fn evidence<p: Prop>(h: @(p)) -> @(p) { h }
logic fn client(v: Prop, h: @v) -> @(v) { evidence(h) }
```

This reports P0281 for `p`. Both `evidence<v>(h)` and changing `@v` to
`@(v)` check. The opposite direction also fails if the helper declares
`h: @p` and the client uses `@(v)`. There is no argument list to match
in this case. The local name itself denotes a proposition.

## Done when

Check all four combinations of `@p` and `@(p)` on the two declarations.
Preserve the resolved local identity under shadowing. With only a hole
as the argument, the expected result must still leave `p` undetermined.
No unfolding or new syntax is needed.

## Log

### 2026-12-28, slice lemma experiments

Reproduced with `proverb check` on `6537054ed` while testing the
[proof argument inference proposal](../design/rfcs/0088-proof-argument-inference.md).

### 2026-12-28, PR #973

The four combinations of bare and parenthesized local names checked,
including a shadowing case. A hole by itself still gave P0281.
