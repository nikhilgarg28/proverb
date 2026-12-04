# Evaluation order of indexed assignment

- **Kind:** decision
- **Status:** open
- **Blocks:** unifying evaluation order across assignment destinations
- **Rules:** `elab.element`, `values.open.assign`

## Question

An indexed assignment currently resolves the index before evaluating the new
value, as in `replace(&mut v[i], e)`. Assignments to locals and fields
evaluate the new value first. Should indexed assignment keep the call order,
or should assignments uniformly evaluate their right side first? For
`a[i] = { i = 2; 9 }` starting at `i = 0`, this determines which slot changes.

## Log

### 2026-12-04, PR #73 review

Kept the indexed lowering already specified by elab.element and recorded the
observable difference for a decision.
