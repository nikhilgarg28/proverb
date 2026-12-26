# Evaluation order of indexed assignment

- **Kind:** decision
- **Status:** closed
- **Closed by:** RFC 0148 (accepted 2026-12-25) for a place with an index or a step, and the owner's answer of 2026-12-26 for every other place
- **Blocks:** none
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

### 2026-12-26
Every assignment evaluates its right side first. RFC 0148 says so for places with an index or a step. On a
decision card the owner chose the same for `x += e`. The rule is `ops.assign.order`, written by RFC 0161. In the
example, `a[i] = { i = 2; 9 }` writes the element at 2.
