# Every assignment runs its right side first, `x += e` too, and then reads or writes the left

- **Aliases:** —
- **Date (UTC):** 2026-12-26 09:27Z
- **Rules or area:** `ops.assign.order`, `elab.element`
- **Source:** Nikhil, on a decision card in the thread "Design how consts should behave": "Should `x += e` run `e` before it reads `x`?", answered "Yes, the right side runs first"
- **Serves:** —
- **Recorded in:** RFC 0161, issue indexed-assignment-evaluation-order
- **Audit:** RFC 0148 already said it for a place with a step or an index. This closes the question open since PR #73
