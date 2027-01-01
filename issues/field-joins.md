# Which whole fields may drop before a merge?

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance of RFC 0237
- **Rules:** `values.open.join`, `core.check.join`, `core.check.loop`

Does [RFC 0237](../design/rfcs/0237-field-joins.md) capture
[Nikhil's direction](https://github.com/nikhilgarg28/proverb/pull/1247#issuecomment-8273146442)?
Should a `try` block use the same merge for a failing `?` and normal
completion? The proposal applies the loop exit rule to both. An exception
would keep partial results unavailable at this exit and require a separate
restriction when elaborating `try`.

## Log

- 2026-12-31: Nikhil settled the principle. The proposed wording awaits review.

### 2027-01-01, PR #1252

[Nikhil’s decision](https://github.com/nikhilgarg28/proverb/pull/1252#issuecomment-8275509740) covers loop exits. The decision card did not explicitly cover
`try`. Acceptance of the RFC would confirm that extension.
