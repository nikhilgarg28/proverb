# Which whole fields may drop before a merge?

- **Kind:** decision
- **Status:** closed
- **Closed by:** [Nikhil’s acceptance](https://github.com/nikhilgarg28/proverb/pull/1268#issuecomment-8275825141) of RFC 0237
- **Blocks:** acceptance of RFC 0237
- **Rules:** `values.open.join`, `core.check.join`, `core.check.loop`

[RFC 0237](../design/rfcs/0237-field-joins.md) applies the same field
merge at branches, loop exits and the shared exit of a `try` block.
A failing `?` and normal completion participate in the same merge.

## Log

- 2026-12-31: Nikhil settled the principle for branches.
- 2027-01-01 07:03 UTC: [Loop exits](https://github.com/nikhilgarg28/proverb/pull/1252#issuecomment-8275509740) merge as branches do.
- 2027-01-01 07:23 UTC: [Nikhil’s acceptance](https://github.com/nikhilgarg28/proverb/pull/1268#issuecomment-8275825141) includes `try`.
