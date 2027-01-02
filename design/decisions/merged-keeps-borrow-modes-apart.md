# One permission cannot serve a shared borrow on one side of a `Merged` and an exclusive borrow on the other

- **Aliases:** —
- **Date (UTC):** 2027-01-01
- **Rules or area:** `perm.borrows.merged`, `perm.merged`, `core.check.merged`
- **Source:** Nikhil’s decision on [choice 2](../../issues/one-needs.md#log), option (a)
- **Serves:** —
- **Recorded in:** [RFC 0245](../rfcs/0245-one-needs.md), [chapter 245](../../spec/245-proposed-one-needs.md)
- **Audit:** Preserves [sharing between exclusive sides](two-parts-may-need-one-permission.md). The side that reads can ask for `&mut` too.
