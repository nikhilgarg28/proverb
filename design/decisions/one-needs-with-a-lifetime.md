# Traits combine borrowed permissions in one `Needs<'a>` after references are types

- **Aliases:** —
- **Date (UTC):** 2027-01-02
- **Rules or area:** `perm.borrows`, `perm.borrows.entry`, `perm.borrows.again`, `perm.borrows.merged`, `gen.trait.perm.one`, `fn.closure.needs.one`, `values.drop.needs`
- **Source:** Nikhil’s decision on [choice 3](../../issues/one-needs.md#log), option (a)
- **Serves:** P10
- **Recorded in:** [RFC 0245](../rfcs/0245-one-needs.md), [chapter 245](../../spec/245-proposed-one-needs.md)
- **Audit:** Replaces [the two-type decision](borrowed-permissions-are-stated-in-two-types.md) in [RFC 0049](rfc-0049-accepted.md). Each referent remains `Fungible` under [the rule for entries](needs-gives-are-sugar.md). `Drop::Gives` stays separate.
