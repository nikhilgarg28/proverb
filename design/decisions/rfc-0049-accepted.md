# RFC 0049 accepted: `drop` has a contract, borrowed permissions are stated as `Needs` and `NeedsMut`, `Merged` serves two parts with one permission, and `Vec` and `Box` have a `drop`

- **Aliases:** —
- **Date (UTC):** 2026-12-26 08:30Z
- **Rules or area:** `perm.tuple.parts`, `perm.merged`, `core.check.merged`, `gen.trait.perm.modes`, `values.drop.contract`, `values.drop.call`, `values.drop.order`, `values.drop.before-gives`, `values.drop.discard`, `values.drop.fields`, `values.drop.derive`, `values.drop.param`, `mem.alloc.needs`, `mem.containers.drop`
- **Source:** the owner, in the project thread "Design concurrency for Proverb": chose "Accept all four" when asked "Accept the four concurrency RFCs (0134, 0150, 0151 and 0049) now?"
- **Serves:** cleanup that cannot be forgotten, for types whose cleanup needs an allocator or has to wait
- **Recorded in:** RFC 0049, issues/drop-needs-and-gives.md
- **Audit:** Builds on the decisions of 2026-12-10 and 2026-12-26 on `drop`, one file each
- **Superseded by:** [One `Needs<'a>`](one-needs-with-a-lifetime.md) for the two borrowed types only.
