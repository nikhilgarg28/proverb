# A trait that leaves borrowed permissions to its implementations, `Allocator` included, states them as `Needs` and `NeedsMut`, not as a list with modes, and `Drop` adds `Gives`

- **Aliases:** —
- **Date (UTC):** 2026-12-10 09:10Z
- **Rules or area:** `gen.trait.perm.modes`, `mem.alloc.needs`, `values.drop.contract` (proposed)
- **Source:** the owner, in the project thread "Review interop RFC against current language"
- **Serves:** —
- **Recorded in:** RFC 0049 (proposed)
- **Audit:** —
- **Superseded by:** [One `Needs<'a>`](one-needs-with-a-lifetime.md) for the two borrowed types only.
