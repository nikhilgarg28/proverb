# RFC 0145 accepted: the places that one `using` head lends share one lifetime, written `using<k> (a.lend(), b.lend_mut())`, and lifetimes are made only by `using`

- **Aliases:** —
- **Date (UTC):** 2026-12-25 22:07Z
- **Rules or area:** `ops.using.period`, `ops.using.period.one`, `ops.using.period.key`, `ops.using.period.only`, `life.block`, `core.check.enter.key`
- **Source:** the owner, in the project thread "Take over runtime performance work": chose "Accept, lend each place" when asked to accept RFC 0145, over lending the group of places and over keeping a lifetime for each place
- **Serves:** simple general rules, fewer planned trusted rules
- **Recorded in:** RFC 0145, issues/lifetimes-and-using.md
- **Audit:** —
