# RFC 0150 accepted: whatever may wait borrows `Suspend`, and fibers, groups, cancelling and `select` are a library on top of it

- **Aliases:** —
- **Date (UTC):** 2026-12-26 08:30Z
- **Rules or area:** `perm.suspend`, `suspend.primitive`, `suspend.where`, `suspend.foreign`, `fiber.run`, `fiber.schedule`, `fiber.spawn`, `fiber.yield`, `fiber.group`, `fiber.pool`, `fiber.memory`, `fiber.local`, `cancel.request`, `cancel.report`, `cancel.thread`, `cancel.scopes`, `cancel.abort`, `select.source`, `select.first`, `select.turns`, `drop.waits`, `ops.using.needs`
- **Source:** the owner, in the project thread "Design concurrency for Proverb": chose "Accept all four" when asked "Accept the four concurrency RFCs (0134, 0150, 0151 and 0049) now?"
- **Serves:** one set of functions for threads and fibers, and waits that a signature shows
- **Recorded in:** RFC 0150, issues/waiting-and-fibers.md
- **Audit:** Builds on the decisions of 2026-12-25 and 26 on waiting, fibers, cancelling and `select`, one file each
