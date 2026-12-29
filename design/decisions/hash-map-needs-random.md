# Default HashMap construction requires Random once that permission is available

- **Aliases:** —
- **Date (UTC):** 2026-12-29 07:59Z
- **Rules or area:** `gen.std.map`, `fn.entry.roots`, `sim.repeat`, `trust.import.roots.direct`
- **Source:** The owner in the std and borrow thread, asked how maps get randomness, chose “Require a Random permission for the default constructor once available”.
- **Serves:** Unpredictable hash keys for normal runs and reproducible map seeding in simulations.
- **Recorded in:** issue [hash-map-entropy](../../issues/hash-map-entropy.md)
- **Audit:** Consistent with [RFC 0151](rfc-0151-accepted.md). RFC 0019 supplies the proposed prerequisite. This decision adds no permission or trusted import.
