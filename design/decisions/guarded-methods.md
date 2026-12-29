# Put conditional obligations on trait methods using their where bounds

- **Aliases:** —
- **Date (UTC):** 2026-12-28
- **Rules or area:** `gen.trait.condition`, `gen.trait.omission`, `gen.trait.laws`, `core.check.impl`
- **Source:** Owner in the Borrow thread reviewing [PR #920](https://github.com/nikhilgarg28/proverb/pull/920), “Sounds good - let's do it. Can you please update the whenever RFC/PRs to support this approach with method level where bounds instead and migrate BorrowEq etc to it?”
- **Serves:** —
- **Recorded in:** RFC 0183
- **Audit:** Replaces [separate conditional traits](whenever-traits.md) and [explicit companion bounds](explicit-whenever-use.md). Retains [compiler-checked supertraits](compiler-checked-trait-bounds.md) and [upgrade policy](whenever-upgrades.md).
