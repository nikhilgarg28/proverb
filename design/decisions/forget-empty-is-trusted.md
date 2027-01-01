# `std` may have a trusted function that ends an array whose slots are all proved `Uninit`

- **Aliases:** —
- **Date (UTC):** 2026-12-31 17:12Z
- **Rules or area:** `mem.inline.forget`, `partial.drop`, `mod.std.trusted`
- **Source:** project thread on `Partible` and partial values, 12-31. Asked whether `forget_empty` may be a trusted function in `std`: "Also okay with trusted fn for forget_empty"
- **Serves:** P3
- **Recorded in:** `issues/partial-values.md`
- **Audit:** The question was about arrays of slots. Unions other than `Slot` were not asked about
