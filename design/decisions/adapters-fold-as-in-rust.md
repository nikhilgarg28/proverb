# Iterator adapters get their own `fold`, as in Rust: a closure may borrow a closure parameter, the rule on generic recursion is relaxed, and `Iterator` gets no `pull`

- **Aliases:** —
- **Date (UTC):** 2026-12-24 16:43Z
- **Rules or area:** `gen.recursion`, `fn.closure.forward`, std iterators
- **Source:** the owner, in the project thread "Take over runtime performance work": chose "Rust's way, skip pull" when asked how chains like `filter` and `chain` get as fast as Rust
- **Serves:** —
- **Recorded in:** RFC 0124 (the rule on recursion)
- **Audit:** —
