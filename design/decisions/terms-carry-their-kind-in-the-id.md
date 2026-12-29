# A term's id says what kind of term it is, a small term is its id, and a call is one node with all its arguments

- **Aliases:** —
- **Date (UTC):** 2026-12-25 21:49Z
- **Rules or area:** compiler: the term store, std's stored file
- **Source:** project thread "Redesign the term store for speed", 12-25 21:49Z, on the design "A faster term store"
- **Serves:** P3
- **Recorded in:** `compiler/crates/store/src/terms/node.rs`, `lean/Proverb/TermStore.lean`
- **Audit:** new; replaces nodes of a fixed size with one argument for each call. Open to change: one kind for calls of every length, forms for Core's own nodes, at most 2^28 places in a store
