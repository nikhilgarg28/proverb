# Typed memory's ghost records hold `Val`, one small logical type, with one trusted lemma: `Val::of<T>` is injective at each storable type. Storable (`Store`) and plain (`Plain`) are marker classes decided by a type's structure: a plain type does not mention `Val`, and a storable one has only plain argument types in its functions and sets. The restriction is what makes the lemma consistent (a set model with two inaccessibles), and it replaces the universe-level `Dyn`, so the Heap keeps one stake type and `Grant`, `Box` and `Vec` stay ordinary types

- **Aliases:** —
- **Date (UTC):** 2026-12-19 06:51Z
- **Rules or area:** `mach.model`, `logic.val`, `logic.store`, Core logic
- **Source:** project thread "Build the sequential machine model up to Heap" ("can we either just do the full universe thing that Lean does or add some additional trusted lemma or something?"; the trusted lemma recommended and taken)
- **Serves:** —
- **Recorded in:** RFC 0085
- **Audit:** —
- **Superseded by:** [typed-claim-direction](typed-claim-direction.md)
