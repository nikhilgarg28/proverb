# `typeid<T>()` gives a key for each type without logical indices, as Rust's `TypeId` needs `'static`: it needs a written `T: Typed`, which a type meets by its structure (its arguments Typed too) and no impl names; keys come from the type's path and arguments, not its logical image, and the encoding is proved injective in the Lean model

- **Aliases:** —
- **Date (UTC):** 2026-12-20 08:01Z (supersedes the 07:47Z implied-class choice)
- **Rules or area:** `logic.typeid` (new)
- **Source:** project thread "Build the sequential machine model up to Heap" (card)
- **Serves:** `corp.trait`
- **Recorded in:** lean/Proverb/CoreSpec/TypeKey.lean (`key_inj`); RFC text pending
- **Audit:** —
