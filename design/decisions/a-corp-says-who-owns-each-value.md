# A program may write its own Corp, and the Corp says which claim owns each stored value, so that no program loses a value that may not be lost

- **Aliases:** —
- **Date (UTC):** 2026-12-24 05:31Z
- **Rules or area:** `corp.trait`, `corp.owns`
- **Source:** project thread "Build arenas in std" (card: the owner chose "The Corp says who owns each value": `Corp` gets `owns` and three laws, and a store must leave the writer the claim that owns the place; proved in the Lean model first, then written as RFC 0118). The other options were that only std may write a Corp, and to accept the loss. The laws as proved differ from those on the card, because the Heap lends a cell in two halves: RFC 0118 has the final form, for the owner to accept
- **Serves:** —
- **Recorded in:** RFC 0118 (accepted 2026-12-25), `issues/a-corp-names-the-owner-of-each-value.md`
- **Audit:** —
