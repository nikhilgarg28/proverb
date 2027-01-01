# RFC 0111 accepted: `repr` fixes layouts, `transmute` and `view` read bytes as another type with a proof, and `coerce` gives a value another name

- **Aliases:** —
- **Date (UTC):** 2026-12-27 00:36Z
- **Rules or area:** `layout.repr`, `bytes.class`, `bytes.value`, `transmute.value`, `transmute.proof`, `transmute.view`, `coerce.match`, `coerce.value`, `mem.recast`, `ptr.tag`, `fn.contract.determined`
- **Source:** the owner, in the project thread "Design repr and transmute": chose "Accept it" when asked "Accept RFC 0111 (repr, transmute and coerce), now that Codex has rechecked it?"
- **Serves:** no legitimate use is left that proofs cannot cover
- **Recorded in:** RFC 0111, issues/repr-and-transmute.md
- **Audit:** The choices T1 to T22 are in the issue. `layout.repr.align` was built before, with PR 600
