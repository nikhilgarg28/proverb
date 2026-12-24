# `trait Corp` has no law that the books hold with a stake missing, and the Heap's books account for all of its live memory

- **Aliases:** —
- **Date (UTC):** 2026-12-24 00:47Z
- **Rules or area:** `corp.trait`, `mach.model`, `env.birth`
- **Source:** project thread "Build arenas in std" (card: the owner chose "Remove it (changes RFC 0082)"). The law `books_drop` was there because a Share may be dropped. RFC 0107 made a Corp's claim linear, so nothing needs it, and with it a program can exchange the claim to a full cell for a claim to nothing: the memory leaks, and with it a linear value stored there. That is never unsafe. A Corp that a program writes itself can still lose a linear value; that is `issues/a-corp-can-lose-a-linear-value.md`
- **Serves:** —
- **Recorded in:** RFC 0116 (PR #573), `spec/82-proposed-machine-model.md` (`corp.trait`)
- **Audit:** —
