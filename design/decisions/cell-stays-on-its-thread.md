# `Cell<T>` can't leave the thread that made it, so using it needs no permission

- **Aliases:** —
- **Date (UTC):** 2026-12-31 07:46Z
- **Rules or area:** `std.cell.local` (proposed)
- **Source:** the owner, on the decision card "Keep `Cell<T>` on the thread that made it, so that it needs no permission?": "Yes, it stays on its thread". The other option was `Cell<t, T>`, which may be sent and needs `&Current<t>` for each use
- **Serves:** —
- **Recorded in:** RFC 0217 (a draft; its acceptance is a separate decision), `issues/cells.md`
- **Audit:** —
