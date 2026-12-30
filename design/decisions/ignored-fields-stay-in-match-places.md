# An ignored field in a by-value match stays in its original owned struct or tuple place

- **Aliases:** —
- **Date (UTC):** 2026-12-30
- **Rules or area:** `values.match.move`, `values.open.join`
- **Source:** https://github.com/nikhilgarg28/proverb/pull/1039#issuecomment-8213286870
- **Serves:** P1
- **Recorded in:** RFC 0208
- **Audit:** Nikhil confirmed the current behavior for structs and tuples. Enum payload cleanup has its existing scope.
