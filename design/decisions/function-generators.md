# Generate named functions from read-only declarations

- **Aliases:** —
- **Date (UTC):** 2026-12-29
- **Rules or area:** RFC 0016, `macro.use.function`, `macro.use.call`, `macro.fn.tier`, `macro.template.scope`
- **Source:** Proverb macro project thread, owner decision to replace wrappers with read-only function generators
- **Serves:** P5, P6, P7
- **Recorded in:** [RFC 0016](../rfcs/0016-macros.md), [chapter 21](../../spec/21-macros.md), [refresh](../../issues/macro-refresh.md)
- **Audit:** B1. Supersedes the in-place function part of [D49](rfc-0052-static-data-and-macro-forms.md) and R5 of the original macro review. Other choices stand. Use name-first by convention. The generator may call the original, with no access to its implementation.
