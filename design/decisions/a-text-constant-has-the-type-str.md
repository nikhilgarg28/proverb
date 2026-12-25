# A text constant has the type `str`, and a table without a count has the type `[T]`

- **Aliases:** —
- **Date (UTC):** 2026-12-25 09:24Z
- **Rules or area:** `const.item`, `const.unsized`, `text.lit.bare` (proposed)
- **Source:** Owner, thread "Design how consts should behave", asked "Do you want `const NAME: str = "north"`?": "If we can make it work, hell yeah!"
- **Serves:** —
- **Recorded in:** RFC 0138 (proposed), issue constants, K9
- **Audit:** Widens `const.item` as [RFC 0052](rfc-0052-static-data-and-macro-forms.md) has it, by which the type of a constant is sized. `Static<str>` stays the type of text that is stored
