# Ignored fields in by-value let from an owned place

- **Kind:** decision
- **Status:** closed
- **Rules:** `ops.pat.let-place`, `ops.pat.linear`, `elab.table`

A by-value let from an owned place leaves fields covered by `_` or `..`
where they are. Nikhil confirmed the existing compiler behavior on
2026-12-30. The existing restriction on ignored linear fields applies.
[Issue #1032](https://github.com/nikhilgarg28/proverb/issues/1032) · [RFC 0207](../design/rfcs/0207-ignored-fields-stay-in-let-places.md)
