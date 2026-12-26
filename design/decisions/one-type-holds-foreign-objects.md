# An object that foreign code made is held by one shared linear type, `Foreign<T>`, not by a wrapper struct written for each type

- **Aliases:** —
- **Date (UTC):** 2026-12-23 15:55Z
- **Rules or area:** ch11 `trust.import.struct`
- **Source:** project thread "Migrate large C++ codebases gradually" (card, choice I3 of RFC 0115). Until 2026-12-26 06:25Z the type was called `Own<T>`; the owner found that name too generic
- **Serves:** —
- **Recorded in:** RFC 0115 (draft), issue `foreign-boundary`
- **Audit:** —
