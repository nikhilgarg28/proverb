# A function that crosses to foreign code may return `Option` or `Result`; C sees a struct of a tag and a union, and the compiler converts at the call

- **Aliases:** —
- **Date (UTC):** 2026-12-23 15:57Z
- **Rules or area:** ch11 `trust.abi.values`, `trust.abi.type`
- **Source:** project thread "Migrate large C++ codebases gradually" (card, choice I5 of RFC 0115)
- **Serves:** —
- **Recorded in:** RFC 0115 (draft), issue `foreign-boundary`
- **Audit:** —
