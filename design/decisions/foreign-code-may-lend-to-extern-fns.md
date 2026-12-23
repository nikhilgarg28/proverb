# Foreign code may lend memory, objects and rights to a defined `extern fn`, and the function carries no mark for it

- **Aliases:** —
- **Date (UTC):** 2026-12-23 15:54Z
- **Rules or area:** ch11 `trust.abi.definition`, `trust.abi.values`
- **Source:** project thread "Migrate large C++ codebases gradually" (choice I1 of RFC 0115; a mark was chosen by card at 15:31Z and dropped at 15:54Z)
- **Serves:** —
- **Recorded in:** RFC 0115 (draft), issue `foreign-boundary`
- **Audit:** changes the owner's decision of 2026-11-30 in `design/conservative-extern.md`, that such a function takes only plain values
