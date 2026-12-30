# RFC 0115 accepted: one set of rules says what may pass between Proverb and code in any other language, and what is trusted when it does

- **Aliases:** —
- **Date (UTC):** 2026-12-29 16:28Z
- **Rules or area:** `mod.import`, `mod.import.language`, `foreign.value`, `foreign.value.struct`, `foreign.value.enum`, `foreign.value.phantom`, `foreign.borrow`, `foreign.borrow.empty`, `foreign.borrow.text`, `foreign.borrow.result`, `foreign.borrow.header`, `foreign.object`, `foreign.object.foreign`, `foreign.object.fields`, `foreign.own`, `foreign.own.cross`, `foreign.result`, `foreign.result.right`, `foreign.callback`, `foreign.callback.generic`, `foreign.callback.type`, `foreign.callback.pointer`, `foreign.roots`, `foreign.roots.import`, `foreign.thread`, `foreign.thread.current`, `foreign.thread.send`, `foreign.thread.other`, `foreign.thread.object`, `foreign.names`, `foreign.caller`, `foreign.frame`, `foreign.frame.shared`, `foreign.frame.kept`, `foreign.definition`, `foreign.report`, `pkg.native.link`
- **Source:** the owner, in the project thread "Migrate large C++ codebases gradually": chose "Accept now, land two PRs" when asked "Accept the interop RFC (0115) now, and land it as two PRs?"
- **Serves:** moving large C++ codebases to Proverb bit by bit, in both directions
- **Recorded in:** RFC 0115, issues/foreign-boundary.md
- **Audit:** Builds on the decisions of 2026-12-23 to 26 on the boundary, one file each
