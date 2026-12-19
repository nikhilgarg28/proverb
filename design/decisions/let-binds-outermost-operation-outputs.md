# A let binds only the outermost operation’s outputs, so `let x # known = f()?;` names the continuing proof from `Try::branch` and a separate let can name what `f` gives.

- **Aliases:** D134
- **Date (UTC):** 2026-12-18 09:08Z
- **Rules or area:** `fn.contract.explicit`, `ops.try.fact`, `elab.table`
- **Source:** PR review thread on nested proof bindings, 12-18 09:08Z
- **Serves:** —
- **Recorded in:** RFC 0002, PR #249
- **Audit:** —
