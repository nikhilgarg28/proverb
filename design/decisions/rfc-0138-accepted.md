# RFC 0138 accepted: a `const` follows one set of rules in modules, functions, implementations and traits, a type may name one, and a text constant is a `Static<str>`

- **Aliases:** —
- **Date (UTC):** 2026-12-25 23:31Z
- **Rules or area:** `const.item`, `const.expr`, `const.eval`, `const.use`, `const.local`, `const.impl`, `const.trait`, `const.proof`, `types.param.const`, `types.arg.const`, `gen.recursion`
- **Source:** the owner, in the project thread "Design how consts should behave": chose "Accept both" when asked "Accept RFC 0138 (consts) and RFC 0148 (x.*, as in Zig)?"
- **Serves:** one set of rules for a feature wherever it stands
- **Recorded in:** RFC 0138, issues/constants.md
- **Audit:** The choices K1 to K9 are in the issue. `x.*` is built first, and the parts of RFC 0138 that are not on main yet come after it
