# RFC 0148 accepted: any type may lead to another value by implementing `Deref`, and a program follows it with `x.*`

- **Aliases:** —
- **Date (UTC):** 2026-12-25 23:31Z
- **Rules or area:** `ops.deref.trait`, `ops.deref.std`, `ops.deref`, `ops.deref.logic`, `ops.deref.explicit`, `ops.deref.dot`, `ops.deref.index`, `ops.precedence`, `syntax.expr`, `syntax.lex.tokens`, `life.rules`
- **Source:** the owner, in the project thread "Design how consts should behave": chose "Accept both" when asked "Accept RFC 0138 (consts) and RFC 0148 (x.*, as in Zig)?"
- **Serves:** being explicit is better than saving a few characters
- **Recorded in:** RFC 0148, issues/deref.md
- **Audit:** Builds on [the decision to follow Zig](deref-as-in-zig.md)
