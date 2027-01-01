# Follow a type to its value as Zig does: `x.*` is written after the value, `&x` lends `x` itself, and a dot follows one step

- **Aliases:** —
- **Date (UTC):** 2026-12-25 22:37Z
- **Rules or area:** `ops.deref`, `ops.deref.dot`, `ops.index`, `ops.precedence`; `ops.deref.trait`, `ops.deref.explicit`, `ops.deref.index`
- **Source:** Owner, thread "Design how consts should behave": "our thesis is that typing a few more chars is fine, being explicit is better" (22:33Z), and "Yes let's follow exactly what Zig does" (22:37Z), answering "Shall I change RFC 0148 to `x.*` with no implicit following at calls, and keep the dot as it is?"
- **Serves:** —
- **Recorded in:** RFC 0148, issue deref
- **Audit:** Replaces the prefix `*r` of `ops.deref` and DECISIONS.md. A dot follows one type and no longer any number, as in Zig. That an argument and an operand do not follow stays. Replaces the answer of 22:04Z the same day, that `&x` follows where the parameter's type asks for it, and the exception for `Static` that RFC 0138 had proposed
- **Superseded by:** [deref-as-in-rust](deref-as-in-rust.md)
