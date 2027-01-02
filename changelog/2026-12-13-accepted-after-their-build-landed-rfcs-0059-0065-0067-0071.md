# Accepted after their build landed (RFCs 0059, 0065, 0067, 0071)

2026-12-13

The owner accepted these four RFCs on 2026-12-13. Their builds were already
on main through the landing steps.

- RFC 0059: `Any` and `Closed` are declared in `std::any` and
  `std::marker` and are in the prelude (`mod.prelude`, `mod.std.builtin`).
- RFC 0065: logical twins of native types. `core.check.bound` and
  `core.check.reserved` move to chapter 13 after `core.syntax.decls`,
  `logic.hole.length` to chapter 5 after `logic.hole.fact`, and
  `logic.index.list` after `logic.hole.store`; chapter 65 is removed.
- RFC 0067: `replace(&mut p, o)` writes a place that holds a value.
  `core.check.replace` moves to chapter 13 after `core.check.len`; chapter
  67 is removed.
- RFC 0071: an entry's kind follows its type once known (`core.entry.held`).
