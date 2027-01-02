# `using` blocks move into the chapters (RFC 0030)

2026-12-13

- The rules of chapter 32 join the chapters: `ops.using.as` and
  `ops.using.head` chapter 6, `gen.scope.tuple` chapter 7 and
  `core.check.enter.tuple` chapter 13. `ops.using`, `ops.using.key`,
  `ops.using.deed`, `ops.using.order`, `perm.tuple`, `ops.for.lend`,
  `elab.hold` and `elab.table` take the revised text. Before, `using name = e;`
  lasted to the end of the enclosing block, `using name = e { body }` was a
  second form (`ops.using.block`), several scopes were a pair pattern
  (`ops.using.pattern`) and the key was named by that pattern. Chapter 32 is
  removed.
- In chapter 13, an associated type of a type parameter with logical
  parameters of its own (`Scope::Inside<k>`) is a family over its indices,
  each typed at its type's model, as the trait's interface takes it. Before,
  the text did not say how such a member is seen in logic.
- `Scope`'s associated permission type is `Held<k>`, renamed from `Deed<k>`
  now that RFC 0080's build renamed `Deed` to `Share` (owner, 2026-12-19).
