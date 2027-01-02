# Language changes for compile time (RFC 0050)

2026-12-10

- Remove glob imports. `mod.use.glob` now rejects every `*` in a use tree,
  for a module's contents, an enum's variants, a brace-list entry and a
  re-export. Before, a final `*` imported the accessible contents of a
  module or the variants of an enum, with shadowing by named bindings,
  ambiguity reported at a use and a fixpoint for cycles.
  `mod.names.collision`, `mod.names.lookup` and `mod.vis.local` lose the
  sentences that deferred to the glob rule.
- `mod.use.forms` states that an enum's variants are imported by name and
  that trait associated items and other type members are not imported.
  Before, only the glob rule said either.
- `cfg.placement`: nothing inside a declaration is gated except an impl
  member and the contents of a body. Before, `cfg` could gate a parameter,
  a field, a variant and a trait member. A field of a struct literal and
  of a pattern can still be gated.
- The compiler is to warn about unused imports, unused parameters, `needs`
  entries and local names, and a binding pattern name that is also a
  variant of the matched enum. These are the first warnings about source
  code and add no rule.
- The owner accepted the RFC on PR #163. Nothing is implemented yet.
