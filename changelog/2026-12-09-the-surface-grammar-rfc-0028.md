# The surface grammar (RFC 0028)

2026-12-09

- Chapter 30 states the grammar: words and marks, declarations, types,
  patterns, statements and expressions, each production naming its rule.
- The attributes are a closed set: `derive`, `cfg`, `cfg_attr`, `test`,
  `path`, `decreases` and `attr`. `#[ignore]` is `#[test(ignore)]`, and
  `#[model(derive(..))]` is `#[derive(Model(derive(..)))]`, since a derive
  may take arguments (`gen.derive.args`). An unknown attribute is an error.
- `@true` and `@false` are proof types; ranges do not chain; an `else`
  branch knows the negation of its condition (`logic.facts.flow`).
- The owner accepted the RFC on PR #140 (2026-12-09).
