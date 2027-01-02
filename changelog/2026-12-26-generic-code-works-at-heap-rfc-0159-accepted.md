# Generic code works at `Heap` (RFC 0159, accepted)

2026-12-26

- A definition is checked once and works for types that hold typed memory's records, such as `Heap`'s stakes
  (`logic.level`). Type parameters of types, and those bounded by `Logical`, take them (`logic.level.param`).
- Any other type parameter takes ordinary types, and P0336 says so ([chapter 5](../spec/05-logic.md) and [chapter 13](../spec/13-core.md)).
