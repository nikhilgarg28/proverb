# Partial values (RFC 0216, accepted)

2026-12-30

- A `Slot<T>` is empty or holds a `T`, at the size of `T` (`partial.slot`). Making empty ones writes no byte.
- `#[derive(Partible)]` declares the partial form of a struct (`partial.derive`), and `finish` turns a full one into the
  struct without running code (`partial.finish`). Arrays, loans and boxes work the same way.
- A vector lends its unused capacity as slots (`partial.spare`).
- The trust model has a row for it, `trusted.slot-image`. The core has no new conversion rule.
