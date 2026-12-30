# RFC 0210 is accepted: constants need no declaration in the core

- **Aliases:** —
- **Date (UTC):** 2026-12-30 16:18Z
- **Rules or area:** `core.syntax.const.item`, `core.check.const.item`, `const.impl.projected`, `const.eval.order`, `core.check.trait.acyclic`
- **Source:** Nikhil, choosing "Accept it" on the card "Accept RFC 0210, constants in the core without a new declaration?" in the thread "Design how consts should behave". The option said that in generic code a constant's initializer can no longer name `C::Unsigned::BITS`, which RFC 0138 allowed. At 16:34Z Nikhil chose "Yes, add it" on the card "Add one more rule to RFC 0210 before it merges, against circles through supertraits?"
- **Serves:** —
- **Recorded in:** RFC 0210
- **Audit:** Changes [RFC 0138](rfc-0138-accepted.md) in that point, and turns its accepted example `bound-names-no-constant` into the rejected one `projected-constant`
