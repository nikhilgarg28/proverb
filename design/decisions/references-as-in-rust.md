# Proverb has one kind of reference, with Rust's meaning, and the six choices of RFC 0227 go the way it recommends

- **Aliases:** —
- **Date (UTC):** 2027-01-01 00:10Z
- **Rules or area:** `core.check.join.release`, `core.check.fn-address.lifetime`, `refs.alive.trait`, `refs.final`, `refs.final.rules`, `values.place.tuple`
- **Source:** Nikhil, in the project's thread on the language audit: "All look good", to a list of the choices, each with its alternative. (1) A borrow that only one branch uses ends there, by a new core rule. (2) Function pointer types may have lifetimes, by a new core rule. (3) The compiler passes on the permission to read a borrow in generic code. (4) What a borrow ends with becomes known when the reference is given up, by trusted library rules. (5) The compiler finds from a body that a stored `&mut` is still the same. (6) `(&mut a, &mut b)` is a tuple of two references. The direction, one kind of reference and no public `Ref` for now, was agreed on 2026-12-31
- **Serves:** —
- **Recorded in:** RFC 0227 (proposed; its acceptance is a separate decision), issue references-with-lifetimes
- **Audit:** if the RFC is accepted, it reverses [explicit-lending](explicit-lending.md) for borrows alone, [refmut-keeps-its-starting-model](refmut-keeps-its-starting-model.md), and the written tuple of places of RFC 0136
