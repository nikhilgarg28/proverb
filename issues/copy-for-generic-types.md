# `Copy` for generic types

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's acceptance of RFC 0162 on a decision card, 2026-12-26
- **Blocks:** `Option<u32>` used twice, and loading an `Option<Ptr<T>>` in asm code (RFC 0158)
- **Rules:** `types.class.copy.param`, `types.class.copy`, `core.asm.mem.ptr`

## Question

`Option<T>` can't derive `Copy`, because `types.class.copy` asks at the declaration that every field is `Copy`.
Should a generic type be `Copy` for the arguments at which its fields are?

1. **Yes, where the type derives `Copy`** (recommended). `Option` and `Result` derive it.
   [RFC 0162](../design/rfcs/0162-copy-for-generic-types.md) writes this down.
2. No. Then RFC 0158 needs an exception for a place that holds an `Option<Ptr<T>>`.

## Log

### 2026-12-26, project thread "Design provable low-level code control"
RFC 0158 has an accepted example that loads an `Option<Ptr<T>>`, from a place whose type must be `Copy`. Asked about
an exception for it, the owner wrote: "Shouldn't Option<T> itself be copy if T is copy?" The rule was found to be
missing, not decided against. RFC 0162 drafted.

### 2026-12-26, review of the draft
A fresh adversarial review found no program that is unsound, and three conflicts: with the derived `Drop` of RFC
0049, with associated types that a bound fixes, and with logical fields such as the one of `Ref`. They are repaired.

### 2026-12-26, acceptance
The owner accepted the RFC on a decision card.
