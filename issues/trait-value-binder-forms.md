# Trait value binders with indexed and Copy bounds

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance of RFC 0069; the Core of trait values whose bound has a logical argument or `Copy`
- **Rules:** `core.any.type`, `core.any.construct`, `core.any.held`, `core.any.kernel`

## Question

[RFC 0069](../design/rfcs/0069-trait-value-binder-forms.md) lets a Core trait
value binder carry bound index terms and `Copy`. Should it be accepted?

## Decisions

### B1. How the kernel types a trait value whose bound has a logical index

- **(a) The snapshot ignores bound indices** (chosen by the owner,
  2026-12-12). A logical trait value's type still depends on them.
- **(b) The indices are holes of the kernel's opaque constant.**

### B2. Associated type equalities in Core bounds

- **(a) Core checks them**, for type parameters and trait values.
- **(b) The type checker enforces them; Core bounds carry none** (chosen by
  the owner, 2026-12-12).

## Log

- 2026-12-12: B1 (a) and B2 (b) chosen by the owner on decision cards.
