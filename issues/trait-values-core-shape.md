# How trait values appear in the core

- **Kind:** decision
- **Status:** open
- **Blocks:** rebasing build PR #107's core onto the conformed core ([core-conformance](core-conformance.md)); does not block core conformance itself
- **Rules:** `core.any.type`, `core.any.construct`, `core.any.witness`, `core.any.open`, `core.any.close`, `core.any.exit`, `core.any.held`, `core.any.dyn`, `core.syntax.none`

## Question

RFC 0012 says the core has "an existential type with an introduction and a
statement that eliminates it by binding type variables for a block", and no
more. RFC 0021 proposes the forms. Three choices are the owner's.

### C1. The form of the elimination

- **(a) One block-scoped open of a place** (recommended):
  `open p as <S..> { s }`, closed by `pack p`. By value is moving `p@any` out;
  `&` and `&mut` are opening a place that is only readable or writable. The
  body never falls through, so the scope rule is the scoping of join points.
- **(b) #107's two forms:** `existOpen` on an operand, by value, and
  `existOpenAt` on a place with a mode and a payload hold. Works today but
  is two forms for one job and brings a mode and a special hold into a core
  without references.
- **(c) Open an operand only,** with borrowed destructures as library
  functions. Not expressible: such a function is generic over the trait value
  type's shape.

### C2. Equality of trait value types in the core

- **(a) Up to renaming of binders, bounds as sets** (recommended), as
  `gen.any.type` says of source types.
- **(b) Syntactic,** with elaboration choosing binder names (what #107
  does). Correctness then rests on an unchecked convention of elaboration,
  and serialized core input written another way is wrongly rejected. The
  owner left this to the agent on 2026-12-07, preferring (b) when unsure.
  RFC 0021 recommends (a) for the reasons above.

### C3. Logical trait values (`gen.any.held`)

- **(a) Through a place** (recommended): construct by a resource step; take
  apart by `put` into a place, `open`, `take` from `p@any`. No second
  elimination form.
- **(b) A second open on a permission variable,** `open k as <S>(k2) { s }`.
  Shorter erased code, a second form with its own rules.

## Log

### 2026-12-08, RFC 0021 (draft)

Opened with RFC 0021 after the core conformance task made chapter 13 the
target for the core. The owner ranked trait values fourth (after the audit
fixes, the rest of the handoff and std), so #107 is not rebased until the
core rework lands; this issue settles the shape it is rebased into.
