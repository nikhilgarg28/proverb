# How does Core know which implementation meets a trait requirement?

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance of RFC 0089
- **Rules:** `core.check.evidence`, `core.check.trait`, `core.check.call`, `core.check.instance`, `core.check.impl`, `core.ty.assoc`, `core.any.construct`, `core.check.impl.founded`, `elab.evidence`

RFC 0089 moves implementation selection out of Core: elaboration writes
the evidence for every trait requirement, and Core checks it by
substitution and equality. It came from a generic logical derive
(`#[derive(PartialEquiv, Equiv)]` on `LG<T>`) that Core could not check,
found while building RFC 0084 (thread "Kernel-check equivalence relation
laws").

| # | Question | Options | Recommendation |
|---|---|---|---|
| G0 | Who selects implementations | elaboration writes evidence, Core checks it; Core matches logical heads by term; logical types lowered as named types in heads | **Decided 2026-12-19 16:35Z: evidence** ([record](../design/decisions/core-checks-impl-evidence.md)) |
| G1 | Size of a logical type in an impl head (RFC 0044) | one name plus the type parameters its term names; lower the head to a named type; leave generic logical impls out | **Decided 2026-12-19 15:38Z: count names in its term** ([record](../design/decisions/logical-head-size-counts-term-names.md)) |
| G2 | Form of evidence | implementation by name with type and index arguments and its bounds' evidence, a bound in scope with a supertrait path, a builtin class (the typed tree's `ImplRef`); dictionary terms only | Implementation by name. Dictionary terms alone cannot give associated types or erasure's dispatch. |
| G3 | Bounded struct and enum instances (`Asset<C>` with `C: Charter`) | carry the evidence of the declaration's bounds, as Lean's structures take instance arguments; forbid trait bounds on struct and enum declarations in Core | Carry the evidence. Std's `Asset` and `Share` need their `Charter` dictionaries. |
| G4 | Associated types at concrete receivers | elaboration always writes the type the implementation defines, Core rejects the projection; Core accepts `<X as I>::N[e]` with evidence | Elaboration writes the type. Core still resolves projections its own substitutions make, from the evidence that came with the type. |
| G5 | How evidence names an implementation | its source path, unique in the program; its position in the program | Its path: stable across programs and readable in errors. |
| G6 | The overlap test of `core.check.impl` | keep it, once per program; drop it, since nothing is selected | Keep it: it makes evidence canonical, so the dictionaries in proofs do not depend on which evidence elaboration wrote. |

## Log

### 2026-12-19, G1 and G0

Building RFC 0084, a derived `PartialEquiv` on a generic logical enum
failed in Core's termination check, which did not see `T` in `LG<T>`. The
owner chose to count the names in the logical type's term (card,
15:38Z). The derive then failed in Core's implementation lookup, which
matches a logical head only when equal. Asked why Core does type
inference or resolution at all, the owner chose that elaboration write
the evidence and Core only check it (16:35Z).
