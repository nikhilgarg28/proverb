# How does Core know which implementation meets a trait requirement?

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-24, accepting RFC 0089 (PR #318)
- **Blocks:** merging the build of RFC 0089 (PR #345)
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
| G4 | Associated types at concrete receivers | written `<X as I>::N[e]` with the receiver's evidence, normalized by it; elaboration always writes the defined type and Core rejects the projection | With evidence. Core's own substitutions make such projections anyway, and the Core corpus already writes them (no verdict changes). |
| G5 | How evidence names an implementation | its source path, unique in the program; its position in the program | Its path: stable across programs and readable in errors. |
| G6 | Canonical evidence | keep the overlap test, allow only `bound` evidence at a type parameter or an associated type of one, and give a bound one dictionary per trait whatever the supertrait path; drop the overlap test | Keep all three: every requirement then has one dictionary, so no proof depends on which evidence elaboration wrote. |
| G7 | Classes the compiler provides (tuple classes, tuple scopes, closure traits) | no evidence: Core checks Copy and Discard by its class rules and elaboration refuses the rest, as today; a `builtin` evidence form with Core rules for each | No evidence, until a Core rule for one is needed. |
| G1a | Refine G1's sizes | as chosen (one name plus parameter occurrences: `LG<List<T>>` is 2); count every constant in the term too (`LG<List<T>>` is 3, as the type checker counts, except constants inside index terms) | **Decided 2026-12-19 18:13Z: count every constant** ([record](../design/decisions/logical-head-size-counts-every-constant.md)) |

## Log

### 2026-12-19, G1 and G0

Building RFC 0084, a derived `PartialEquiv` on a generic logical enum
failed in Core's termination check, which did not see `T` in `LG<T>`. The
owner chose to count the names in the logical type's term (card,
15:38Z). The derive then failed in Core's implementation lookup, which
matches a logical head only when equal. Asked why Core does type
inference or resolution at all, the owner chose that elaboration write
the evidence and Core only check it (16:35Z).

### 2026-12-19, G1a

The review found the G1 count coarser than the type checker's
(`LG<List<T>>` 2 against 3). The owner chose to count every constant in
the term (card, 18:13Z).

### 2026-12-19, build on the recommendations

The owner asked to start the build without waiting for acceptance
(18:13Z), so G2 to G7 are built as recommended and listed here for
review: evidence names an implementation by its path (G2, G5), bounded
type instances will carry evidence (G3), concrete projections will carry
it (G4), only bound evidence at a type parameter or an associated type of
one, with one dictionary per bound (G6), and requirements met by a class
the compiler provides carry none, elaboration refusing those Core sees
(G7). Build branch `claude/rfc-0089-build`, on PR 316's line.

Build choices, also for review:

- A bound's position `k` counts the bounds Core sees, so a `Model` bound,
  which Core does not see, has no position.
- `bound` evidence on an associated type of a type parameter counts the
  bounds its trait declares on it, in order.
- Stage 1 (calls) is built in the Lean model and in Rust: kernel tests
  590 of 590, the re-exported corpus of 805 programs agrees, and std
  builds through Core with evidence on every call. A call's bound that the
  callee's rule used to report as `core.check.trait` now reports
  `core.check.evidence`.

- Stages 2, 2b and 3 (an implementation's supertraits, the bounds on the
  associated types it gives, a trait value's witnesses) are built in the
  Lean model, in Rust and in elaboration.
- Stage 5 (projections): named and associated types carry evidence, and
  type equality ignores it, since evidence is canonical. A projection at a
  concrete receiver normalizes by its evidence, and a bound's evidence
  keeps it abstract. Core, not elaboration, gives each projection of a
  parameter its bound's evidence when a substitution replaces the
  parameter, and only where the substitution has evidence to carry for
  that bound; elaboration need not write bound evidence on abstract
  projections. Until stage 6 a projection without evidence still
  normalizes by search.
- Stage 4 (bounded types): Core reads a bounded instance's fields and
  variants once its evidence proves the bounds, as with an unmet bound
  before (the error is the same). The type checker records, for each
  declaration, what meets each bounded instance's bounds where that
  declaration writes it (`TypedDecl.type_impls`), and elaboration lowers
  it. An instance first written inside that record itself has none
  recorded, and one with none still meets its bounds by search until
  stage 6.
- Stage 6 (no search): erasure and the Lean model's evaluator pick a
  member call's function from its receiver's implementation evidence, and
  build each member table with the type's evidence for its trait; a
  table's thunks take that evidence. Erasure substitutes evidence by types
  alone, since it makes no term and indices are erased. Core, erasure and
  the Lean model then look for no implementation anywhere: a concrete type
  implements a trait only by the evidence the program gives, a projection
  or bounded instance without it stays abstract or is refused, and a
  supertrait's dictionary is a declared bound's evidence followed along
  the supertraits. Checking an implementation's member against its trait,
  `Self` meets the trait by the implementation itself at its own
  parameters. Elaboration's law search (`logic.hole.laws`) keeps its own
  search for a logical type's dictionary; it now finds evidence, and the
  checker never calls it.

### 2026-12-24, accepted

The owner accepted RFC 0089 (00:21Z), asked with a yes or no on PR #318.
G2 to G7 stand as recommended and as built. The build choices above were
listed for review when the owner accepted.
