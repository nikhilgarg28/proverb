# Language changes for development compile time

- **Kind:** decision
- **Status:** open
- **Blocks:** the build work in RFC 0014's implementation sequence
- **Rules:** `logic.hole`, `logic.hole.linear`, `logic.hole.narrow`

## Question

Adopt the language changes in [RFC 0014](../design/rfcs/0014-compile-time-language.md)?
The owner asked which changes to Proverb would make development builds
faster at the cost of more source text, and is going through them one at a
time. The first is proof search. Later sections of the RFC, and rows here,
are added as each idea is discussed.

### Proof search

| Decision | Recommendation | Alternative / consequence |
|---|---|---|
| H1: where search runs | Only before the core: the elaborator fills every hole, and the core and its Lean model check proof terms and never search, as `core.syntax.none` and `core.sound.kernel` already say | Keep `provable` in the core: `linear`'s answer stays effectively trusted, missing facts surface as core rejections, and there is no proof to store |
| H2: trait laws | A hole never applies a trait law; code calls the law (`T::law(n)`), as `gen.trait.laws` already says | Keep law search: candidates multiply as laws × visible arguments, and the search exceeds `logic.hole.narrow` |
| H3: relevant facts | `linear` is given only the facts with no atoms and those connected to the goal's atoms; a goal with no atoms is given every fact; a dead branch shown by unrelated facts needs `unreachable(_)` | All facts: cost grows with unrelated facts (68 µs against 2.3 µs per obligation with 32 of them), and they use up the procedure's budgets |
| H4: certificates | `linear` returns a certificate checked by a certificate checker written as a `logic fn` and proved sound once (proof by reflection); until that proof can be written, a certificate rule in the core, recorded as trusted and tracked by `linear-certificate-trusted-rule` | A kernel term built from arithmetic lemmas: large and slow to check. A permanent certificate rule in the core: new trust |
| H5: algorithm | Simplex with branch-and-bound over arbitrary precision, with a budget in deterministic steps; the procedure and the budget defined in the Lean model, the number set by measurement | A floor in the specification, with the procedure and budget above it left to the implementation: the algorithm can change freely, but programs past the floor can break when it does. Or keep Fourier–Motzkin with its 256-row and 2^62 limits, or the Omega test |
| H6: case analysis | Inequalities and natural subtractions decided by cases, both ways, within the budget; with the types the elaborator has, `0 <= x` for a `Nat` atom and the exact value of a natural subtraction | Commit to one side only when the other is refuted, as now (choice 3 of `linear-procedure-scope`), and no sign for atoms (choice 1) |
| H7: failure reports | A failure reports a counterexample when one is found, or that the budget was reached, with the fixes that apply | "Cannot prove" for every failure |
| H8: proof store | Store certificates in RFC 0013's build store under a key of the normalized goal and relevant facts; look them up before searching; re-check every hit | Search again whenever an item changes |
| H9: shorter routes | The search may take shorter routes than the three steps of `logic.hole` (a conjunct of a fact, splitting `&&`, assuming the left of `==>`, a known implication applied to a premise in scope), but finds nothing those steps would not; trait laws and unrelated Boolean contradictions go | List each route in the rule: the rule describes the implementation |

### Name lookup

| Decision | Recommendation | Alternative / consequence |
|---|---|---|
| G1: glob imports | Remove `use path::*`, for modules and enum variants; imports and re-exports are named | Keep: resolution 4 to 20 times named imports on the spike, rounds over the whole package, and each unqualified use depending on its absence from every globbed module |

### Configuration

| Decision | Recommendation | Alternative / consequence |
|---|---|---|
| C1′: gating in signatures | Nothing inside a signature is gated; configuration decides only whether an item exists | Keep: a signature differs per configuration and so does everything that depends on it |
| C2: one public surface | Deferred | Shares signatures across targets and features; forbids feature-gated public API |

### Unused declarations

| Decision | Recommendation | Alternative / consequence |
|---|---|---|
| U1: unused imports | An error; re-exports count as used | A warning: dependency edges that nothing uses stay in the recorded dependencies |
| U2: unused parameters, `needs` entries, locals | Warnings unless named with `_` | Nothing: an unused `needs` entry costs every caller an obligation |

Cited facts (`prove!(goal) by linear(h1, h2)`) and names for anonymous
facts are not part of this RFC.

## Log

### 2026-12-05, RFC 0014

Raised with RFC 0014. In discussion the owner chose H2, chose option (a) for
H3 including explicit `unreachable(_)` where it is needed, and asked for H1,
H4, H5, H6 and H8 to be written as the proposal. H7, H9 and H10, the
choice in H5 between the Lean model and a floor, and H6's use of the types
of atoms are added for decision. Measurements are in `spikes/proof-search-costs/`.

### 2026-12-05, owner's answers

The owner agreed with H1 to H8, chose the procedure and budget in the Lean
model for H5, and had no preference on H9; H9 now lets the search take
shorter routes that find nothing the three steps would not, instead of
listing them, because applying an implication turned out to be a lookup of
a premise in scope rather than a search over pairs. The owner dropped
cited facts (formerly H10) for now. For H4, the owner accepted an interim
certificate rule in the core if the soundness proof cannot be written yet,
with [linear-certificate-trusted-rule](linear-certificate-trusted-rule.md)
to remove it.

### 2026-12-05, name lookup

Section 2 added after measuring name lookup (`spikes/name-lookup-costs/`).
The owner asked for the implementation findings to be filed and chose not
to take up always-binding pattern names now
([pattern-names-always-bind](pattern-names-always-bind.md)). The owner
chose G1: glob imports are removed, enum-variant globs included.

### 2026-12-06, configuration

Section 3 added. The owner chose C1′ and deferred C2, possibly for good.
Keying items by their selected text (C0) is filed as
[configuration-in-every-key](configuration-in-every-key.md).

### 2026-12-06, modules

Section 4 added. The owner agreed to no language change for module cycles
and import placement: M2 is deferred, imports-at-top dropped, and group-by-
group scheduling is filed as
[module-group-scheduling](module-group-scheduling.md). Tests without globs
qualify names.

### 2026-12-06, the rest of the list

Section 5 records that nothing about an item is read off another body
already. The owner kept automatic deref at a dot as it is and set aside a
budget for compile-time evaluation for now.

### 2026-12-06, unused declarations

After comparing with Go and Zig, the owner chose U1 (unused imports are
errors) and U2 (warnings for unused parameters, `needs` entries and locals
unless named with `_`). Section 7 added. The implementation findings from
that comparison are added to RFC 0013.
