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
| H4: certificates | `linear` returns a certificate checked by a certificate checker written as a `logic fn` and proved sound once (proof by reflection) | A kernel term built from arithmetic lemmas: large and slow to check. A certificate rule in the core: new trust |
| H5: algorithm | Simplex with branch-and-bound over arbitrary precision, with a budget in deterministic steps; the procedure and the budget defined in the Lean model, the number set by measurement | A floor in the specification, with the procedure and budget above it left to the implementation: the algorithm can change freely, but programs past the floor can break when it does. Or keep Fourier–Motzkin with its 256-row and 2^62 limits, or the Omega test |
| H6: case analysis | Inequalities and natural subtractions decided by cases, both ways, within the budget; with the types the elaborator has, `0 <= x` for a `Nat` atom and the exact value of a natural subtraction | Commit to one side only when the other is refuted, as now (choice 3 of `linear-procedure-scope`), and no sign for atoms (choice 1) |
| H7: failure reports | A failure reports a counterexample when one is found, or that the budget was reached, with the fixes that apply | "Cannot prove" for every failure |
| H8: proof store | Store certificates in RFC 0013's build store under a key of the normalized goal and relevant facts; look them up before searching; re-check every hit | Search again whenever an item changes |
| H9: other elaborator steps | List in `logic.hole` the structural steps the elaborator takes (a conjunct of a fact, proving each side of `&&`, assuming the left of `==>`, a Boolean contradiction); make applying a known implication to a known fact explicit | Keep them unlisted: the search does more than the rule says |
| H10: cited facts | Allow `prove!(goal) by linear(h1, h2)` and a block form that limits the facts holes see; require them only where the default reaches its budget | Mandatory citations: heavy once bare arithmetic is `Proved` |

H3 also needs every fact source to be nameable before H10 can be used
everywhere: branch, loop-exit, `match` arm and `&&` facts are anonymous
today.

## Log

### 2026-12-05, RFC 0014

Raised with RFC 0014. In discussion the owner chose H2, chose option (a) for
H3 including explicit `unreachable(_)` where it is needed, and asked for H1,
H4, H5, H6 and H8 to be written as the proposal. H7, H9 and H10, the
choice in H5 between the Lean model and a floor, and H6's use of the types
of atoms are added for decision. Measurements are in `spikes/proof-search-costs/`.
