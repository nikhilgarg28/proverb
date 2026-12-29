# RFC 0184: Repeated const parameters in implementation heads

- **Status:** proposed
- **Issue:** issues/const-head-aliases.md
- **Supersedes:** none

## Summary

A square grid can have an implementation that requires equal dimensions.
The owner chose to permit a repeated parameter, both directly and through
a type alias. This amends the once-only sentence of
[chapter 138](../../spec/138-proposed-constants.md#const-parameters).
The other rules of RFC 0138 continue to apply.

## Motivation

```proverb-loose
struct Grid<const R: usize, const C: usize> {}
type Square<const N: usize> = Grid<N, N>;
trait Mark { fn mark(&self) -> u32; }
impl<const N: usize> Mark for Square<N> {
    fn mark(&self) -> u32 { 1 }
}
fn test(g: &Grid<3, 3>) -> u32 { g.mark() }
```

Expanding the alias writes `N` twice. The original rule would rule out
the expanded implementation even though the receiver determines a
unique value for `N` at every valid use.

## Design

1. Each written const argument in the receiver and trait arguments must
   name a bare const parameter of this implementation. Require the same
   of the slots after transparent aliases expand. A literal written in
   the head is forbidden even if an alias drops that argument.
   `Grid<N, N>` qualifies. `Grid<4, 4>` and `Grid<N, C::WIDTH>` fail.
2. Check overlap and select by ordinary type structure. A second
   implementation for `Grid<R, C>` overlaps the square one. The second
   declaration is illegal even in a program with no calls.
3. At a use of the chosen implementation or member, bind each parameter
   to its first argument and check each later argument against that binding
   under `types.arg.const.same`. At `Grid<3, 4>` the selection succeeds
   and the use fails. A proof of equality between distinct generic
   parameters cannot turn them into the same argument. There is no fallback.

These steps apply equally when one occurrence is in the receiver and
another in a trait argument. The implementation body has one binder for
each parameter. Each occurrence denotes that binder. An argument dropped
by expansion supplies no evidence for a parameter that a member needs
(`core.check.impl`).

At a receiver where an accessible inherent method takes precedence
(`mod.method.clash`), check its repeated parameters after that choice.
An unequal pair fails even if a trait method of the same name could
have accepted it.

## Rules

| Rule | Examples |
|---|---|
| `gen.impl.const` | `litmus-packages/constants/impl-repeat-direct.accept.json`, `litmus-packages/constants/impl-repeat-direct.reject.json`, `litmus-packages/constants/impl-repeat-alias.accept.json`, `litmus-packages/constants/impl-repeat-alias.reject.json`, `litmus-packages/constants/impl-repeat-fixed.reject.json`, `litmus-packages/constants/impl-repeat-overlap.reject.json`, `litmus-packages/constants/impl-repeat-inherent.accept.json`, `litmus-packages/constants/impl-repeat-inherent.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | The selected substitution must solve all occurrences. Coherence ignores the equality constraint. |
| Contracts, logic and proofs | Const identity follows chapter 138, including opaque associated constants. |
| Ownership and permissions | A repeated argument refers to the same parameter and introduces no place. |
| Erasure and runtime behavior | Equality is checked statically. Layout and instance identity use the actual arguments. |
| Modules, compilation and caching | A change to an alias body can change the required equalities at its uses. |
| C interoperability | The rule introduces no new type or layout. |
| Diagnostics | Report a fixed argument at the declaration, overlap at the conflicting declaration, and a disagreement at the use. |
| Trust model and Lean model | The model checks the chosen substitution. It needs no new axiom. |

## Alternatives

The once-only restriction makes every well-typed tuple of const values
applicable, at the cost of excluding squares. Checking the written
arguments alone would make expanding the alias change legality. Letting
equality participate in lookup would require a new overlap policy for
the general grid implementation.

## Prior art

Proverb already separates ordinary selection from logical-index obligations
in [chapter 7](../../spec/07-generics.md#implementations). Repeated const
parameters use that order with the existing const identity relation.

## Unresolved questions

The owner settled repetition and fixed arguments in the
[decision](../decisions/const-impl-equality-after-selection.md).
The separate issue of which declarations allow defaults remains in
[FE-4](../../issues/consistency-audit.md#fe-4-generic-parameter-defaults-have-no-normative-text-the-lean-model-invents-five-rule-ids-and-departs-from-decision-2).

The companion Lean work on #933 models the two phases. Checker
correspondence and Rust implementation follow separately. Run both
spellings at equal and unequal arguments, check the unused overlap and
fixed alias cases, and compare the source and Core judgments. The package
examples describe expected results. Parser checks alone establish syntax.
