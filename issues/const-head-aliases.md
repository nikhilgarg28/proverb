# Repeated const parameters in implementation heads

- **Kind:** decision
- **Status:** open
- **Blocks:** Reconciliation of chapter 138 and the Lean declaration and application judgments
- **Rules:** `gen.impl.const`, `gen.impl.coherence`, `types.arg.const`

## Question

May an implementation use a const parameter more than once, directly or through a transparent alias?

```proverb-loose
struct Grid<const R: usize, const C: usize> {}
type Square<const N: usize> = Grid<N, N>;
type Four = Grid<4, 4>;
trait Mark {}
impl<const N: usize> Mark for Square<N> {}
```

Consider `impl Mark for Four {}` separately. The first head writes one
parameter and expands to two occurrences. The second writes no argument
and expands to two fixed values.

[Chapter 138](../spec/138-proposed-constants.md#const-parameters) requires
distinct const parameters and says a value never chooses an implementation
or a member. It leaves the point of counting implicit. The
[orphan rule](../spec/16-modules.md) explicitly normalizes transparent
aliases for its own test. [Decision 2](../design/decisions/generic-defaults-infer-first.md)
gives the order of inference and defaults. The declarations that permit
defaults are a separate question in [FE-4](consistency-audit.md#fe-4-generic-parameter-defaults-have-no-normative-text-the-lean-model-invents-five-rule-ids-and-departs-from-decision-2).

## Options considered before the owner decision

1. Check the expanded head, retaining the origin of each argument before
   evaluating it. Both examples fail. Replacing an alias with its definition
   preserves admission. This also handles a permitted default that introduces
   a fixed value. Diagnostics need to trace the expansion.
2. Check only the written slots. Both examples pass this gate. A later
   applicability check must enforce the equality or fixed values, so an
   admitted head can exclude well-typed tuples of const arguments.
3. Check both forms. Both examples fail, and a fixed argument discarded by
   an alias would also fail. This adds an extra source restriction even when
   the expanded head can match every tuple.

The first option was the initial recommendation. It makes every tuple of
const arguments applicable after ordinary matching.

## Log

### 2026-12-28, PR #933
The Lean proof of substitution for arbitrary const values requires distinct
binder identities in the positions used for matching. A repeated identity
forces equality of the two values.

### 2026-12-28, owner decision in the grounding thread

The owner chose a fourth option. Allow both spellings. Require bare
parameters, check repeated values after selection and keep fixed literals
forbidden. The equality check can fail at a use without making another
implementation eligible. [RFC 0178](../design/rfcs/0184-repeated-const-parameters.md)
records this amendment to the once-only sentence of RFC 0138.

- Lean pending `gen.impl.const` — PR #933 tracks admission, ordinary selection and equality at application separately. Existing checker agreement on repeated parameters needs a new proof.


### 2026-12-28, independent review

The review identified two boundary cases. The amendment spells out the
bare-parameter check before and after alias expansion. It also adds a pair
of inherent-method examples in which premature filtering could select a
trait method instead. The owner’s choice is recorded in the
[decision register](../design/decisions/const-impl-equality-after-selection.md).

### 2026-12-29, RFC numbering

PR #920 also uses 0178. The record in this PR now has number 0184.
Only the number and links changed.
