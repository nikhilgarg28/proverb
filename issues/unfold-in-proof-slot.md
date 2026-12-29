# What may a bare `unfold!` prove?

- **Kind:** decision
- **Status:** open
- **Blocks:** reconciling the module opacity witness with the term rule and the wording of postfix proofs
- **Rules:** `logic.fn.opaque`, `logic.unfold.application`, `logic.unfold.scope`, `logic.rewrite.by`, `mod.check`, `mod.signature`

## Question

Should the module example use an explicit equation and should chapter 5
distinguish a postfix expression from a proof of an equation? I recommend
both, preserving the term semantics already accepted in RFC 0046.

In [the module example](../litmus-packages/code-organization/logic-opacity.accept.json),
the parent has these declarations.

```
logic fn secret() -> u32 { 1u32 }
logic fn lemma() -> @(secret() === 1u32) { unfold!(secret()) }
```

The child calls `super::lemma()`. That checks the intended separation of a
body from the lemma available to clients. The problem comes earlier. Under
[chapter 22](../spec/22-logical-unfolding.md) the expression in the parent
has type `u32`. Opening and folding compare the types of proofs. Neither
turns an integer into a proof. The [accepted decision](unfold-term.md)
records migration of RFC 0008 examples. This example belongs to RFC 0006.

[Chapter 5](../spec/05-logic.md) still describes the old equation in the
proposed RFC 0008 paragraph on opacity. [RFC 0086](../design/rfcs/0086-rewrite-by.md)
also calls `unfold!(t)` a postfix proof immediately after requiring that a
postfix expression used as a proof have a proof value. It says the change
is syntactic. [Chapter 101](../spec/101-proposed-proof-strategies.md)
extends `by` to strategies and preserves the type distinction.

## Options

1. Keep the accepted term rule in all positions. Say that `unfold!(t)`
   is postfix and has the result type of the call. Use
   `prove!(secret() === unfold!(secret()))` as the lemma body, following
   [the equation example](../litmus-packages/logical-unfolding/equation-value.accept.json).
   Keep the signature, the child and the acceptance expectation intact.
2. Give a bare opening in a proof slot a second meaning that constructs
   an equation. This would change the accepted meaning and require a
   decision about how the expected type selects that meaning.

## Log

### 2026-12-28, grounding review for PR #933

Found while tracing signature-only uses of lemmas. The question concerns
source proof formation, independent of how Core seals bodies. No decided
example or accepted rule has been edited.
