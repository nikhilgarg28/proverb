# `unfold!` names a body ([RFC 0046](../design/rfcs/0046-unfold-term.md))

2026-12-10

- `unfold!(f(args))` is a logical term for one layer of `f`'s body, under
  RFC 0008's unchanged access rules (`logic.unfold.application`); it no
  longer is a proof of an equation.
- The equation `f(args) === unfold!(f(args))` is proved by a hole
  (`logic.unfold.scope`); a fact opens or folds where the expected type
  writes `unfold!` (`logic.unfold.open`).
- A signature may write `unfold!`, expanded at its declaration, so callers
  see the body; restated contracts use it instead of copied bodies
  (`logic.unfold.signature`, `gen.trait.contract.restate`).
