# Comparison chains

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0035; chains in the parser, type checking, elaboration and their Lean models
- **Rules:** `ops.precedence.chain`, `ops.compare.chain`, `ops.compare.chain.eval`

## Scope

`a < b < c` is an error today (`ops.precedence.chain`, P0014). Contracts
and quantifiers write `0 <= i && i < n` again and again.
[RFC 0035](../design/rfcs/0035-comparison-chains.md) lets comparisons
chain in one direction, as Dafny does.

## Decision

| # | Question | Options | Recommended |
|---|---|---|---|
| C1 | Which operators chain? | (a) one direction: `<` `<=` with `==`, or `>` `>=` with `==`; `!=` never; (b) only `<` `<=` or `>` `>=`; (c) any, as Python | (a) |
| C2 | Do `===` and `!==` follow `==` and `!=`? | (a) yes: `===` chains, `!==` does not; (b) neither chains | (a) |
| C3 | Is a chain short-circuit? | (a) yes, it stops at the first false link, as `&&`; (b) every operand is evaluated | (a) |
| C4 | A middle operand that is a place | (a) evaluated to its place once, compared by reference; (b) always copied into a temporary, so it must be `Copy` | (a) |

## Log

### 2026-12-09

Raised with RFC 0035. The owner decided C1 (a): comparisons chain, in one
direction, with `==` allowed in either and `!=` never (Dafny's rule).
C2 to C4 follow from C1 and the `&&` reading; they are recommendations.
