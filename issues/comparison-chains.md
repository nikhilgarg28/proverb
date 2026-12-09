# Comparison chains

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner’s acceptance of RFC 0035 on 2026-12-09, recorded on PR #141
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
| C4 | A middle operand that is a place | (a) evaluated to its place once and borrowed shared until its second link, so a later operand cannot change it; (b) always copied into a temporary, so it must be `Copy` | (a) |

## Log

### 2026-12-09

Raised with RFC 0035. The owner decided C1 (a): comparisons chain, in one
direction, with `==` allowed in either and `!=` never (Dafny's rule).
C2 to C4 follow from C1 and the `&&` reading; they are recommendations.

### 2026-12-09, review

A fresh review found: `result` is not a name (examples now name results);
no rule for a later operand that changes a middle place (now borrowed
shared until its second link, with a rejection); the lookahead's hazards
across a comma and after `as`; the P0014 page, UI test and xtask case that
assert the old error; no example for `===`, `!==`, a parenthesized
operand, the order of links or the else branch; temporaries of types that
may not be dropped. All fixed in RFC 0035.

### 2026-12-09, C2 to C4 decided

The owner took the recommendation for each: C2 (a) `===` chains as `==`
does and `!==` does not; C3 (a) a chain stops at its first false link;
C4 (a) a middle place is borrowed shared until its second link. Every
question is decided; the issue closes when RFC 0035 is accepted.

### 2026-12-09, accepted

The owner accepted RFC 0035 (2026-12-09, 08:09 UTC) with every decision recorded above.
