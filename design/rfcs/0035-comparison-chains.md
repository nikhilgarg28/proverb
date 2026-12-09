# RFC 0035: Comparison chains

- **Status:** draft
- **Issue:** issues/comparison-chains.md
- **Supersedes:** none

## Summary

Comparisons chain in one direction: `0 <= i < n` means `0 <= i && i < n`,
and `a == b == c` means `a == b && b == c`. A chain holds `<`, `<=` and
`==`, or `>`, `>=` and `==`; `===` counts as `==`. A chain that mixes
directions, or holds `!=` or `!==`, is an error that suggests `&&`. Each
operand is evaluated at most once, left to right, and the chain stops at
the first false link, as `&&` does. What a chain makes known is what its
`&&` reading makes known.

This revises `ops.precedence.chain`, which makes every chain an error
today (P0014), and adds `ops.compare.chain` and `ops.compare.chain.eval`.
The owner decided on 2026-12-09 that comparisons chain in one direction,
with `==` in either, as Dafny's do (C1 on
[comparison-chains](../../issues/comparison-chains.md)).

Accepting this RFC authorizes the proposed chapter 36 and its 12 package
examples. Nothing has run: one example parses today, and the others are
marked `unparsed` until the parser is built.

## Motivation

Contracts and loop conditions state ranges constantly:

```
fn get(v: &[u32], i: usize) -> u32 { if 0 <= i && i < v.len() { v[i] } else { 0 } }
fn mid(lo: u32, hi: u32) -> u32 needs(@(lo < hi && hi < 1000)) gives(@(lo <= result && result < hi)) { lo }
forall |i: Nat| 0 <= i && i < n ==> s[i] <= s[i + 1]
```

Each range writes its middle twice, and a typo in one copy (`i < n &&
j < m` for `i < m`) is easy to miss. The chained form says it once:

```
fn get(v: &[u32], i: usize) -> u32 { if 0 <= i < v.len() { v[i] } else { 0 } }
fn mid(lo: u32, hi: u32) -> u32 needs(@(lo < hi < 1000)) gives(@(lo <= result < hi)) { lo }
forall |i: Nat| 0 <= i < n ==> s[i] <= s[i + 1]
```

## Design

The rules are in
[spec/36-proposed-comparison-chains.md](../../spec/36-proposed-comparison-chains.md).

**Which chains.** A chain is two or more comparisons in a row with no
parentheses between them. Its operators all come from `<`, `<=`, `==`,
`===` (ascending) or all from `>`, `>=`, `==`, `===` (descending). A
chain of `==` alone is both. These are errors, each suggesting `&&`:

- `a < b > c`, mixing directions: it reads as "b is the largest", which
  the `&&` reading states only by accident of the operands;
- `a != b != c`: it reads as "all different", but `a != b && b != c`
  allows `a == c`.

**Meaning.** `e0 op1 e1 .. opn en` is `e0 op1 e1 && .. && e(n-1) opn en`
with each `ei` evaluated at most once. Each link is checked as the lone
comparison it is: its operands must be comparable by its operator, and its
result is `bool` (or a proposition, in a contract). The facts are the
`&&` reading's: the then branch of `if 0 <= i < n` knows both links, and
the third operand of `i < v.len() <= v[i]` is checked knowing the first
link, so `v[i]` is in bounds.

**Evaluation.** Left to right, stopping at the first false link. A middle
operand that is a place (`v[i]`, `x.f`, `*p`) is evaluated to its place
once and compared there by reference, as a lone comparison compares its
operands; no copy is made, so a non-`Copy` operand is fine. Any other
middle operand is evaluated into a temporary, dropped when the chain ends.
`0 < next(&mut c) <= 9` calls `next` once.

**What stays.** A comparison in parentheses is an operand like any other,
so `(a == b) == c` compares a `bool` with `c`, as in Rust. Ranges still do
not chain. The precedence of the comparison row is unchanged.

**Type arguments.** `f<T>(x)` is read by lookahead
(`syntax.expr.generic-args`, RFC 0028): `<` begins type arguments only if
they close with `>` followed by `(` or `::`. Every valid chain has its
operators in one direction, so a chain `a < b < c` never ends in `>`
and is never read as type arguments. `a < b > (c)` is read as a call, as
it is today; as a chain it would be an error anyway.

## Rules

| Rule | Examples |
|---|---|
| `ops.compare.chain` | `litmus-packages/comparison-chains/bounds-check.accept.json`, `litmus-packages/comparison-chains/contract-chain.accept.json`, `litmus-packages/comparison-chains/descending.accept.json`, `litmus-packages/comparison-chains/equality-chain.accept.json`, `litmus-packages/comparison-chains/equality-in-ascending.accept.json`, `litmus-packages/comparison-chains/link-types.reject.json`, `litmus-packages/comparison-chains/mixed-direction.reject.json`, `litmus-packages/comparison-chains/not-equal-chain.reject.json`, `litmus-packages/comparison-chains/parenthesized-bool.accept.json` |
| `ops.compare.chain.eval` | `litmus-packages/comparison-chains/fact-is-the-links.reject.json`, `litmus-packages/comparison-chains/middle-once.accept.json`, `litmus-packages/comparison-chains/short-circuit.accept.json` |

## Revised rules

| Rule | Revision |
|---|---|
| `ops.precedence.chain` | Comparisons chain as `ops.compare.chain` says; the comparison row of the precedence table reads "Chain". Text in chapter 36. |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Each link is typed alone; a chain's type is `bool`, or a proposition in a contract. |
| Contracts, logic and proofs | A chain in a proposition is the conjunction of its links. Facts are those of the `&&` reading (`logic.facts.flow`). |
| Ownership and permissions | A middle place is borrowed by both of its links, as a lone comparison borrows; a middle value lives in a temporary until the chain ends. |
| Erasure and runtime behavior | Elaboration writes the `&&` reading with the middle operands bound once. No new Core construct. |
| Modules, compilation and caching | None. |
| C interoperability | None. |
| Diagnostics | P0014 changes: a mixed-direction chain and a chain with `!=` or `!==` get their own messages, suggesting `&&`. A valid chain is no longer an error. |
| Trust model and Lean model | No trust change. The Lean grammar model and the elaboration model gain chains. |

## Alternatives

- **Keep Rust's rule** (no chains): no new semantics, but every range
  writes its middle twice, in exactly the code (contracts) where a slip is
  costly.
- **Ordering only, no `==`**: simpler to state, but `a == b == c` is common
  in specifications, and the C reading `(a == b) == c` changes no program
  that compiles today, since that form is an error now.
- **Python's chains** (any mix, `!=` included): `a < b > c` and
  `a != b != c` read as something they do not mean.
- **No short-circuit**: every operand evaluated. It loses the facts a
  later link needs (`i < v.len() <= v[i]`) and differs from `&&`.

## Prior art

- Dafny chains `==`, `<`, `<=` together or `==`, `>`, `>=` together:
  `A <= B < C == D <= E` is `A <= B && B < C && C == D && D <= E`, and
  `A < B > C` is not allowed (Dafny reference manual, numeric and boolean
  types).
- Python chains any comparisons, `!=` included, each operand evaluated
  once, stopping at the first false link.
- Rust rejects chains, with an error suggesting `a < b && b < c`.

## Unresolved questions

C1 is decided. C2 (`===` and `!==` follow `==` and `!=`), C3 (short-circuit)
and C4 (a middle place is compared in place) are on
[comparison-chains](../../issues/comparison-chains.md), each recommended
(a); they follow from C1 and the `&&` reading, and block only the
evaluation rule.

Implementation sequence, in one build PR after acceptance:

1. The parser reads a chain as one node with its operators in order, and
   reports P0014's two new messages; the Lean grammar model follows and
   `cargo xtask lean-compare parse` compares them.
2. Type checking checks each link alone; the Lean check reference follows.
3. Elaboration writes the `&&` reading with middle operands bound once,
   with the Lean elaboration model.
4. The examples' `unparsed` marks are dropped as each stage runs them.
