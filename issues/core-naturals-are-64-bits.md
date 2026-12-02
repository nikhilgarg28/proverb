# The compiler holds a natural of the core in 64 bits

- **Kind:** task
- **Status:** closed
- **Closed by:** unbounded Rust core naturals, decimal large-literal serialization and model differential regressions in the RFC 0005 build
- **Rules:** `logic.hole`, `core.syntax.terms`

## Goal

The model and the compiler's core checker give the same verdict on every program, including one whose terms hold a natural number of 2^64 or more.

## What happens now

A natural in a term of the model is unbounded. In the compiler it is `Node::Nat(u64)`, and evaluation leaves a sum or product that would not fit unevaluated. So the two differ:

```
facts:  not (1 <= 3 * (4611686018427387904 * d)),  d == 4
goal:   anything
```

The model evaluates the first fact to `false` once `d` is rewritten, and a false fact proves anything. The compiler leaves the product as written and proves nothing from it. The serialized form cannot carry a literal past 2^64 at all.

Nothing false is accepted by either. A program accepted by the model can be rejected by the compiler.

## Required behavior

Either the compiler's naturals are unbounded, or the model's evaluation is given the same 64-bit limit and the specification states it. Proved arithmetic on `u64` needs `pow2(64)` as a term, which decides for the first.

## Out of scope

The limit of `linear` on the size of a coefficient ([linear-procedure-scope](linear-procedure-scope.md)).

## How it is verified

`export search` in `lean/Export.lean` stops keeping its literals clear of products, and `cargo xtask diff-core` still finds no disagreement.

## Log

### 2026-12-02, the pull request that adds `linear` to the core search
Found by the comparison of the search on random questions: 3 disagreements in 20,000, each a literal product past 2^64 evaluated by the model and not by the compiler.

### 2026-12-02, type/numeric reconciliation build

The Rust store now interns unbounded naturals alongside its compact u64
representation. Closed evaluation, rewriting, global-to-function imports,
array index normalization and serialization preserve large values. The
Lean exporter emits decimal-string BigNat literals beyond u64; search
generation now includes large values and products instead of avoiding them.
The original rewrite counterexample and values above u128 are regressions.

`cargo xtask diff-core` reports 225 litmus programs, 20,000 random programs
and 20,000 search questions with zero disagreements. A deliberately weakened
overflow-evaluation path fails the regression. This closes only the
representation/evaluation mismatch; the separate linear coefficient bound
is unchanged. Typed unbounded logical Int integration and the full proof
kernel remain separate work.
