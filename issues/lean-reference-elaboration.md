# A Lean reference for elaboration

- **Kind:** task
- **Status:** open
- **Rules:** `elab.table`, `elab.decides`

## Goal

A second implementation of elaboration in Lean, written from chapter 14
by someone other than the author of `compiler/crates/elab`, compared with
the compiler on every pull request ([lean-references](../design/lean-references.md)).

## Required behavior

- The compiler writes the typed tree it elaborates from, in one format
  from one schema, and the core it elaborates to, as it does now.
- The Lean elaborator reads the compiler's typed tree and writes a core
  program, or the code of each error (P0300 to P0399).
- Compared: the verdict and the error codes; each function's `needs` and
  `gives` terms and each `prove`, exactly; each function body by running
  both core programs in the Lean interpreter on the same arguments, with
  the same results and aborts required.
- Chapter 14 gains the term for each form of proposition (`elab.prop`), so
  that both elaborators write the same one.
- A construct one side covers and the other does not is reported and
  counted, not compared.
- It covers at least what the compiler's elaboration covers when it lands.
- The references live in a Lean library of their own, apart from the
  model of the core.

## Out of scope

Proof terms and holes (M5), erasure and code generation.

## Verification

Run in CI on the litmus programs, the elaboration test cases, the examples
of the diagnostic pages and generated programs
([program-generator](program-generator.md)). Each translation of the Rust
elaborator changed in turn (an operand order, a dropped `pack`, a weakened
term) makes the comparison fail.

## Log

### 2026-11-30, design/lean-references.md

Raised with the record. Third in the order.
