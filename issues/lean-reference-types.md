# A Lean reference for type checking

- **Kind:** task
- **Status:** open
- **Rules:** `types.primitive`

## Goal

A second implementation of type checking in Lean, written from the
specification by someone other than the author of
`compiler/crates/types`, compared with the compiler on every pull request
([lean-references](../design/lean-references.md)).

## Required behavior

- The compiler writes the resolved tree it checks and the typed tree it
  produces, each in one format from one schema.
- The Lean type checker reads the compiler's resolved tree and writes a
  typed tree, or the code of each error (P0200 to P0299).
- Compared: the verdict and the error codes; the type of each expression
  and local; the function each call means; the mode of each argument;
  which numbers took their type by default (`types.primitive`).
- A construct one side covers and the other does not is reported and
  counted, not compared.

## Out of scope

Error messages beyond their codes; recovery after an error beyond what
the codes compared need.

## Verification

Run in CI on the litmus programs, the type checker's test cases, the
examples of the diagnostic pages and generated programs. Each rule of the
Rust type checker weakened in turn makes the comparison fail.

## Log

### 2026-11-30, design/lean-references.md

Raised with the record. Second in the order.

### 2026-11-30, the reference, first part

`lean/Reference/Types.lean` and `Check.lean`, compared by `cargo xtask
lean-compare types` in CI on the same programs as resolution's: each
function's signature, the type of each expression and local of a body,
and the errors P0200 to P0203, P0206, P0209 to P0213 and P0220, with no
disagreement. Bodies with logical code in them (`prove`, `using`,
`#(..)`) are not compared yet. Four rules of the type checker weakened in
turn each made the comparison fail. It found two places where the type
checker fell short of the specification, both fixed: the variable of a
`for` over a range had a type not known (`ops.for`), and a type parameter
used as a value was not reported. Still to do: the other codes, the
function each call means and the mode of each argument as items of their
own, logical code, generated programs. It was written by the author of
parts of the type checker, not by someone else.
