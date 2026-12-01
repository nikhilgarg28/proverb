# A Lean reference for name resolution

- **Kind:** task
- **Status:** open
- **Rules:** `mod.prelude`, `mod.coherence`

## Goal

A second implementation of name resolution in Lean, written from the
specification by someone other than the author of
`compiler/crates/resolve`, compared with the compiler on every pull
request ([lean-references](../design/lean-references.md)).

## Required behavior

- The compiler writes the parse trees it resolves and the resolved tree it
  produces, each in one format from one schema.
- The Lean resolver reads the compiler's parse trees, with the standard
  library's, and writes the declaration each use of a name refers to, or
  the code of each error (P0100 to P0199).
- Compared: the verdict and the error codes; for each use of a name, the
  declaration.
- A construct one side covers and the other does not is reported and
  counted, not compared.

## Out of scope

The rewrites the resolve stage is to do (`for`, `using`, `?`, closures,
format literals) until the compiler does them.

## Verification

Run in CI on the litmus programs, the resolver's test cases, the examples
of the diagnostic pages and generated programs. Each rule of the Rust
resolver weakened in turn makes the comparison fail.

## Log

### 2026-11-30, design/lean-references.md

Raised with the record. First in the order.

### 2026-11-30, the reference

`lean/Reference/Resolve.lean`, compared by `cargo xtask lean-compare
resolve` in CI on the litmus programs, the test cases of the stages after
parsing, the examples of the diagnostic pages and the standard library:
no disagreement. It reports P0100 to P0104, P0108, P0110 and P0111; P0105
to P0107 and P0109 are not compared yet, and a program that imports a C
header is not compared. Four rules of the resolver weakened in turn each
made the comparison fail. It found one bug in the resolver and one choice
it had not listed (choice 12 of RESOLUTION.md). Still to do: generated
programs, the codes not covered, and every rule weakened. It was written
by the author of parts of the resolver, not by someone else.
