# The surface grammar is the parser's, not the specification's

- **Kind:** design
- **Status:** open

## Scope

The specification has no chapter on syntax: no lexical rules, no grammar, no table of precedence. The programs in `litmus/` and the examples in `spec/` use a syntax consistently, and the parser was written to accept all of them. Where they left a choice open the parser made one. [compiler/crates/syntax/GRAMMAR.md](../compiler/crates/syntax/GRAMMAR.md) describes what it accepts and lists those choices.

A design record should make the grammar a chapter of the specification, with rule markers, so that the parser has something to be wrong against.

## Questions it must answer

Each is a choice the parser has already made one way.

- How `f<T>(x)` is told from `a < b`. Now: by reading ahead for type arguments followed by `(` or `::`.
- Where a `{` after a name is a struct literal and where it opens a body.
- The table of precedence, in particular `==>` and `<==>` against `||`, and bitwise operators against comparisons.
- Whether comparisons chain. Now: an error.
- Which words are reserved. `needs`, `gives`, `by`, `take`, `derive`, `perm`, `mod` and `pkg` are now names except in one position each.
- Whether a string may span lines. Now: no.
- What attributes `#[..]` are. Now: kept and ignored.
- Whether `..` for "declarations that do not matter here" is part of the language or only of examples.
- Numbers: bases, `_` between digits, which suffixes.
- Whether Rust's spellings (`trait`, `use`, `mod`, `unsafe`, `'a`, `::<`, `pub(crate)`) keep dedicated errors. Now: each has one, with the fix.

## Log

### 2026-11-30, the parser

Raised with the parser, which had to choose.
