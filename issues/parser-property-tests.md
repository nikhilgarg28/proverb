# Property tests for the parser

- **Kind:** task
- **Status:** open

## Goal

The parser checked without a second implementation
([lean-references](../design/lean-references.md)): a mistake in
precedence, associativity or grouping changes what a program means, and
no later stage would notice it.

## Required behavior

- Every litmus program and test case printed back from its tree, fully
  parenthesized, parses to the same tree.
- Random expression trees, printed with the fewest parentheses the
  specification's precedence table allows, parse back to themselves.
- The precedence table the tests use is read from the specification, not
  from the parser.

## Out of scope

Error recovery and error messages, which the damaged-program tests cover.

## Verification

Each binding power of the parser changed in turn makes a test fail.

## Log

### 2026-11-30, design/lean-references.md

Raised with the record.

The specification has no table of operator precedence and associativity
yet: the parser's (`compiler/crates/syntax/src/exprs.rs`) is the only
statement of it. The tests need the table in the specification first.
