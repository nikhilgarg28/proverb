# Fixtures that expect a syntax error

- **Kind:** task
- **Status:** open
- **Blocks:** the build work of RFC 0004, whose rejected examples for obsolete spellings stop parsing once the parser rejects those spellings
- **Rules:** `gen.trait`, `mod.use`, `mod.use.c`, `mod.use.reserved`, `types.class.derive`

## Goal

A rejected example may be rejected by the parser, and still be a checked
fixture that cites the rule it tests.

## Required behavior

Today every example must parse. `cargo xtask check` reports an error for
any litmus program or package-case source with a parser diagnostic, also
when the case is a rejection whose expected error is that diagnostic. A
syntax error is tested only under `compiler/crates/syntax/tests/ui`,
which cites no rule.

- A rejected case can say that its error is the parser's. For such a case
  the check requires that the source does not parse and that the first
  diagnostic matches the expected error, and fails if the source parses.
- Every other case must parse, as now.
- A case so marked is left alone by any script that rewrites spellings.
- `pr-check` treats the mark as part of the expectation.

## Out of scope

Running any stage after the parser. Changing what the parser reports.

## How it is verified

A fixture marked as a syntax rejection passes when the parser rejects it
with the expected message, fails when the message differs, and fails when
the source parses. A fixture not so marked fails when it does not parse.
Each of the four is seen to happen.

## Log

### 2026-12-02, review of RFC 0004

Raised by the review of pull request 48. The RFC's rejections for
`interface`, `import`, `export` as a name and a class after a colon parse
only until the parser implements the RFC; after that they would fail the
check while the compiler behaved correctly. A leave to break the check
between two pull requests would not fix the final state.

Whether the mark is a field of the fixture or the cases move to the
parser's own tests with rule ids is S8 of
[rust-spellings-choices](rust-spellings-choices.md).

### 2026-12-02, package cases done

A package case may now mark its error `"stage": "syntax"`, and the
repository check enforces it. RFC 0004's four rejections of an old
spelling use it. A single-file program under `litmus/` cannot be marked
so yet, which is what keeps this open.
