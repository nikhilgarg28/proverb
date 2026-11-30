# Name resolution

- **Kind:** task
- **Status:** closed
- **Closed by:** the pull request that added `compiler/crates/resolve`

## Goal

The second stage of [the compiler plan](../design/compiler.md): what each
name in a package refers to, with the checks of chapter 16 that need no
types, diagnostics to [the standard](../design/diagnostics.md), and
`proverb resolve`.

## Required behavior

- Packages as directories, modules as directories, files of a module
  sharing names; four visibilities; imports in their three forms;
  signatures, field visibility, package cycles, coherence.
- Every error with a code and a page; errors that concern another file
  show that file's line.
- Files resolved in parallel; the stage in the compile-time log and the
  gate.

## Out of scope

Anything that needs types: which method a call means, the visibility of a
field used in an expression, overlapping implementations.

## Verification

`cargo test -p proverb-resolve`, and `cargo xtask check`, which runs every
example on every diagnostics page through the parser and the resolver.

## Log

### 2026-11-30, name resolution

`proverb-resolve` and `prvb resolve [--names]`. Ten codes, P0100 to
P0109, each with a page. 89 of the 110
litmus programs resolve with no error; the other 21 are recorded with the
names each uses and declares nowhere, or the error it is meant to have.
On one thread it resolves about two million lines a second of the litmus
programs, parsing not included.
