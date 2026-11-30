# The parser

- **Kind:** task
- **Status:** closed
- **Closed by:** the pull request that added `compiler/crates/syntax` and `compiler/crates/driver`

## Goal

The first stage of [the compiler plan](../design/compiler.md): source text to a syntax tree, with diagnostics to [the standard](../design/diagnostics.md), and a command that runs it.

## Required behavior

- Every program in `litmus/` parses with no error.
- Any text is parsed to the end. The tree holds every token; one mistake is reported once.
- Every error has a code, a page in `diagnostics/`, a text rendering and a JSON rendering.
- The stage is in the compile-time log and the gate.

## Out of scope

A typed view of the tree, name resolution, and everything after. The grammar as a chapter of the specification ([surface-grammar](surface-grammar.md)). The examples in `spec/`, most of which are fragments and not files ([spec-code-fences](spec-code-fences.md)).

## Verification

`cargo test -p proverb-syntax`; `cargo xtask check`, which parses every litmus program and runs every example on every diagnostics page.

## Log

### 2026-11-30, the parser

`proverb-syntax`: a lexer and a hand-written parser with no dependencies, producing one array of nodes and tokens in source order. `prvb parse` and `prvb explain`. Twelve error codes, P0001 to P0016, each with a page.

Tests: the 110 litmus programs parse clean; 4,400 damaged copies of them and 3,000 random sequences of scraps are parsed to the end with every token in the tree and every error node reported; 22 recorded sets of messages, covering every code.

Measured on one thread: between 2.6 and 2.9 million lines a second, about 70 megabytes a second (`perf/log.jsonl`).
