# Which kernel checks proof terms

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's C1 decision in the core-semantics review on 2026-11-30
- **Blocks:** M5

## Question

Lean's own kernel called from the compiler; an independent kernel for the same theory, with every accepted term exported and checked again by Lean; or a kernel written for the part of the theory Proverb uses.

## What it blocks

Milestone M5 of [the compiler plan](../design/compiler.md).

## Options

To be informed by a spike under `spikes/` that tries the first two.

## Decision

Implement the proof kernel independently in Rust and check it against
Lean's kernel, as the compiler's other checked stages are compared with
their Lean references. The accepted architecture and comparison contract
are in [the compiler record](../design/compiler.md#who-is-trusted).

This settles the implementation choice. Proof terms, the Rust kernel and
the comparison machinery remain to be implemented in M5.

## Log

### 2026-11-30, restructure

Moved here from the list of open questions.

### 2026-11-30, owner, core-semantics review (C1)

The owner chose an independent kernel written in Rust, checked against
Lean in the same way as the other stages. Recorded the choice in the
compiler design and trust model. No kernel implementation is claimed.
