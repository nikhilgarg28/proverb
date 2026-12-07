# Functions callable in a constant

- **Kind:** decision
- **Status:** open

## Question

Functions callable in a constant, and whether one function can serve as both a runtime helper and a logic function. Two designs wait on it: `static mut` becoming a library cell `Slot<T>`, and the set-once cell `Once<T>` (`static.mut.model`)

## Where

[design/compile-time.md](../design/compile-time.md)

## Log

### 2026-11-30, restructure

Moved here from the list of open questions.

### 2026-12-03, RFC 0016

Macros need ordinary functions evaluated at compile time. The owner's
direction is one evaluator for both, built for macros first:
[macro-evaluator](macro-evaluator.md).
