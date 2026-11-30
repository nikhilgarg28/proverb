# Code for one target written in line

- **Kind:** design
- **Status:** later

## Scope

Code that differs by target is written today as one file per target under one signature ([design/compile-time.md](../design/compile-time.md)). That is heavy when one function or one constant differs. Consider a coarse condition written in line.

## The shape to examine

- At the level of a whole item only: a function, a constant, a type, an import. Not inside a body, and not on a field or a statement.
- On the target's architecture and operating system only. No user-defined flags.
- The compiler checks every combination, not only the one being built, so that code for another target cannot rot unseen. Every alternative of an item has the same signature.

## Questions it must answer

- Whether it replaces per-target files or sits beside them.
- What "every combination" costs in checking time, and whether the set of targets is closed.
- How a package's signature is stated when an item has alternatives.

## Log

### 2026-11-30, conversation with the owner

Raised by the owner.
