# Areas with no design

- **Kind:** design
- **Status:** later

## Scope

- The kernel: Lean's own, an independent kernel for the same theory, or one
  written for the part Proverb uses ([design/compiler.md](../design/compiler.md)).
- The core's serialized format.
- The remaining [package formats](package-formats.md) and
  [build interfaces](package-build-interfaces.md); the contents of the
  prelude; the format of a package's signature file. The package-management
  model is specified in [chapter 17](../spec/17-packages.md).
- The `Try` interface behind `?`, and conventions for error types.
- Whether an unused `Result` is an error.
- The stored-proof format.
- Sugar for an output the callee initializes, and partial declarations of
  imported structs, if bindings prove painful to write.
- The standard library's conventions for handles (the working assumption is
  `Drop`, with `!Discard` kept for protocols).
- Projection of a library reference through an enum payload.
- In the core: checking rules for closures and accessor extents in full; the
  model of lifetimes over the ledger; a mechanized version of chapter 13.

## Log

### 2026-11-30, restructure

Moved here from the list of open questions.

### 2026-12-01, package-management specification

The owner accepted a declarative manifest and lockfile, domain-based package
identity, Git/local distribution, and optional later registries. Chapter 17
records the model. Remaining wire formats, resolution details, and build
interfaces have focused issues; implementation is a separate task.
