# Proverb

Proverb is a small systems language with proofs. This repository holds its
specification, the design record behind it, and a corpus of small programs
that the specification must accept or reject.

The compiler parses, resolves and type checks source, and compiles the
modelled core fragment to C11 or Linux x86-64 objects through the Cranelift prototype. The source elaborator and backend support a limited fragment;
the programs in `examples/` and `litmus/` are written against the
specification. The Lean model in `lean/` checks and runs core programs;
native executions are compared with it. The plan for the compiler is in
[design/compiler.md](design/compiler.md), and what its errors must look
like in [design/diagnostics.md](design/diagnostics.md).

## What Proverb is

- No garbage collector, no `async`, no `unsafe`.
- Compiles to C, with explicit extern interfaces for the C ABI, and imports C headers.
- Proofs are ordinary values, checked by a small kernel on Lean's type theory.
- Permissions are values too. Ownership of memory, and any other resource a
  library wants to define, is expressed with them and verified.
- Fast to compile: a module depends only on the signatures of what it imports.

Two rules shape the design:

1. **The language may know interfaces, never library types.** Syntax such as
   `v[i]`, `*r` and `?` is bound to an interface. `Vec`, `Box`, `Option` and
   the lifetime library are ordinary library code.
2. **Nothing a function needs is missing from its signature.** A function's
   `needs` and `gives` blocks list every proof and permission that flows in
   or out.

## Layout

| Path | Contents |
|---|---|
| `spec/` | The specification, as rules with identifiers; chapters 13 and 14 define the core and the elaboration into it |
| `design/` | Design records, the compiler plan, the diagnostics standard and the trust model |
| `litmus/` | Small programs that must be accepted or rejected, one question each |
| `litmus-core/` | The same in the core, exported from the Lean model |
| `issues/` | Open decisions, design work, tasks and soundness questions |
| `diagnostics/` | One page per error code |
| `lean/` | The Lean model of the core |
| `compiler/` | The compiler and the repository's checks |
| `examples/` | Larger programs from the design studies |

Anyone changing the repository starts with [AGENTS.md](AGENTS.md).

Start with `spec/README.md` for conventions, then `spec/01-overview.md`.

From `compiler/`, `cargo run -p proverb-driver -- erase <core.json>` prints
the runtime IR, `emit-c <core.json>` prints its C11 translation
unit, and `emit-header <core.json>` prints the approved public C interface.
All check the input first and accept raw programs or exported fixtures.
Only `pub extern` definitions publish foreign names; type qualification is
validated before erasure. The C output has no host entry-point convention. See
`compiler/crates/backend_c/README.md` for bindings and representation.
`cargo xtask diff-run --fuzz 200` compares C and Cranelift execution with Lean
(requires `cd lean && lake build export` and a C compiler with sanitizers; Cranelift memory operations are not sanitizer-instrumented).
`cargo xtask bench-backends --record` measures erasure, shared verification,
both code generators, external C compilation and linking. See
`compiler/crates/backend_cranelift/README.md` for the native prototype’s scope.

## Name

A proverb is a short saying that is true. A checked contract is the same
thing. The word also has "prove" inside it.

Source files end in `.prvb`. Packages and handles use `proverb-lang`.
