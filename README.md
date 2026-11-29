# Proverb

Proverb is a small systems language with proofs. This repository holds its
specification, the design record behind it, and a corpus of small programs
that the specification must accept or reject.

There is no compiler or checker yet. The programs in `examples/` and
`litmus/` are written against the specification and have not been run.

## What Proverb is

- No garbage collector, no `async`, no `unsafe`.
- Compiles to C, with the C ABI and C struct layout, and imports C headers.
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
| `spec/` | The specification, as numbered rules with examples; chapters 13 and 14 define the core calculus and the elaboration into it |
| `DECISIONS.md` | Every design decision taken so far, with its source |
| `OPEN.md` | Questions that are undecided or undesigned |
| `design/` | Design notes: explorations that have not become rules |
| `examples/` | Larger programs from the design studies |
| `litmus/` | Small programs with an expected verdict, one rule each |

Start with `spec/README.md` for conventions, then `spec/01-overview.md`.

## Name

A proverb is a short saying that is true. A checked contract is the same
thing. The word also has "prove" inside it.

Source files end in `.prvb`. Packages and handles use `proverb-lang`.
