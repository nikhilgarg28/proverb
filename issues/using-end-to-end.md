# `using` from source to a running program

- **Kind:** task
- **Status:** open
- **Blocked by:** [using-end-to-end-choices](using-end-to-end-choices.md); [std-trusted-declarations](std-trusted-declarations.md)
- **Rules:** `ops.using`, `ops.using.block`, `ops.using.only`, `ops.using.key`, `ops.using.token`, `ops.using.pattern`, `ops.using.order`, `elab.hold`, `life.lend`, `life.lend.final`, `mod.std.trusted`

## Goal

A program in the first slice of
[design/using-end-to-end.md](../design/using-end-to-end.md) is type
checked, elaborated to core that the core checker accepts, built by both
backends, and runs as the model's interpreter says.

## Required behavior

- The model and the compiler's core admit a function with no body only as
  a tagged entry of a table of approved declarations, equal to its entry,
  or as a C import that mentions nothing the table defines. Runtime
  behaviour and layout come from the tag, never from a name. Rejected: a
  declaration that differs in a mode, an index, a `needs`, a `gives` or a
  type property; a missing tag; an unknown tag; a helper with no body that
  duplicates a token; an import that gives an `Alive`.
- A scope's `exit` is a checked function over the trusted `end`. A
  `RefMut` is read and written through without being consumed, by a
  binding that the source rule decided in E9 allows.
- The model's tests lend a struct with fields and a field place, plant
  mistakes with `lend_mut` and with a `using` in a loop, and have a litmus
  program rejected only by each of: releasing a hold that another hold
  keeps, exiting a scope with another implementation's `exit`, a `case` on
  a `bool` with an arm missing.
- `std::lifetime` declares what chapter 10 gives it. Its names are no
  longer on the resolver's provisional list.
- The name a `using` binds has the type its scope's `enter` gives. The key
  is local to the block. `*r` and `r.f` type check on `Ref` and `RefMut`.
- Elaboration writes the hold, the `enter`, and before the end of the block
  and every `return`, `break` and `continue` that leaves it, the `exit` and
  the `release`, in the order of `ops.using.order` with the ends of locals.
  A value that leaves the block is computed before them.
- The instances elaboration writes cannot share a name with a declaration
  of a program.
- A wrong `using` is an error with its own code before the core: a type
  with no `Scope`, `enter` or `exit` called by name, a key that leaves the
  block, a token moved or consumed, and a use of a held place that its
  mode forbids, on the place, a part of it or a place it is part of.
- What is outside the slice is P0300 where it is written.

## Out of scope

Type parameters and interfaces in the implemented core; associated types
in general; `?` out of a scope; several places lent under one key; `for`
over `&p`; `Ref::get`; closures that capture a reference; aliases; a table
for the memory primitives and token rules.

## Verification

Every step has its own tests. The model's litmus and random runs; `cargo
xtask check`; `cargo xtask diff-core`, including declarations mutated one
field at a time; `cargo test --workspace`; with elaboration, each accepted
example of the slice from source to core the checker accepts, and run; the
record's table of examples under `litmus/ops-using/` and
`litmus/life-lend/` accepted or rejected from source as named, with their
`run` lines matched by the C and Cranelift builds and by the model's
interpreter. Each new check weakened in turn and seen to fail a test.

No step from the compiler's core on merges unless a checker in the
compiler that covers holds, scopes and the admission check is on `main`.

## Log

### 2026-12-01, design proposed

Raised with [design/using-end-to-end.md](../design/using-end-to-end.md),
which is proposed. No work starts until the owner has decided E1 to E7.

### 2026-12-01, review of PR #35

Revised with the record: the admission check and tags, `exit` checked,
`RefMut` kept, names that cannot collide, the hold check by mode and
overlap, tests in every step and the gate on a checker. The decisions are
now in [using-end-to-end-choices](using-end-to-end-choices.md).
