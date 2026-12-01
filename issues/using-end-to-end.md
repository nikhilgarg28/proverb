# `using` from source to a running program

- **Kind:** task
- **Status:** open
- **Blocked by:** the owner's decision on [design/using-end-to-end.md](../design/using-end-to-end.md); [std-trusted-declarations](std-trusted-declarations.md)
- **Rules:** `ops.using`, `ops.using.block`, `ops.using.only`, `ops.using.key`, `ops.using.token`, `ops.using.pattern`, `ops.using.order`, `elab.hold`, `life.lend`, `life.lend.final`, `mod.std.trusted`

## Goal

A program in the first slice of
[design/using-end-to-end.md](../design/using-end-to-end.md) is type
checked, elaborated to core that the core checker accepts, built by both
backends, and runs as the model's interpreter says.

## Required behavior

- The model's tests lend a struct with fields and a field place, plant
  mistakes with `lend_mut` and with a `using` in a loop, and have a litmus
  program rejected only by each of: releasing a hold that another hold
  keeps, exiting a scope with another implementation's `exit`, a `case` on
  a `bool` with an arm missing.
- `std::lifetime` declares what chapter 10 gives it. Its names are no
  longer on the resolver's provisional list.
- The name a `using` binds has the type its scope's `enter` gives. The key
  is local to the block. `*r`, `r.f` and `r.get()` type check on `Ref` and
  `RefMut`.
- Elaboration writes the hold, the `enter`, and before the end of the block
  and every `return`, `break` and `continue` that leaves it, the `exit` and
  the `release`, in the order of `ops.using.order` with the ends of locals.
- A wrong `using` is an error with its own code before the core: a type
  with no `Scope`, `enter` or `exit` called by name, a key that leaves the
  block, a token moved or consumed, a held place written or moved.
- What is outside the slice is P0300 where it is written.

## Out of scope

Type parameters and interfaces in the implemented core; associated types
in general; `?` out of a scope; lending a tuple; `for` over `&p`; closures
that capture a reference; aliases; covering holds and scopes in the fast
core checker.

## Verification

The model's litmus and random runs; `cargo xtask check`; `cargo xtask
diff-core`; `cargo test --workspace`; the new programs under
`litmus/ops-using/` and `litmus/life-lend/` accepted or rejected from
source as named, with their `run` lines matched by the C and Cranelift
builds and by the model's interpreter. Each new check weakened in turn and
seen to fail a test.

## Log

### 2026-12-01, design proposed

Raised with [design/using-end-to-end.md](../design/using-end-to-end.md),
which is proposed. No work starts until the owner has decided E1 to E7.
