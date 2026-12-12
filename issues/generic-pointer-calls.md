# Calls through function pointers at generic types

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-12, accepting RFC 0062 (PR #189)
- **Blocks:** acceptance of RFC 0062; development builds of generic code that calls a pointer at its type parameter; trait value bodies with function pointers
- **Rules:** `fn.pointer.generic`, `gen.any.fn-type`

## Question

A shared generic body cannot call `f: fn() -> T`, because the pointer's
calling convention depends on `T`. A trait value's destructure is always
shared. [RFC 0062](../design/rfcs/0062-generic-pointer-calls.md) writes out
the chosen direction. Should it be accepted?

## Decisions

### P1. How shared code calls such a pointer

- **(a) Specialize in development builds; reject in trait values** (chosen
  by the owner, 2026-12-11).
- **(b) One by-address convention for every function pointer.** Any body can
  call any pointer, at a copy on every call.
- **(c) Leave it unsupported.**

### P2. How the code to specialize is found

- **(a) The parameter is declared `Closed`** (chosen by the owner,
  2026-12-12). Checking stays signature-only. `Closed` is already
  specialized in every profile and already excludes opened types, so the
  trait value case needs no rule of its own.
- **(b) Inferred from the bodies reached.** No annotation, but a
  destructure's acceptance depends on callee bodies, which revises
  `mod.check` and `gen.compile`. Members with their own type parameters stay
  unsolved.

### P3. Which positions of a pointer's type count

- **(a) Only parameters a by-value position holds inline** (chosen by the
  owner, 2026-12-12).
  `fn(&T)`, `fn(Ptr<T>)` and `fn(Vec<T>)` need no `Closed`. This fixes
  `&`/`&mut` parameters as passed by address.
- **(b) Every mention.** Simpler to state; rejects `for_each`-style
  callbacks.

## Log

- 2026-12-11: running `proverb run --chapter13` on the trait values build
  branch found that development builds refuse a call through `fn() -> T` in
  a shared body. The owner chose P1 (a). RFC 0062 drafted with P2 (b); a
  fresh review found that P2 (b) revises signature-only checking and misses
  member type parameters, so the draft now writes out P2 (a), pending the
  owner's choice.
- 2026-12-12: the owner chose P2 (a) and keeps the name `Closed`.
- 2026-12-12: the owner chose P3 (a). RFC 0062 marked proposed.
- 2026-12-12: the owner accepted RFC 0062 ("you can begin implementing").
