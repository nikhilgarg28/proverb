# `Some`, the static trait value type

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance of RFC 0066; acceptance of RFC 0016's revision (its S1, per-field `require`); results with a hidden type
- **Rules:** `gen.some.type`, `gen.some.position`, `gen.some.hide`, `gen.some.opaque`, `gen.some.param`, `gen.some.result`, `gen.some.let`, `gen.some.identity`, `gen.some.compile`, `gen.some.compile-time`, `gen.some.core`

## Question

[RFC 0066](../design/rfcs/0066-some.md) proposes `Some<|S: B| -> Body>`,
the static counterpart of `Any` that RFC 0012 reserved (issues/trait-values.md,
item 9; the name was chosen in decision 3g). The macros RFC needs a
`Some` value per compile-time value. Which of the following should it be?

## Decisions

### S1. When two results of a function have the same type

- **(a) Same run-time function, same generic arguments** (recommended).
  `a = evens(4)` after `let a = evens(3)` is accepted, as in Rust and
  Swift. A compile-time-only function gives a fresh type per call, which
  the macros need; its signature says which rule applies.
- **(b) Never: a fresh opaque type per call, everywhere.** One rule for
  both kinds of function, but a loop that reassigns an iterator needs a
  named struct.

### S2. Where `Some` may be written

- **(a) Results, parameters and `let` types, and inside them** (recommended).
  What Rust and Swift allow in stable code, plus `let`, which the macros
  use.
- **(b) Results only.** The macros' helpers (`copy_of(g: Some<..>)`) would
  write a generic parameter and a `require` target of another form.
- **(c) Also fields and aliases, by a hidden type named at module level**
  (Rust's `type X = impl Trait`). More to specify; can follow later.

### S3. How a value is hidden

- **(a) Implicitly, where its type is checked against a `Some` type**
  (recommended). The expected type already says it; `Some(e)` is
  `Option`'s.
- **(b) A written form under another name, `hide(e)`.** Explicit, as
  `Any(e)` is, at the cost of noise at every return.

### S4. What the core sees

- **(a) An abstract type per function, arguments and binder, checked as a
  type parameter; erasure substitutes the hidden type** (recommended).
  Checking stays signature-only.
- **(b) The hidden type itself.** Simpler elaboration, but checking a
  caller depends on the callee's body.

### S5. What the hidden type may mention

- **(a) The function's type and const parameters freely; an open logical
  name (a key) only if the signature mentions it** (recommended), as
  `gen.any.keys` requires of `Any`.
- **(b) Everything in scope, captured implicitly** (Rust 2024). Shorter,
  but a caller cannot see which keys a value carries.

### S6. Compile-time values

- **(a) A value of a `Some` type during compile-time evaluation carries
  its hidden types, each value its own; code is typed once** (recommended,
  and what RFC 0016 requires).
- **(b) One hidden type per declaration at compile time too.** Rejects the
  per-field loop the macros need.

### S7. Trait methods

- **(a) No `Some` in a trait method's signature** (recommended). An
  implementation fixes its result types through associated types already.
- **(b) Allow it, one hidden type per implementation** (Rust's return
  position `impl Trait` in traits). Needs a rule for calls through a
  bound, where the implementation is not known.

## Log

- 2026-12-12: the coordinator asked for this RFC as 0066 so that RFC 0016's
  revision can be accepted. The macros thread confirmed the shape: per-value
  hidden types for compile-time-only functions (by signature), `Some` in
  results, parameters and `let` types only, `Copy` through the body, a
  written `Some` parameter as a `require` target.
