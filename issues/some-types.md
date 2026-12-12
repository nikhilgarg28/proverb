# `Some`, the static trait value type

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-12, accepting RFC 0066 (PR #196)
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

- **(a) An opaque type definition per function and binder,
  `opaque f#i<P..>: B = H`, checked once by the core; abstract with bound
  `B` outside `f`; erasure substitutes `H`** (recommended). Checking stays
  signature-only, and nothing new is trusted. Costs one new core
  declaration form, Lean first.
- **(b) The hidden type itself.** Simpler elaboration, but checking a
  caller depends on the callee's body.

### S5. What the hidden type may mention

- **(a) The function's generic parameters, type, const and logical, and
  nothing else open: no named logical result, no `using` key; no logical
  binder in a `Some`** (recommended). Identity counts every generic
  argument, so a caller sees every key a value carries. Hiding over a
  named logical result would let two calls share one opaque type over two
  keys, and a reference outlive its key.
- **(b) Everything in scope, captured implicitly** (Rust 2024). Shorter,
  but a caller cannot see which keys a value carries.

### S6. Compile-time values

- **(a) A value of a `Some` type during compile-time evaluation carries
  its hidden types, each value its own; code is typed once; in a
  compile-time-only function an opaque type of a `let` or a call does not
  leave its block** (recommended, and what RFC 0016 requires). The block
  limit, as `gen.any.scope` for destructured types, keeps two values of
  different hidden types from meeting under one type.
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
- 2026-12-12: fresh adversarial review: 4 high (logical names in hidden
  types and identity; what an opaque type mentions; compile-time opaque
  types leaving their block; the core check of hidden types), 9 medium.
  Fixed in the RFC: no logical binders or logical results in hidden types,
  identity over every generic argument, mentions of opaque types defined,
  block scope at compile time, a core opaque type definition, revised
  `syntax.any.type`/`mod.prelude`, positions in expressions, the cycle
  rule, bodiless functions, RFC 0058 and spec interactions, more examples.
- 2026-12-12 15:12Z: owner decided S1 (a): same run-time function at the same generic arguments gives the same opaque type; a compile-time-only function's call gives a fresh one.
- 2026-12-12 15:13Z: owner decided S2 (a): parameters, results and let types, and inside them.
- 2026-12-12 15:16Z: owner decided S3 (a): hidden implicitly, by the expected type; no constructor or pattern.
- 2026-12-12 15:31Z: owner decided S4 (b), against the recommendation, after asking whether the type checker could check `Some` like a generic: the type checker enforces opacity and the core sees the hidden type itself. Accepted cost: a change to a function's hidden type re-checks its callers in the core. The opaque type definition is dropped.
- 2026-12-12 15:09Z: S1-S3 decided (a) as recorded above.
- 2026-12-12 16:01Z: owner decided S5 (a): only the function's generic parameters; no logical binders.
- 2026-12-12 16:03Z: owner decided S6 (a): per-value hidden types at compile time, opaque types of a let or call block-scoped in compile-time-only functions.
- 2026-12-12 16:04Z: owner decided S7 (a): no Some in trait method signatures; associated types. All decisions S1-S7 made; the RFC awaits the owner's acceptance.
- 2026-12-12 18:58Z: the owner accepted RFC 0066.
