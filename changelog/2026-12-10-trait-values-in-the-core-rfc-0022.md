# Trait values in the core (RFC 0022)

2026-12-10

- New chapter 25: `core.any.type` (binders by position, one bound per trait,
  bounds in trait declaration order, equality is plain equality),
  `core.any.construct`, `core.any.witness` (open names and `Closed` checked
  wherever a bound is), `core.any.open` (one block-scoped open of a place),
  `core.any.close` (`pack`), `core.any.exit` (including a borrow into the
  payload returned through an accessor), `core.any.held` (logical trait
  values always held in `L`), `core.any.kernel` (one opaque kernel type) and
  `core.any.dyn` (the core's run time carries witnesses; tables are
  erasure's).
- Chapter 13: trait value forms in `core.syntax.*`; `core.check.take` and
  `core.check.put` treat a logical trait value type as a permission type;
  `core.dyn.state` gains witness cells and type bindings in frames;
  `core.dyn.erasure` and `core.dyn.steps` gain the new forms.
- `gen.any.type`: a binder's bound names each trait at most once. Before:
  repeats with different arguments were allowed.
- `core.any.held` and `core.any.kernel`, after acceptance and by the
  owner's decision: the snapshot of a logical trait value has the unit
  type, as a permission's does. Before: the opaque kernel type of its trait
  value type. Found while building the Lean model: the opaque constant
  would have to abstract terms, which needs their types.
- `core.any.open`, after acceptance and by the owner's decision: the
  statement writes the type of the place it opens, `open p: U as <S..> { s }`,
  and is rejected when `U` is not the place's type. Before: `open p as
  <S..> { s }`. Found while building the Lean model: with the type written,
  the opened names and their bounds are known before the body is checked.
