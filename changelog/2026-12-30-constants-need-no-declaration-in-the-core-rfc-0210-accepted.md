# Constants need no declaration in the core (RFC 0210, accepted)

2026-12-30

- A constant with parameters is a logic fn and a function in the core, and so is a constant of a trait
  (`core.syntax.const.item`, `core.check.const.item`). RFC 0138 had a declaration for them.
- In generic code, an initializer may no longer name a constant by a path with an associated type of a type
  parameter in it, such as `C::Unsigned::BITS` (`const.impl.projected`). A constant could be defined by itself that way.
- An implementation may not need itself to meet a supertrait that has a run-time constant, as it may not for a supertrait with
  a law (`core.check.trait.acyclic`). A small Lean model proves that every constant then has a value.
