# What the core knows ([design/core-contents.md](../design/core-contents.md))

2026-12-01

- The core knows no lifetime, reference or lending. The lifetime rules are
  trusted declarations of `std::lifetime`, checked from their signatures.
  Before, the core chapter said nothing about lifetimes, while the model of
  the core had a lending statement, a reference type and reads and writes
  through references. (`core.syntax.none`, `life.rules`, `life.lend`)
- Aliases, accessor calls and `using` are holds: `hold x = M p` to
  `release x`, checked by the core along each path. `enter` calls a
  scope's `enter`, and the token it gives is pinned to the hold until it is
  passed to `exit`; a helper may borrow it and nothing else takes it by
  value. That each entry makes a new lifetime is the promise of the
  trusted rule *New*, not of the core's names. Before, an accessor call held its arguments to the end
  of the enclosing statement or alias block, the core left the overlap
  rules of an alias to elaboration, and there was no core rule for
  `using`. (`core.shape`, `core.check.hold`, `core.check.accessor`,
  `core.check.alias`, `core.check.release`, `core.check.hold.exit`,
  `core.check.accessor.pass`, `core.check.enter`, `core.check.enter.token`,
  `elab.hold`, `elab.accessor-extent`)
- A hold is not released while a hold made from it is in force.
  (`core.check.release`)
- `assert` has a checked body in `std` and no form in the core.
  (`ops.assert`, `core.syntax.none`)
- Function pointer types, the address of a function and a call through a
  pointer are in the core. Before, the core had none.
  (`core.syntax.types`, `core.syntax.places`, `core.check.fn-address`,
  `core.check.call-pointer`)
- Interfaces are declarations in the core, and a call through a bound is
  checked against the interface. Dictionaries and specialization are
  chosen after checking. Before, elaboration turned an interface into a
  struct of function values and a bound into a dictionary parameter.
  (`core.syntax.decls`, `core.check.interface`, `elab.table`, `elab.dict`)
- `[T]`, `str` and `char` are core types. Element and range places carry
  the proof that they are in bounds, and an element is never moved out; an
  element is assigned by `replace`. `&mut` of a part of a whole place
  updates the whole's content, and opens the struct only where a sibling
  field's type mentions the field the path goes through, at any level of
  the path; overlapping parts of one call need a proof that they are
  apart. Before, the core had only `p[o]` on arrays, no
  proof of bounds, and the rule that arguments do not overlap unless both
  are `&`. (`core.ctx.unsized`, `core.check.element`, `core.check.len`,
  `core.check.call.part`, `core.check.apart`, `values.element.move`,
  `elab.element`)
- Statics are place roots of the core and `static mut` storage has an
  address constant and trusted `acquire` and `release`. Before, the core
  had no statics. (`core.check.static`, `core.check.static-mut`,
  `core.dyn.static`)
- A function of `std` may be a trusted declaration; outside `std` only an
  imported C function states something unchecked. Before, the C import was
  said to be the only such place, though the memory primitives were
  already trusted. (`mod.std.trusted`, `trust.no-assume`)
