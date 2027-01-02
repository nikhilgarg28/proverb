# Third review corrections

2026-11-29

- A stored value's permissions have a home: the initialized cell. Before,
  the core named two homes, the logical context and a whole place, and
  could not say where a vector's buffer token is once the vector is moved
  into the heap. (`core.ctx.own`, `core.ctx.own.cell`, `mem.cell.owns`)
- A match on a proof produces a proof, and a witness does not leave it as
  a value. Before, matching bound a witness as a logical value, so two
  proofs of one proposition built from different witnesses could be told
  apart, which proves a falsehood. A witness needed as a value is a
  logical result. Choice is a library function. (`logic.prop.match.proof`,
  `logic.prop.witness`, `logic.choice`)
- A `prop` arm is written `Arm(witnesses) => { condition }`, and a proof is
  built with `Name::Arm(witnesses) @ proof`. (`logic.prop.decl`,
  `logic.prop.build`)
- An alias fixes the indices of its place at the binding. (`values.alias`,
  `core.check.alias`)
- Returning a `&mut` alias from an accessor passes the access to the
  caller instead of ending it. (`core.check.accessor.pass`)
- The memory permissions and primitives accept element types that are not
  `Discard`. Before, `take`, `init` and `move_range` had unmarked
  parameters, so a vector of linear elements could not be justified.
  (`mem.class.param`)
- `Raw` is declared `!Discard`.
- A destructor is checked as taking `self` by value, so it may leave
  fields moved out. Before, the core's return rule for `&mut` parameters
  rejected what the surface allows. (`core.check.drop-def`)
