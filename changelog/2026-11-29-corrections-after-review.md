# Corrections after review

2026-11-29

- Every type has a model: its structural model unless it implements
  `Model`. Before, a type had a model only if it declared one, and a
  generic container's contracts were ill-formed for an element type without
  one. `#[derive(Model)]` now only states the default.
  (`types.logical.model.structural`, `logic.capture`, `gen.derive.model`)
- A mutable accessor states what the yielded place first holds, and that
  fact is usable when the place is received. Before, `at_mut`, `cell_mut`
  and `range_at_mut` stated only the final value, so a caller could not
  prove what `v[0] += 1` does. (`fn.accessor.yield`, `mem.trusted`)

- A closure written without `move` cannot consume a capture. Before, it
  could capture a value by move, and a function that called it twice ran
  the consuming body twice. (`fn.closure.no-consume`)
- A borrowed shape is used through projections into the original place, and
  there is no mutable shape. Before, a shape by `&` or `&mut` was said to
  be an accessor over the same memory, which the layouts do not allow.
  (`gen.derive.shape.borrowed`, `gen.derive.shape.no-mut`)
- `find` says that the character occurs at the position returned and
  nowhere earlier, and that `None` means nowhere. `decode_at` relates the
  character to the bytes. Before, both contracts admitted wrong results.
  (`text.search`, `text.decode`)
