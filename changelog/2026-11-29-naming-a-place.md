# Naming a place

2026-11-29

- `let x = &p;` and `let x = &mut p;` bind an alias of a place that lasts
  to the end of the enclosing block. Before, a place could be used only in
  the expression that wrote it, so an accessor's result could not be named
  and nothing could be proved about it after the call. (`values.alias`,
  `core.check.alias`)
- `Option::get` in the arena example has its natural contract again.
