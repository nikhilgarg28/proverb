# Conservative defined extern functions

2026-11-30

- Every defined `extern fn`, including private callbacks, now has a
  conservative interface: no generic or logical inputs, no nonempty
  `needs`, no borrowing modes or resource transfers, and only admitted
  C value types. Pure `gives` propositions and logical reasoning inside
  the body remain allowed. Before, foreign callers were bound by erased
  contracts only by convention. (`trust.abi`, `trust.abi.definition`,
  `trust.abi.values`, `trust.abi.callback`)
- Only unrestricted `pub extern fn` publishes a foreign name;
  `pub(mod)` and `pub(pkg)` do not. Export headers expose the layouts of
  the value types they mention; `pub struct` alone is source visibility.
  (`trust.abi.export`)
- No runtime validation is synthesized. The programmer writes explicit
  boundary functions. Core checking retains and validates the entry
  classification before erasure. (`trust.abi.checks`, `core.check.foreign`)

- `extern` can annotate any type declaration; unsupported representations
  are rejected. Defined extern interfaces require recursively qualified
  extern types. `pub extern` types publish standalone header declarations;
  aliases publish typedefs. Before, there was no explicit type opt-in.
  (`trust.abi.type`, `trust.abi.type.export`)
- Ordinary user-defined types and functions no longer promise a C ABI.
  Previously all structs, unions and arrays promised C layout and layout
  queries were described entirely by C's rules. Extern representations
  retain their C guarantee. (`types.struct`, `types.array`, `mem.layout`,
  `trust.layout`)
