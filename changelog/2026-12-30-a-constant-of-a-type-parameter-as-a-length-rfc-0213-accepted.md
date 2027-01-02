# A constant of a type parameter as a length (RFC 0213, accepted)

2026-12-30

- A const argument in the core may be a constant that names a generic parameter, such as `C::BLOCK` in `[u8; C::BLOCK]`
  (`core.syntax.const.arg`). It becomes a value when its arguments are known (`core.check.const.value`).
- The core follows what a program names, and refuses a constant or a size that needs itself (`core.check.const.order`).
- That order now also follows the types that a trait value hides (`const.eval.order`).
