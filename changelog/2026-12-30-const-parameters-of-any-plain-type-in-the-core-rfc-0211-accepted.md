# Const parameters of any plain type in the core (RFC 0211, accepted)

2026-12-30

- A const argument in the core is a finished value of the parameter's type, such as `true`, `'x'` or a text, or a const parameter
  (`core.syntax.const.arg`). Two are the same when they are equal part by part (`core.check.const.arg`).
- The type of a const parameter may not lead back to the declaration that has the parameter (`types.param.const`).
