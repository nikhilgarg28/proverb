# Whether a bare name in a pattern should always bind

- **Kind:** decision
- **Status:** later
- **Rules:** `mod.names.pattern`

## Question

Under `mod.names.pattern`, a bare name in a pattern is a constant or
payload-free variant if one is in scope, and otherwise a new binding.
Adding or importing a constant named `x` silently turns
`match v { x => .. }` from a binding into a comparison, and removing a
variant `Red` that a glob brought into scope turns `Red => ..` into a
catch-all. Every pattern name also depends on what is absent from scope,
which incremental builds must record.

- **A.** Keep the rule.
- **B.** A bare name in a pattern always binds; a constant or variant is
  written as a path, such as `Color::Red` or `self::LIMIT`.

## Log

### 2026-12-05, RFC 0014

Raised while studying name lookup for RFC 0014. The owner chose not to
take it up in RFC 0014 for now.

### 2026-12-10, RFC 0050

Carried to `main` with RFC 0050. Without glob imports the second hazard
above changes shape: a variant missing from a named import list makes its
arm a binding. RFC 0050 asks for a warning (its G5) and leaves this
question as it is.
