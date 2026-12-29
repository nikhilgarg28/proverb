# Tuple pattern on an indexed edit in the map proof

- **Kind:** task
- **Status:** open
- **Rules:** `ops.index`

## Reproduction

In [the public client](../examples/hashmap/tests/updates.prvb) replace

```proverb
let entry = edits[i];
let (other, replacement) = entry;
```

with

```proverb
let (other, replacement) = edits[i];
```

Run `proverb test --manifest-path examples/hashmap/Proverb.toml --test updates --verify-incremental -j 1`.
Both fields are copyable. Keep the bounds check and the existing
obligations for preserving a different key. Removing the guard
`key != other` must still prevent the client from proving its result.

## Log

### 2026-12-29, PR #952

On `6537054ed`, the direct pattern produces P0300 about a binding by
reference to different places on different paths. Naming the same
element and then destructuring it checks. The direct copy by itself
also checked in a smaller generic loop that matched the option and
updated only a local variable. Keep the original loop with its calls
and proof updates as the reproducer until the cause is isolated.
