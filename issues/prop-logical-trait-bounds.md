# Allow a proposition parameter with a logical trait member

- **Kind:** task
- **Status:** open
- **Blocks:** naming the generic probe witness for a map
- **Rules:** `logic.prop.decl`, `logic.prop.decl.parts`

## Reproducer

Check the declaration below. P0300 rejects the bound on `K`.
The map uses a logic function with an existential instead.

```proverb
use std::logical::ModelOf;
pub trait Key: Eq {
    logic fn hash_code(key: ModelOf<Self>) -> Nat;
}
pub prop Seen<K: Copy + Key>(key: ModelOf<K>) {
    Here => { true }
}
```

## Done when

Check construction and elimination across a package boundary. Include
a constructor condition that uses the logical member and a negative case
with missing trait evidence. Keep existing positivity and uniformity checks.

## Log

### 2026-12-28, PR #952

Found while writing the [five examples](https://github.com/nikhilgarg28/proverb/pull/952) with the driver from `6537054ed`.
