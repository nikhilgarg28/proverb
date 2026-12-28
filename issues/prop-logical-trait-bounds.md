# Allow a proposition parameter with a logical trait member

- **Kind:** task
- **Status:** closed
- **Closed by:** PR #973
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

### 2026-12-28, PR #973

`core.decl.prop` includes the interfaces of the bounds in a proposition's
parameters. The elaborator now binds them in the order of an ordinary
logic call. A run-time parameter keeps its snapshot and model separate.
The type checker resolves the evidence once per application and checks
associated type equalities. Incremental replay remaps the selected
implementations along with the types.

The four `proposition_interfaces_` tests in
[build_commands.rs](../compiler/crates/driver/tests/build_commands.rs)
cover a downstream constructor and elimination, an edit of the public
condition, missing evidence, a wrong associated type, a growing trait
cycle and a slot witness that passes a key to a helper requiring the
inherited bounds. The witness for an empty slot fails where a live pair
is required. The ordinary recursive proposition and positivity checks
are unchanged.

The [map experiment](https://github.com/nikhilgarg28/proverb/pull/952)
uses a private proposition inside the existing public predicate. All nine
client tests passed. Advancing the witness by one slot failed with P0312.
