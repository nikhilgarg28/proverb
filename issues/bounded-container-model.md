# Lower a container model with generic bounds

- **Kind:** task
- **Status:** open
- **Blocks:** using the HashMap logical view directly through `model!`
- **Rules:** `types.logical.model.replace`, `gen.std.map`

## Goal

Carry the declared type bounds of a container through elaboration of
its `Model` implementation. The compiler must check that every well-formed
instance of the container has the same model in contracts and in Core.
An implementation cannot assume evidence unavailable from the type.

## Reproduction

`proverb check` reports P0300 on the model function even when the body
only projects a field.

```proverb-loose
use std::hash::Hash;
struct BoxedKey<K: Hash> { key: K }
impl<K: Hash> Model for BoxedKey<K> {
    type M = Snap<K>;
    logic fn model(s: Snap<Self>) -> Snap<K> { s.key }
}
```

Check both the projection and a model that calls a logical member
through a declared bound. Exercise an allocator parameter without
`Discard`. Check elaborated Core and the model comparison. Keep rejecting
uses of undeclared bounds and stronger conditional implementations.
No new blanket trait implementation or trusted reduction is needed.

## Log

### 2026-12-29, collections spec

The map currently uses `HashMap::view(snap!(m))` to name the checked
projection explicitly. The elaborator rejects bounded model functions
in `generic_binders` in `compiler/crates/elab/src/from_typed/logic.rs`.
