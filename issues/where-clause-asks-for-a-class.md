# A `where` clause that asks an associated type for `Discard` or `Send` does nothing

- **Kind:** task
- **Status:** open
- **Blocks:** nothing
- **Rules:** `gen.assoc.discard`, `types.class.send`

## Task

`where T::Item: Copy` lets a body copy a `T::Item`, and a call has to show
it. The same clause with `Discard` or `Send` is accepted and has no effect:
the body may not rely on it, and a call isn't checked for it.

```proverb-loose
trait Src { type Item: ?Discard; fn get(&self) -> Self::Item; }
fn drops<T: Src>(t: &T) where T::Item: Discard { let _x = t.get(); }   // P0311
```

Nothing wrong is accepted, since a body that relies on the class is
refused.

**Done when** both classes work as `Copy` does, in the type checker and in
its Lean model, with an example of a call that is refused for each.

## Log

### 2026-12-26

Found while building `types.class.send`.
