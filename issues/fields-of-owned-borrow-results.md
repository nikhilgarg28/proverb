# Project fields of concrete associated types returned by mutable accessors

- **Kind:** task
- **Status:** open
- **Blocks:** direct field updates through `Cow::to_mut` for custom owned records and tuples
- **Rules:** `core.syntax.places`, `core.ty.assoc`, `gen.assoc`

## Reproduction

In the [public Cow client](../compiler/crates/testkit/tests/source-runs/cow.prvb),
replace the first `c.to_mut().update(9, 42);` with the following block.

```proverb
{
    let slot = &mut c.to_mut();
    slot.revision = 42;
    slot.reading.value = 9;
}
```

The frontend accepts the access. Core rejects the emitted program with
P0907, reporting a field of a type that has no fields. The same happens
with `x.0.value = 42` in place of the whole tuple assignment in
[`different_owned_type`](../std/borrow/tests.prvb).

## Required behavior

Use the established associated type equality when projecting fields of
the returned place. Check direct stores and nested projections in both
examples, with the original release obligations. Keep rejecting access
to a field of an abstract associated type without such evidence. This
requires no new trusted declaration or permission to open a private field.

Run the public client across backends and the borrow module tests with
the direct assignments. Both must produce the same results as today.

## Log

### 2026-12-27, borrow API tests

Reproduced on a named record and a singleton tuple. Updating the record
through its checked method and replacing the tuple as a whole both
avoid projecting a field directly from the accessor result.
