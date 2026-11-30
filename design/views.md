# Viewing a place as another type

- **Status:** parked

A study of how a place of one type is used as a place of another type over
the same memory. Nothing here is in the specification. The question is
parked: the need is real but narrow, and the cost is a general account of
unsized types. Iteration no longer depends on it ([iteration](iteration.md)).

## The need

| Wanted | In Rust |
|---|---|
| A map walked by its keys: `for k in &map.keys()` | `keys()` returns an iterator value holding a borrow |
| A string walked by characters | `chars()` returns an iterator value holding a borrow |
| Bytes treated as a path, an identifier, a validated message | A cast between a slice and a wrapper struct, usually `unsafe` |
| A number with a unit | A one-field struct; conversion by reference needs `unsafe` or a library |

In each, the same memory is seen through a second type that has its own
functions and its own interface implementations. Proverb cannot return a
value that holds a borrow, so the second type has to be reached as a place.

## What exists

A tuple of places is already a place: `(&mut x, &mut y)` may stand where
one place of tuple type is expected, and is defined as moving the parts
into a tuple and back.

## Proposal: a struct of one place is a place

A struct with exactly one runtime field is laid out as that field. So a
place of the field's type can be used as a place of the struct's type
without moving anything.

```
struct Keys<K, V> { map: HashMap<K, V> }

impl<K, V> HashMap<K, V> {
    fn keys(&self) -> &Keys<K, V> { Keys { map: &self } }
}
```

**The rule.** A struct literal whose one runtime field is given as a place,
with a mode, is a place of the struct's type at that mode. It refers to the
same memory. The struct's logical and proof fields are given as usual.

Everything else is what the language already says:

- **Going back** is field access: `keys.map` is a place of the field's
  type.
- **Who may do it.** Writing the literal needs the field to be visible, so
  only the struct's own module can create the view. A view type with an
  invariant is protected by the ordinary privacy rule.
- **Invariants.** A proof field must be supplied where the view is made.
  Through `&mut`, writing to the runtime field opens the struct and the
  proof must be given again before it closes
  ([values.open.dependent](../spec/03-values-and-places.md)).
- **The field may be unsized.** `struct Path { bytes: [u8] }` is then
  unsized, and `&Path` has the representation of `&[u8]`.

```
struct Path { bytes: [u8], clean: @(no_zero(bytes)) }

impl Path {
    fn from(b: &[u8]) -> &Path needs(ok: @(no_zero(b))) { Path { bytes: &b, clean: ok } }
    fn bytes(&self) -> &[u8] { self.bytes }
}
```

## What it gives

- `map.keys()`, `map.values()`, `text.chars()` as places with their own
  `Walk`, so one collection can be walked in several ways
  ([handles](handles.md)).
- Validated bytes as a type, with the validation a proof field.
- Units and other one-field wrappers used by reference at no cost.

## An observation about `str`

With this rule `str` could be written in the library as a view of `[u8]`
with `utf8` as a proof field, and string literals already reach library
types through the `Literal` interface. `str` is built in today. Moving it
to the library would be possible later and is not proposed here.

## What it does not give

- **A view with two runtime fields**, such as a slice paired with a
  position. That is a value holding a borrow.
- **The shapes used by derivation.** Those view a type as nested pairs,
  whose layout the compiler arranges; they are a separate built-in.
- **A view between unrelated types** of equal size. Only the one-field
  struct and its field.

## Decisions needed

| # | Decision | Recommendation |
|---|---|---|
| V1 | A struct literal with its one runtime field given as a place is a place | Yes |
| V2 | A struct with exactly one runtime field has that field's layout, and may be unsized if the field is | Yes |

## Not done

- The core rule: this should be the tuple-of-places rule with no copy, and
  that has not been written.
- Whether a view may be made from an alias, and what the alias then blocks.
- Enums with one variant and one field.
