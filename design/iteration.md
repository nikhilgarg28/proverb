# Iteration

A study of the forms of `for` and of iterators as values. It builds on
[handles](handles.md), [views](views.md) and
[owning closures](owning-closures.md). Nothing here is in the
specification.

## Four ways to go through a collection

| Form | Items | Control flow | Facts across steps | Needs |
|---|---|---|---|---|
| `for i in a..b` | Integers | Ordinary | Use `while` | In the language |
| `for x in &xs`, `for x in &mut xs` | Places | Ordinary | Use the loop written out | `Walk` |
| `for x in xs` | Values, moved out | Ordinary | Use `while` | `IntoIter` and `Iterator` |
| `xs.each(..)`, `xs.try_each(..)` | Places | By the closure's result | None | Nothing |
| An iterator over `Ref<k, T>`, with adapters | `Ref<k, T>` values | Ordinary, in a `for` | Use `while` | The lifetime library and owning closures |

## Closures: `each` and `try_each`

```
users.each(|user| { total += user.score; });

users.try_each(|user| {
    if user.expired() { return Err(Error::Expired(user.id)); }
    Ok(())
})?;
```

`try_each` stops at the first error and returns it, so the caller's `?`
leaves the function. This is enough for stopping early, for finding, and
for skipping.

**What it cannot do is keep a fact.** A closure type has no contract, and
a place the closure captures by `&mut` is an argument whose value is
unknown after each call. The body of the first example cannot know
anything about `total` when it starts. So this form is for code with
nothing to prove about the result.

## By place: `for x in &xs`

Defined by `Walk` ([handles](handles.md)). The collection is aliased for
the loop, so it cannot change shape.

**Items that are not places.** The characters of a string are decoded, not
stored. A second interface covers a walk whose items are values:

```
interface Scan: Slots {
    type Out: Copy;
    fn get(&self, s: Slot) -> Out
        needs(@(live(arrangement(snap(self)), s)));
}
```

`for c in &text.chars()` uses it: `chars()` is a view of the string
([views](views.md)) whose slots are character positions and whose `get` is
`decode_at`. Where a type implements both `Walk` and `Scan`, `for` uses
`Walk`.

**Several walks of one collection** are views: `&map.keys()`,
`&map.values()`, `&text.bytes()`.

## By value: `for x in xs`

```
interface Iterator<P = ()> {
    type Item;
    fn next(&mut self) -> Option<Item> needs(&P);
}

interface IntoIter {
    type Iter: Iterator;
    fn into_iter(self) -> Iter;
}
```

`for x in e { body }` means:

```
{
    let mut it = e.into_iter();
    loop {
        match it.next() { Some(x) => { body } None => break }
    }
}                                   // `it` goes out of scope here
```

- An iterator implements `IntoIter` as itself.
- The iterator is an ordinary owned value: a vector's holds the buffer and
  a position, and its `Drop` drops what was not taken.
- **A `!Discard` iterator cannot be used this way**, because nothing ends
  it when the loop does. A vector that takes its allocator per call is
  emptied with `pop` in a `while`, and then released.
- A permission `P` that `next` needs is found in scope, like any other.

A loop that must keep a fact about what has been taken is written with
`while` and `next`. An iterator may offer a logic function for what
remains, with `next` stated against it; `for` does not use it.

## Iterators as values, with adapters

A second-class borrow cannot be held in a value, so an iterator over a
borrowed collection holds a `Ref<k, [T]>` from the lifetime library.

```
struct Iter<k: Lifetime, T> { src: Ref<k, [T]>, at: usize }

impl<k: Lifetime, T> Iterator<Alive(k)> for Iter<k, T> {
    type Item = Ref<k, T>;
    fn next(&mut self) -> Option<Ref<k, T>> needs(&Alive(k)) { .. }
}

struct Filter<I, F> { inner: I, keep: F }
struct Map<I, F> { inner: I, f: F }
```

```
xs.shared(|k, r, alive| {
    let mut total = 0;
    for s in r.iter().filter(move |x| x.deref().active).map(move |x| x.deref().score) {
        total += s;
    }
    total
})
```

- Items are `Ref<k, T>`, which are `Copy` values and may be collected.
- The adapters store closures, which must own what they capture
  ([owning closures](owning-closures.md)). A `Ref` is a value, so it may
  be captured.
- Each adapter is generic in the iterator and the closure, so a chain is a
  nested type resolved statically.

## Decisions needed

| # | Decision | Recommendation |
|---|---|---|
| I1 | `each` and `try_each` in the library | Yes |
| I2 | `Scan` for walks whose items are values | Yes |
| I3 | `for x in e` by `IntoIter` and `Iterator`, for iterators that are not `!Discard` | Yes |
| I4 | `for` gives the body no fact about earlier steps, in any form | Yes; this is the rule for ranges already |
| I5 | Iterators over `Ref<k, T>` and adapters as a library | Yes, after owning closures |

## Not done

- How `for` chooses among the forms when an expression fits more than one
  is stated only for `Walk` against `Scan`.
- A way to name the slot or the count inside `for x in &xs`.
- `zip` of two walks without the lifetime library.
- No iterator or adapter has been written in full.
