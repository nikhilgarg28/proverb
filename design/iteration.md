# Iteration

A study of `for` over collections, iterators and their adapters. The
direction (decisions 1 to 5 below) is accepted; the rules are not yet in
the specification, and none of the code has been checked.

## The shape

There is one iterator interface. An iterator over a collection holds
references from the lifetime library, and the lifetime comes from a
`using` scope ([scopes](scopes.md)).

```
interface Iterator {
    type Item;
    type Needs;                                    // permissions next borrows
    fn next(&mut self) -> Option<Item> needs(&Needs);
}

interface Iterate {                                // by shared reference
    type Iter<k: Lifetime>: Iterator;
    fn iter<k: Lifetime>(self: Ref<k, Self>) -> Iter<k> needs(&Alive(k));
}

interface IterateMut {                             // by exclusive reference
    type IterMut<k: Lifetime>: Iterator;
    fn iter_mut<k: Lifetime>(self: RefMut<k, Self>) -> IterMut<k> needs(&Alive(k));
}

interface Consume {                                // by value
    type IntoIter: Iterator;
    fn into_iter(self) -> IntoIter;
}
```

For `Vec<T>`: `Iter<k>` yields `Ref<k, T>`, `IterMut<k>` yields
`RefMut<k, T>`, `IntoIter` yields `T`.

## `for`

`for x in e { body }` takes an `Iterator` and means

```
{
    let mut it = e;
    loop {
        match it.next() { Some(x) => { body }, None => break }
    }
}
```

There is one desugaring. Two short forms are defined by it:

| Written | Means |
|---|---|
| `for x in &p { body }` | `{ using r = p.lend(); for x in r.iter() { body } }` |
| `for x in &mut p { body }` | `{ using r = p.lend_mut(); for x in r.iter_mut() { body } }` |

Iteration by value is written `for x in xs.into_iter()`. The integer range
form stays built in, because it puts the bounds of `i` in scope
([ops.for](../spec/06-operations.md)).

`for` knows the interfaces `Iterator`, `Iterate`, `IterateMut` and `Lend`.
It knows nothing about lifetimes.

## Permissions for a stored closure

A `move` closure owns its captures. It cannot capture a borrowed
permission, and it cannot own `Alive(k)`, which the scope needs back. The
permissions its body reads are passed at each call instead, through an
associated type of the interface it implements.

```
interface Pred<T> {
    type Needs;
    fn test(&self, x: &T) -> bool needs(&Needs);
}
```

Three rules:

1. **A `move` closure's `Needs`.** When the interface's method has
   `needs(&N)` for an associated type `N`, the closure's `N` is the tuple
   of permissions its body borrows from the context where it is written.
   Only shared borrows are allowed.
2. **Permission tuples.** `&(A, B)` is satisfied by `&A` and `&B`. `()`
   needs nothing. One shared permission may fill several positions.
3. **Lookup normalizes.** When a call needs `&I::Needs` and `I` is known,
   the associated type is reduced before the context is searched.

An adapter combines the needs of its parts:

```
struct Filter<I, F> { it: I, f: F }

impl<I: Iterator, F: Pred<I::Item>> Iterator for Filter<I, F> {
    type Item  = I::Item;
    type Needs = (I::Needs, F::Needs);

    fn next(&mut self) -> Option<Item> needs(&Needs) {
        loop {
            let x = self.it.next()?;                    // &I::Needs
            if self.f.test(&x) { return Some(x); }      // &F::Needs
        }
    }
}
```

Generic code over an iterator or a closure states the need:

```
fn total<I: Iterator<Item = u32>>(it: I) -> u32 needs(&I::Needs) { .. }
```

A function that keeps a closure beyond any scope requires `F::Needs = ()`.

## Looking through `Deref`

`r.f` means `(*r).f`, and `r.m(..)` means `(*r).m(..)`, when the type of
`r` has no field `f` or method `m` and implements `Deref` (`DerefMut` for a
method taking `&mut self`). The type's own members win. The rule repeats
through nested `Deref`s. It applies only to the left of a dot. This
replaces [ops.deref](../spec/06-operations.md)'s "no automatic
dereference".

## The example, step by step

```
fn pick(xs: &Vec<User>, allowed: &Set<Id>) -> u32 {
    using (xs, allowed) = (xs.lend(), allowed.lend());
    let mut total = 0;
    for u in xs.iter().filter(move |u| allowed.contains(&u.id)) {
        total += u.score;
    }
    total
}
```

| Step | What is checked |
|---|---|
| `using` | Fresh `k1`, `k2`. `xs: Ref<k1, Vec<User>>`, `allowed: Ref<k2, Set<Id>>`. `Alive(k1)` and `Alive(k2)` are in the context. Both parameters are held shared |
| `xs.iter()` | `Vec` has `iter` with receiver `Ref<k, Self>`. Needs `&Alive(k1)`: present. Result `Iter<k1, User>`, with `Item = Ref<k1, User>` and `Needs = ()` |
| the closure | Captures `allowed`, a `Copy` value. Its parameter is `u: &Ref<k1, User>`. `u.id` reads through `Deref` and borrows `Alive(k1)`; `allowed.contains` borrows `Alive(k2)`. So `Needs = (Alive(k1), Alive(k2))` |
| `.filter(..)` | `Filter<Iter<k1, User>, C>`, `Needs = ((), (Alive(k1), Alive(k2)))` |
| `it.next()` | Needs `&((), (Alive(k1), Alive(k2)))`: both are in the context |
| `u.score` | `u: Ref<k1, User>`; reads through `Deref` with `&Alive(k1)` |
| end of block | The iterator is dropped. `exit` consumes `Alive(k2)`, then `Alive(k1)` |

Nothing in the function mentions a lifetime or a permission.

## What this replaces

- The cursor interfaces (`Cursor`, `CursorMut`, `CursorTake`) and the rule
  that `for` finds a cursor's source.
- `Walk` and `Scan` ([handles](handles.md)). Handles remain a library
  pattern for code that proves things about positions.
- Views for iteration. `map.keys()` is an iterator of `Ref<k, K>`.

## What it costs

- Every by-reference loop rests on the trusted rules of the lifetime
  library.
- The collection is held for the whole loop. Removing while walking is
  `retain` or a loop over indices.
- A loop over `&mut` proves nothing about the collection afterwards
  ([life.final.loops](../spec/10-lifetimes.md)). That is to be lifted after
  the lifetime rules are formalized: Split and Project state the final
  values of the parts, a `RefMut` given up in a loop body fixes its final
  value, and a `for` keeps facts about what was yielded.
- An adapter chain or a capturing closure needs a `using` written out. The
  short forms cover only a bare `&p`.

## Decisions

| # | Decision | State |
|---|---|---|
| 1 | One `Iterator` over references replaces the cursor family | Accepted |
| 2 | `.` looks through `Deref` | Accepted |
| 3 | An associated `Needs` permission; a `move` closure's is read off its body | Accepted |
| 4 | Permission tuples | Accepted |
| 5 | Stronger final values for `&mut` loops | After formalization |

## Open

| # | Question | Leaning |
|---|---|---|
| A | A method receiver of type `Ref<k, Self>`: `fn iter(self: Ref<k, Self>)`. In general, a receiver whose type implements `Deref` to `Self` | Allow |
| B | `for` takes an `Iterator` only, with `&p` and `&mut p` as the two short forms. A Rust-style `IntoIterator` would need a blanket implementation next to ordinary ones, which [gen.impl.no-blanket](../spec/07-generics.md) forbids | As written here |
| C | A short form for lending inside an expression, so a chain needs no `using` | None yet |
| D | Default method bodies in interfaces, so that `.filter(..)` is a method of every iterator | Needed |
| E | What `next`'s contract says about the item, so that a shared loop can prove things about elements | Not designed |
| F | An iterator that owns a linear buffer (`into_iter` of a `VecIn`) is itself linear and needs an explicit finish | Not designed |
