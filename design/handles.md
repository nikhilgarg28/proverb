# Handles

- **Status:** superseded

Superseded. Iteration and lookups use references from the lifetime library
(chapter 10); there are no handle interfaces. The text below is kept for
its reasoning.
A study of the interfaces behind "check, then access" and behind
`for x in &xs` ([optional-places](optional-places.md)). Nothing here is in
the specification, and none of the code has been checked.

Iteration no longer uses handles ([iteration](iteration.md)); `Walk` and
`Scan` below are superseded. What remains is the pattern for lookups that
carry a proof about a position.

## What a handle is

A handle is a small `Copy` value that names one element of one collection.
It is not a reference: it grants nothing and may be stored anywhere. To
reach the element you give the handle back to the collection.

| Collection | Handle |
|---|---|
| A vector, a slice | An offset |
| A hash map | A bucket number |
| A tree map | A node number |
| A linked list in an arena | A node number |

What makes it more than an index is a fact: this handle is live in this
collection as the collection is now. The functions that hand out handles
give the fact; the accessor that takes one needs it. No `assert` is
involved.

## What "as it is now" means

Changing an element does not disturb the other handles. Adding or removing
an element may. So liveness must depend on which elements exist and where,
and not on what they hold. Each collection therefore says what its
*arrangement* is: a logical value that an insertion or removal replaces and
that a write to an element leaves alone.

```
interface Slots {
    type Slot: Copy;
    type Item;
    type Arrangement: Logical;

    logic fn arrangement(c: Snap<Self>) -> Arrangement;
    logic fn live(a: Arrangement, s: Slot) -> Prop;

    fn at(&self, s: Slot) -> &Item
        needs(@(live(arrangement(snap(self)), s)));
}

interface SlotsMut: Slots {
    fn at_mut(&mut self, s: Slot) -> &mut Item
        needs(@(live(arrangement(snap(self)), s)))
        gives(@(arrangement(snap(final(self))) === arrangement(snap(self))));
}
```

`c[s]` is `at`, and `c[s] = v` or `c[s] += 1` goes through `at_mut`.

The one promise `at_mut` makes about the collection as a whole is that its
arrangement is the same afterwards. Every fact about every other handle is
a fact about that arrangement, so all of them still stand.

For a vector the arrangement is its length and `live(n, i)` is `i < n`. For
a hash map it is which buckets are occupied and by which keys.

## Getting a handle

How a handle is found is each collection's own business and is not part of
an interface. Each such function gives liveness, and says what the handle
names in terms of the model:

```
impl<K: Hash + Eq, V> HashMap<K, V> {
    fn find(&self, key: &K) -> (r: Option<Slot>)
        gives(@(match r {
            Some(s) => live(arrangement(snap(self)), s) && self.has(key) && key_at(snap(self), s) == key,
            None    => !self.has(key),
        }));
}

impl<T> Vec<T> {
    fn position(&self, pred: |&T| -> bool) -> (r: Option<usize>)
        gives(@(match r { Some(i) => i < self.len(), None => true }));
}
```

Used:

```
let slot = users.find(&id).ok_or(Error::NoUser(id))?;
let user = &users[slot];

match counts.find(&word) {
    Some(s) => counts[s] += 1,
    None => counts.insert(word, 1),
}
```

## Walking a collection

```
interface Walk: Slots {
    fn first_slot(&self) -> (r: Option<Slot>)
        gives(@(match r { Some(s) => live(arrangement(snap(self)), s) && rank(arrangement(snap(self)), s) === 0,
                          None    => count(arrangement(snap(self))) === 0 }));

    fn next_slot(&self, s: Slot) -> (r: Option<Slot>)
        needs(@(live(arrangement(snap(self)), s)))
        gives(@(match r { Some(t) => live(arrangement(snap(self)), t)
                                     && rank(arrangement(snap(self)), t) === rank(arrangement(snap(self)), s) + 1,
                          None    => rank(arrangement(snap(self)), s) + 1 === count(arrangement(snap(self))) }));

    logic fn count(a: Arrangement) -> Nat;                 // how many slots are live
    logic fn rank(a: Arrangement, s: Slot) -> Nat;         // a live slot's position in the walk

    logic fn rank_bound(a: Arrangement, s: Slot, l: @(live(a, s))) -> @(rank(a, s) < count(a));
    logic fn rank_one(a: Arrangement, s: Slot, t: Slot, ls: @(live(a, s)), lt: @(live(a, t)),
                      same: @(rank(a, s) === rank(a, t))) -> @(s === t);
}
```

The walk visits the live slots in an order the collection chooses. `rank`
says where a slot comes in that order, which gives a proof that needs it
something to count: `count - rank` falls at every step.

## `for x in &xs`

`for` over a collection is defined by this interface, as `for` over a range
is defined by integers.

```
for x in &xs { body }
```

means

```
{
    let c = &xs;                                   // xs is read-only for the whole loop
    let mut at = c.first_slot();
    loop {
        match at {
            None => break,
            Some(s) => {
                { let x = &c.at(s); body }
                at = c.next_slot(s);
            }
        }
    }
}
```

and `for x in &mut xs` is the same with `&mut xs` and `at_mut`.

- **The collection cannot change shape during the loop.** `c` is an alias
  of `xs` for the loop's block, so the body cannot touch `xs` except
  through `x`. This is what other languages call iterator invalidation,
  ruled out by the alias rule with nothing added.
- **Liveness is carried for you.** The fact that `s` is live is kept from
  one step to the next by what `next_slot` gives. In the `&mut` form the
  arrangement is unchanged by each `at_mut`, and the expansion rewrites
  with that equation at the end of each step.
- **`return`, `break`, `continue` and `?` work**, because the body is
  ordinary code in the enclosing function.

A loop that must keep a fact of its own about the elements seen so far is
written out by hand with `first_slot` and `next_slot`, using `rank` to say
how far it has got.

## Keeping a handle

A handle with its fact can be stored. The fact is a proof field whose type
mentions the arrangement it is about:

```
struct Cursor<a: Arrangement> { at: Slot, ok: @(live(a, at)) }
```

It is usable with any collection whose arrangement is `a`, which the
checker asks for where it is used. This is the same device as a node
number tied to its graph.

## What is not covered here

| Case | Where it is taken up |
|---|---|
| `for x in xs`, consuming the collection | [iteration](iteration.md) |
| A loop body as a closure: `each`, `try_each` | [iteration](iteration.md) |
| Adapters: `filter`, `map`, `zip`, `enumerate` | [iteration](iteration.md), over the lifetime library |
| Several walks of one collection, and characters of a string | [views](views.md) and `Scan` in [iteration](iteration.md) |
| `for (k, v) in &mut map` with `k` read-only and `v` writable | Not designed: one `at_mut` yields one item at one mode |
| Removing elements while walking | `retain` with a closure |
| A handle that is not `Copy` | Not supported |

## Decisions needed

| # | Decision | Recommendation |
|---|---|---|
| H1 | Handles as `Copy` values, with liveness a fact about a collection's arrangement | Yes |
| H2 | `Slots` and `SlotsMut`, with `at_mut` promising an unchanged arrangement | Yes |
| H3 | `Walk`, with `rank` and `count` | Yes |
| H4 | `for x in &xs` and `for x in &mut xs` defined by `Walk`, holding the collection for the loop | Yes |
| H5 | The standard library writes `find`-style functions to return handles, in place of optional borrows | Yes |

## Not done

- No collection has been written against these interfaces. A hash map's
  arrangement, and the proof that `at_mut` leaves it alone, are the real
  test.
- The names `Slots`, `Walk`, `arrangement`, `live`, `rank` are provisional.
- How a `for` body learns which element it has, when it needs to, is not
  designed; this is the same gap as for ranges.
- Whether the expansion of `for x in &mut xs` may contain a `rewrite` that
  the programmer did not write needs a rule.
