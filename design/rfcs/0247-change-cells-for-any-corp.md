# RFC 0247: Change the type of stored values for any `Corp`

- **Status:** draft
- **Issue:** issues/change-cells-for-any-corp.md
- **Supersedes:** none

## Summary

Memory that a program owns can change the type of the values in it without
moving a byte. Today a trusted function of `std::heap` does this, for
newtypes and regrouped arrays only. This RFC

1. replaces it by one trusted function of `foundation::corp`,
   `convert_at`, which works for the cells of any `Corp`, and for every pair
   of types that `reinterprets` relates (RFC 0187);
2. makes `std::heap`'s functions ordinary proved code over it, and adds
   `reinterpret_cells`;
3. adds `reinterpret_inner` to `Box` and `Vec`, as ordinary methods that a
   program's own container can write too.

Nikhil chose the methods and the general function on 2027-01-01. Accepting
this RFC authorizes the rules of
[chapter 247](../../spec/247-proposed-change-stored-types.md) and their
build. Nothing of it is in the compiler. The part that was uncertain, the
proof for a whole run of `Heap` cells, was tried against std and passes the
compiler ([what was tried](#what-was-tried)).

## Motivation

```
#[repr(C)] struct Local { a: u32, b: u32 }
#[repr(C)] struct Wire  { x: u32, y: u32 }

fn send(v: Vec<Local, Malloc>) -> Vec<Wire, Malloc> {
    v.reinterpret_inner(|l| Wire { x: l.a, y: l.b })
}
```

`&[Local]` becomes `&[Wire]` today, and the owner of the same bytes does not.
Its author has to build a second `Vec`, or keep the first one and lend it.

The trusted function that changes cells is written for `Heap`. `Malloc`,
arenas and a program's own allocator hand out `Heap` memory, so it covers
them. A `Corp` with books of its own, such as a pool that counts what it
lends, cannot use it, although it can already store and take a value
(`store_at`, `take_at`). Proverb has no `unsafe` to write the missing
function with, so a program cannot add it either.

## Design

### The trusted function

To change the type of a full cell is to take the value out and to store what
its bytes are at the new type, without touching a byte. So what the `Corp`
has to allow is what it allows for `take_at` and `store_at`, and what the
values have to satisfy is `reinterprets`:

```
#[attr(Erase)]
pub trusted ".." fn convert_at<
    T: ?Discard + ?Send, U: ?Discard + ?Send,
    S: ?Send + Charter, K: ?Send + Corp<Stake = S>, x: S, a: Loc,
>(
    h: Holding<S, K, x>,
    old: List<Snap<Slot<T>>>,
    post: Snap<T> -> Snap<U> -> Prop,
    after: List<Snap<Slot<U>>> -> S,
) -> (new: List<Snap<Slot<U>>>, done: @(slots_related(old, new, post)), h: Holding<S, K, after(new)>)
    needs(
        @(layout_size<T>() === layout_size<U>() && layout_align<T>() === layout_align<U>()),
        // the values: each has exactly one image that `post` picks
        @(forall |v: Snap<T>| holds(old, v) ==> converts<T, U>(v, post(v))),
        // the books: whatever the images are
        @(forall |new: List<Snap<Slot<U>>>|
            slots_related(old, new, post) ==> relabels<K, T, U>(x, a, old, new, after(new))),
    );
```

`old` says what the cells from `a` on hold, one after another, and an empty
cell stays empty. `relabels<K, T, U>(x, a, old, new, y)` is the run version of
`takes` followed by `stores`: in every memory that `K`'s books accept with
`x` and any rest, each full cell can be taken and stored to, one after
another, and the books accept the result with `y` and the same rest.

It covers a run, and not one cell, because it has no run-time code: an erased
function may neither loop nor call itself (`fn.erase`), so code could not
repeat a one-cell version `n` times. The proof about `n` cells is an ordinary
induction in a `logic fn`, which may recurse.

`post` and `after` are there because the image is not always given by a
function. For a field map, `post(v)` is `|w| w === map(v)`. For
`coerce_inner`, where generic code knows only `coerces<T, U>()`, it is
`same_parts(v, ..)`.

### What a `Corp`'s author proves

For one cell, `relabels` follows from the `replaces` that foundation has
already, so it costs a `Corp` with `takes` and `stores` nothing new:

```
logic fn relabels_one<K, T, U>(.., h: @(corp::replaces<K, T, U>(x, a, v, w, .., y)))
    -> @(relabels<K, T, U>(x, a, [Slot::Init(v)], [Slot::Init(w)], y));
logic fn relabels_then<K, T, U>(.., first: @(relabels(x, a, xs, us, y)),
                                more: @(relabels(y, a.elem<T>(len(xs)), ys, vs, z)))
    -> @(relabels<K, T, U>(x, a, append(xs, ys), append(us, vs), z));
```

A run is the one-cell law and `relabels_then`, by induction. A `Corp` that
does not allow it, for example because its books fix what type its cells
have, proves nothing, and then its cells do not change type.

### `Heap`, `Box` and `Vec`

`std::heap` gets one more function, and both are proved code:

```
pub fn reinterpret_cells<T, U, a: Loc, n: Nat>(p: Ptr<T>, g: Grants<T, a, n, FULL>, map: Snap<T> -> Snap<U>)
    -> (q: Ptr<U>, g2: Grants<U, a, n, FULL>)
    needs(@(p.loc() === a),
          @(forall |v: Snap<T>| holds(snap!(g).slots(), v) ==> reinterprets<T, U>(v, map(v))))
    gives(@(q.loc() === a), @(snap!(g2).slots() === map_slots(snap!(g).slots(), map)));
```

`coerce_cells`, `coerce_cell` and `coerce_inner` keep their contracts. The
methods are

```
fn reinterpret_inner<U: ?Discard>(self, map: Snap<T> -> Snap<U>) -> (v: Vec<U, A>)
    needs(@(forall |i: Nat| i < len(elems(self)) ==> reinterprets<T, U>(elems(self)[i], map(elems(self)[i]))))
    gives(@(elems(v) === map_list(elems(self), map)));
fn reinterpret_inner<U: ?Discard>(self, map: Snap<T> -> Snap<U>) -> (b: Box<U, A>)
    needs(@(reinterprets<T, U>(value(self), map(value(self)))))
    gives(@(value(b) === map(value(self))));
```

The compiler knows none of these types. A program's own container over `Heap`
memory calls `reinterpret_cells`, and one over its own `Corp` calls
`convert_at`. An allocation keeps its address, size and alignment, so it goes
back to its allocator as it was.

`_` proves the condition for a map between structs with visible fields, as it
does for `view_as`. A wrong map leaves it unproved:

```
v.reinterpret_inner(|l| Wire { x: l.b, y: l.a })   // error[P0312]: the bytes of `a` are `x`
```

### What does not change

- A cell under a shared or partial permission keeps its type. `&v` is seen at
  another type through `coerce_ref` or `view_as`.
- `recast`, which changes how many elements the bytes hold, stays a trusted
  function of `std::heap`. It also changes the carve of the block, which is
  `Heap`'s own notion. A general form would need a rule of its own.

### What was tried

The proof for a run was written into a copy of std and checked with
`proverb check --std`: for any `T` and `U` of equal size and alignment, any
map, any list of slots and any rest, `Heap`'s books accept the memory in which
every full cell of the run has changed type. It is an induction over the
slots that uses `cell_take_step` and `cell_store_step` as they are, about 400
lines. The trial proves the last part of `relabels`, the acceptance of the
books. It does not yet state the other parts for a run, which the two lemmas
give for each cell: the block is `K`'s, and no take or store faults. Nothing
was tried in Lean.

## Rules

| Rule | Examples |
|---|---|
| `corp.convert` | `litmus-packages/change-stored-types/own-corp.accept.json`, `litmus-packages/change-stored-types/own-corp-books.reject.json` |
| `corp.convert.values` | `litmus-packages/change-stored-types/map.accept.json`, `litmus-packages/change-stored-types/wrong-map.reject.json` |
| `heap.convert` | `litmus-packages/change-stored-types/own-container.accept.json`, `litmus-packages/change-stored-types/shared-cells.reject.json` |
| `reprchange.inner` | `litmus-packages/change-stored-types/map.accept.json`, `litmus-packages/change-stored-types/other-size.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Two methods, two functions and their lemmas. No syntax. |
| Contracts, logic and proofs | No new step of `_`. The map's condition is what `view_as` asks. |
| Ownership and permissions | The whole stake of the run is consumed and given back once. What a value owns passes to its image, which `reinterprets` guarantees. |
| Erasure and runtime behavior | No code. `reinterpret_inner` passes its three words on. |
| Modules, compilation and caching | std grows by the new proofs and loses the `Heap`-only function's. The build measures the load time. |
| C interoperability | None. |
| Diagnostics | P0312 at the map or the books, as for `view_as`. |
| Trust model and Lean model | `convert_at` takes the place of `mem.coerce_cells` in `trusted.transmute`. Its Lean proof is an induction over the run whose step is a take, `reinterprets` and a store. It has to show that leaving the bytes alone agrees with that store, which the relation says for each representation. |

Cells whose content may change behind a shared reference (RFC 0217) are
refused by `reinterprets` already, unless they pass whole.

## Alternatives

- **Widen the `Heap` function.** Less work. A `Corp` of a program stays shut
  out, and each later source of memory would need its own trusted function.
- **One cell at a time.** A smaller trusted function that says nothing of
  runs. A `Vec` could not use it: erased code does not loop, and a loop in
  run-time code costs time for nothing.
- **A list of steps, each with the stake it leads to,** so that the trusted
  function speaks only of `replaces`. It reads best, and the proof for `Heap`
  was tried that way too. Today's compiler refuses a generic `prop` that holds
  a `Snap<T>`, and a list of stakes beside values, with P0907. The form above
  needs no such change.
- **Only `T` to `U` maps, without `post`.** Simpler, and `coerce_cells` would
  stay trusted beside it.
- **Keep the present state.** Programs copy, or hold two owners.

## Prior art

Rust converts `Vec<T>` to `Vec<U>` with `Vec::from_raw_parts` in `unsafe`
code, and the crate `bytemuck` offers `cast_vec` for types that are plain
data. Its check is at run time and refuses types with invariants. Haskell's
`coerce` goes under a container if the container's role allows it, for
newtypes only.

## Unresolved questions

None blocks acceptance. The build goes in this order, and each step stops at
what it finds:

1. The Lean proof of `convert_at` for any `Corp`, before anything is trusted.
2. `convert_at`, `relabels` and its two lemmas in foundation, and the checkers'
   test of the function's shape.
3. `Heap`'s proof. `coerce_cells` moves over, and the old trusted function goes.
4. `reinterpret_cells` and the methods, with the examples on all backends.
5. Load time of std, `check` of 1,000 ordinary functions and of 1,000
   conversions. Over 5%, one profile and the easy fixes first.

If step 1 or 3 fails, the choice comes back to Nikhil before anything is
built around it.
