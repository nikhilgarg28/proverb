# RFC 0247: Change the type of stored values for any `Corp`

- **Status:** accepted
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
compiler (a premise and some parts are left; [what was tried](#what-was-tried)).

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
its bytes are at the new type, without touching a byte. So the `Corp` has to
allow what it allows for `take_at` and `store_at`, and the values have to
satisfy `reinterprets`:

```
#[attr(Erase)]
pub trusted ".." fn convert_at<
    T: ?Discard + ?Send, U: ?Discard + ?Send,
    S: ?Send + Charter, K: ?Send + Corp<Stake = S>, x: S,
>(
    h: Holding<S, K, x>,
    a: Loc,
    old: List<Option<Snap<T>>>,               // `None` is an empty cell
    post: Snap<T> -> Snap<U> -> Prop,
    after: List<Option<Snap<U>>> -> S,
) -> (
    new: List<Option<Snap<U>>>, done: @(related<T, U>(old, new, post)),
    y: S, yt: @(y === after(new)), h: Holding<S, K, y>,
)
    needs(
        @(layout_fits<T>()), @(layout_fits<U>()),
        @(layout_size<T>() === layout_size<U>()),
        @(layout_align<T>() === layout_align<U>()),
        // the values: each has an image that `post` picks out
        @(forall |v: Snap<T>| among(old, v)
            ==> request<U>(|w| reinterprets<T, U>(v, w), post(v))),
        // the books: whatever the images are
        @(forall |new: List<Option<Snap<U>>>|
            related<T, U>(old, new, post) ==> relabels<K, T, U>(x, a, old, new, after(new))),
    );
```

`request(accepts, post)` is foundation's own: some `b` has `accepts(b)` and
`post(b)`, and nothing else has `post`. It is private today and becomes public.
`among(old, v)` says that `v` is in some cell.

Both types have to fit the target's size limit, and that is a condition and
not an assumption of the others. Proofs see a type over the limit with the
layout of a type without bytes, so `()` and a struct of 2^63 bytes have equal
size there. `reinterpret` may assume that its types fit, because it is built
code, and a program in which a value of such a type is built is refused. This
function is erased, and nothing would refuse the program. With the assumption
in place of the condition, the call could be made with a `post` that nothing
has, and would prove false.

For a type without parameters `_` proves that it fits. Generic code gets the
fact from `size_of<T>()` and `align_of<T>()`, which gain
`gives(@(layout_fits<T>()))`. The compiler has to know `T`'s layout to carry
out such a call, in the program or for a constant, and it refuses every `T`
that does not fit. The result is a constant, and an unused one costs nothing.
This is new trust: as for `reinterpret`, the guarantee is about built programs,
and `proverb check` alone accepts a function that calls `size_of<Big>()` and
concludes something false from it. A build that calls `size_of<Big>()` and
ignores the result is refused today (P0901). The other cases that the rule
names, such as `[Big; 0]` and constants, have to be tested when it is built.

`related` and `relabels` are ordinary logic functions, whose bodies are part of
what is trusted:

```
logic fn related<T, U>(old, new, post) -> Prop {
    match (old, new) {
        (Nil, Nil) => true,
        (Cons(None, xs), Cons(None, ys)) => related(xs, ys, post),
        (Cons(Some(v), xs), Cons(Some(w), ys)) => post(v)(w) && related(xs, ys, post),
        _ => false,
    }
}

// The run in one memory `m`: every take and store in turn.
logic fn steps<K, T, U>(m: Mem, a: Loc, old, new) -> Prop {
    match (old, new) {
        (Cons(Some(v), xs), Cons(Some(w), ys)) => {
            let e = with_rec(m, a, None);
            let m2 = stored(e, a, w, copyable<U>());    // the records only
            (m.tags)(a.addr().blk) === typeid<K>() && take(m, a, v, copyable<T>(), e)
                && store(e, a, w, copyable<U>(), m2) && steps<K, T, U>(m2, a.elem<T>(1), xs, ys)
        }
        (Cons(None, xs), Cons(None, ys)) => steps<K, T, U>(m, a.elem<T>(1), xs, ys),
        (Nil, Nil) => true,
        _ => false,
    }
}

// The memory after the run.
logic fn changed<T, U>(m: Mem, a: Loc, old, new) -> Mem {
    match (old, new) {
        (Cons(Some(_), xs), Cons(Some(w), ys)) =>
            changed<T, U>(stored(with_rec(m, a, None), a, w, copyable<U>()), a.elem<T>(1), xs, ys),
        (Cons(None, xs), Cons(None, ys)) => changed<T, U>(m, a.elem<T>(1), xs, ys),
        _ => m,
    }
}

logic fn relabels<K, T, U>(x, a, old, new, y) -> Prop {
    (forall |i, v| holds(old, i, v) ==> may<K>(x, a.elem<T>(i), layout_size<T>(), Access::Write))
        && (forall |i, w| holds(new, i, w) ==> keeps<K>(y, a.elem<T>(i), copyable<U>()))
        && (forall |m, rest| K::books(view(m, K), join(x, rest))
            ==> steps<K, T, U>(m, a, old, new)
                && K::books(view(changed(m, a, old, new), K), join(y, rest)))
}
```

`holds(xs, i, v)` says that cell `i` of `xs` is full and has `v`. `stored`
changes records and no byte, so the condition is about the memory as it really
is after the call. The matches on two lists are shorthand for nested ones. The copy flags are fixed by the types: with a free
flag a caller could store a value that may not be lost as if it were copyable,
and then nobody would have to own it.

The function covers a run, and not one cell, because it has no run-time code:
an erased function may neither loop nor call itself (`fn.erase`), so code could
not repeat a one-cell version `n` times. The proof about `n` cells is an
ordinary induction in a `logic fn`, which may recurse.

`post` and `after` are there because the image is not always given by a
function. For a field map, `post(v)` is `|w| w === map(v)`. For
`coerce_inner`, where generic code knows only `coerces<T, U>()`, it is
`|w| same_parts(v, w)`.

`old` has `Option<Snap<T>>` for a cell. `Slot` is a type of std, and
foundation does not name it. `std::heap` translates.

### What a `Corp`'s author proves

For one cell, `relabels` follows from the `replaces` that foundation has
already, at the types' own copy flags. Two runs join if nothing in the one is
in the way of the other:

```
logic fn relabels_one<K, T, U>(.., h: @(corp::replaces<K, T, U>(x, a, v, w, copyable<T>(), copyable<U>(), y)))
    -> @(relabels<K, T, U>(x, a, [Some(v)], [Some(w)], y));
logic fn relabels_then<K, T, U>(..,
    even: @(len(xs) === len(us)),
    first: @(relabels<K, T, U>(x, a, xs, us, y)),
    more: @(relabels<K, T, U>(y, a.elem<T>(len(xs)), ys, vs, z)),
    room: @(..),    // `x` already allows a write to each full cell of `ys`
    kept: @(..),    // `z` still owns each cell of `xs` that `keeps` asks for
) -> @(relabels<K, T, U>(x, a, append(xs, ys), append(us, vs), z));
```

`room` and `kept` are needed. A stake may allow less than the one it leads to,
and a later step could give away what an earlier one kept. Both hold for every
`Corp` whose stake for a run is the join of the stakes of its cells, as in
`Heap`. A `Corp` that does not allow a change, for example because its books
fix what type its cells have, proves nothing, and then its cells keep their
type.

### `Heap`, `Box` and `Vec`

`std::heap` gets one more function. It and the present ones are proved code:

```
pub fn reinterpret_cells<T, U, a: Loc, n: Nat>(p: Ptr<T>, g: Grants<T, a, n, FULL>, map: Snap<T> -> Snap<U>)
    -> (q: Ptr<U>, g2: Grants<U, a, n, FULL>)
    needs(@(p.loc() === a),
          @(layout_size<T>() === layout_size<U>()), @(layout_align<T>() === layout_align<U>()),
          @(forall |i: Nat| forall |v: Snap<T>|
              i < len(snap!(g).slots()) ==> get(snap!(g).slots(), i) === Slot::Init(v) ==> reinterprets<T, U>(v, map(v))))
    gives(@(q.loc() === a), @(snap!(g2).slots() === map_slots(snap!(g).slots(), map)));
```

`coerce_cells`, `coerce_cell` and `coerce_inner` keep their contracts. The
methods are

```
fn reinterpret_inner<U: ?Discard>(self, map: Snap<T> -> Snap<U>) -> (v: Vec<U, A>)
    needs(@(layout_size<T>() === layout_size<U>()), @(layout_align<T>() === layout_align<U>()),
          @(forall |i: Nat| i < len(elems(self)) ==> reinterprets<T, U>(elems(self)[i], map(elems(self)[i]))))
    gives(@(elems(v) === map_list(elems(self), map)));
fn reinterpret_inner<U: ?Discard>(self, map: Snap<T> -> Snap<U>) -> (b: Box<U, A>)
    needs(@(layout_size<T>() === layout_size<U>()), @(layout_align<T>() === layout_align<U>()),
          @(reinterprets<T, U>(value(self), map(value(self)))))
    gives(@(value(b) === map(value(self))));
```

Size and alignment are asked for by themselves, because the values do not give
them. An empty `Vec<[u8; 1]>` with room for 100 holds no value, and must not
become a `Vec<[u8; 4096]>` with room for 100. Two structs of equal size may
differ in alignment. For types whose layout is known, `_` computes both.

The compiler knows none of these types. A program's own container over `Heap`
memory calls `reinterpret_cells`, and one over its own `Corp` calls
`convert_at`. An allocation keeps its address, size and alignment, so it goes
back to its allocator as it was.

`_` is to prove the condition for a map between structs with visible fields, as
it does for `view_as`. A wrong map leaves it unproved:

```
v.reinterpret_inner(|l| Wire { x: l.b, y: l.a })   // error[P0312]
```

### What does not change

- A cell under a shared or partial permission keeps its type. `&v` is seen at
  another type through `coerce_ref` or `view_as`.
- `recast`, which changes how many elements the bytes hold, stays a trusted
  function of `std::heap`. It also changes the carve of the block, which is
  `Heap`'s own notion. A general form would need a rule of its own.

### What was tried

The uncertain part was written into a copy of std and passes
`proverb check --std`: for any `T` and `U` of equal size and alignment, any
map, any list of slots and any rest, `Heap`'s books accept the memory in which
every full cell of the run has changed type. It is an induction over the
slots that uses `cell_take_step` and `cell_store_step` as they are, in about
350 lines. It took the fact that the places of the cells are the same for both
types as a premise, which a lemma beside `Loc::elem` has to give.

For a run, the trial does not state that the block is `K`'s, that no take or
store faults, or the `may` and `keeps` parts. For one cell `Heap` has all of
them today (`replace_cell_ok`). Nothing was tried in Lean.

## Rules

| Rule | Examples |
|---|---|
| `corp.convert` | `litmus-packages/change-stored-types/own-corp.accept.json`, `litmus-packages/change-stored-types/own-corp-books.reject.json` |
| `corp.convert.values` | `litmus-packages/change-stored-types/map.accept.json`, `litmus-packages/change-stored-types/keeps-a-box.accept.json`, `litmus-packages/change-stored-types/wrong-map.reject.json`, `litmus-packages/change-stored-types/over-the-limit.reject.json`, `litmus-packages/change-stored-types/loses-a-box.reject.json` |
| `mach.value.fits` | `litmus-packages/change-stored-types/generic-fits.accept.json`, `litmus-packages/change-stored-types/size-of-over-the-limit.reject.json`, `litmus-packages/change-stored-types/size-of-empty-array.reject.json`, `litmus-packages/change-stored-types/size-of-in-a-constant.reject.json` |
| `heap.convert` | `litmus-packages/change-stored-types/own-container.accept.json`, `litmus-packages/change-stored-types/shared-cells.reject.json` |
| `reprchange.inner` | `litmus-packages/change-stored-types/map.accept.json`, `litmus-packages/change-stored-types/empty-vec-size.reject.json`, `litmus-packages/change-stored-types/other-alignment.reject.json` |
| `corp.trait` | `litmus-packages/threads/claim-to-nothing.accept.json`, `litmus-packages/threads/claim-given-up.reject.json` |
| `coerce.inner` | `litmus/coerce/inner.accept.prvb`, `litmus/coerce/empty-vec-size.reject.prvb` |

The examples in `change-stored-types` are written by hand, and run only once
the functions exist.

Three rules keep their examples. Two of them get new words. In
`corp.trait`, the sentence "At a Corp's asset, a claim is created only by a
birth, given up only by a retire, and otherwise split, joined, or changed by an
access the books allow or by an exchange that keeps the books for every rest"
gets "by an access the books allow, by a conversion (`corp.convert`) or by an
exchange that keeps the books for every rest". This adds a way for a claim to
change, and takes none away. `coerce.inner` says that its methods rest on a function of
`std::heap`, and will name `convert_at` below it. `reprchange.owner` describes
owner conversion in general, and refers to chapter 247 for the cases where the
number of elements stays.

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
| Trust model and Lean model | `convert_at` takes the place of `mem.coerce_cells` in `trusted.transmute`. Its Lean proof is an induction over the run whose step is a take, `reinterprets` and a store. The model's store writes the encoding of the new value, and here the old bytes stay, which may differ in padding. A `View` shows a block's bytes, so a `Corp`'s books may depend on them. The step is therefore stated with the bytes as they are, in source and in Lean, and is not derived from the model's store. That the new record agrees with the old bytes is what `reinterprets` says. The books are promised only at the end of a run, so the induction is over memories, and the invariant is restored once. |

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
  was begun that way. Today's compiler refuses a generic `prop` that holds a
  `Snap<T>`, and a list of stakes beside values, with P0907. That is a bug
  ([generic-prop-with-a-snapshot](../../issues/generic-prop-with-a-snapshot.md)).
  The form above was preferred for another reason too: a `Corp` may allow a
  run whose steps one by one have no stake of their own.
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
