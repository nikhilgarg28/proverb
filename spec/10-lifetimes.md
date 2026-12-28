# 10. Lifetimes and first-class references

References in the language are second-class
([values.second-class](03-values-and-places.md)). A reference that can be
stored, returned and kept in a collection is provided by the lifetime
library, `std::lifetime`. The library is ordinary Proverb code over a small
set of trusted rules. The language knows nothing about it, and neither does
the core ([core.syntax.none](13-core.md)).

## Types

r[life.types]
The library defines these types.

```
Lifetime                                   // an opaque logical type
perm Alive(k: Lifetime)                    // the lifetime has not ended
prop Dead(k: Lifetime)                     // it has; a proof, so it can be duplicated

#[derive(Copy)]
struct Ref<k: Lifetime, T> { .. }    // a shared reference, valid while k is alive
struct RefMut<k: Lifetime, T> { .. }       // an exclusive reference; move-only
#[derive(!Discard)]
struct Lent<k: Lifetime, B> { .. }  // what the lender holds while its B is lent out
```

`T` may be a slice type: `Ref<k, [u8]>`.

r[life.alive-explicit]
Every operation that reads or writes through a reference takes
`&Alive(k)` in its `needs` block. This is always written; a lifetime
parameter does not imply it.

```
impl<k: Lifetime, T> Ref<k, T> {
    fn get(self) -> (x: T) where T: Copy
        needs(&Alive(k))
        gives(@(x === self))
    fn deref(self) -> &T
        needs(&Alive(k))
}
```

r[life.shared-model]
The model of `Ref<k, T>` has type `ModelOf<T>` and is the referent's model
at the time the reference was made. Copying or forwarding the reference
preserves this model. A logical capture of the model needs no capability.
Reading the storage through the reference still needs `&Alive(k)`.
Equal models provide no address, lifetime-key or permission equality.
The captured model erases.

The model of `RefMut<k, T>` is likewise the referent's model at the time
the reference was made. It is not the place's current value: no rule
relates `model!(r)` to the place after a write through `r`, or after any
call that takes `r` by `&mut`. The value in the place now is read through
the reference, and the value when the borrow ends is `final!(r)`
([life.final](#rules)). Freeze and Split give references whose models no
rule states.

## Trusted rules

r[life.rules]
The library rests on twelve trusted rules. Each is a trusted declaration of
`std::lifetime` ([mod.std.trusted](16-modules.md)): a logic fn or a runtime
function with an assumed contract and no checked body. *Project* and
*Split* are the exception: they are functions with checked bodies, trusted
only to build the references they return
([mod.std.trusted.checked](16-modules.md)). The core has no rule for any of
the twelve; a call of one is checked against its declaration as any call
is.

"Fresh" in the rule *New*, and in the `enter` functions that rest on it,
means a lifetime different from every lifetime that exists, each time the
call runs: an `enter` reached again, as on every pass round a loop, makes a
new lifetime. This is a promise of the trusted rule. The core gives each
call's logical results new names, and two names may stand for equal
values, so the names prove nothing about distinctness.

| Rule | Statement |
|---|---|
| New | From nothing, a fresh lifetime `k` and `Alive(k)` |
| End | `Alive(k)` is consumed and gives `@Dead(k)` |
| Lend | Ownership of a place is exchanged for a `RefMut<k, T>` and a `Lent<k, ..>` |
| Reclaim | A `Lent<k, B>` and `@Dead(k)` give the place back |
| Open | A `RefMut<k, T>` with `&Alive(k)` yields the place it refers to |
| Freeze | A `RefMut<k, T>` becomes a `Ref<k, T>` |
| Read | A `Ref<k, T>` with `&Alive(k)` yields a read-only place with the captured model |
| Project | A `Ref<k, T>` gives a `Ref<k, U>` with the model of the place a selector yields for the referent, and a `RefMut<k, T>` becomes a `RefMut<k, U>` to a part of its referent |
| Split | A `RefMut<k, T>` becomes two `RefMut`s to disjoint parts of its referent |
| View | A `Ref<k, A>` with `&Alive(k)` gives a `Ref<k, B>` to exactly the bytes of its referent, or to a run of them, where their address is a multiple of `B`'s alignment and they are a value of `B`, and a `RefMut<k, A>` becomes a `RefMut<k, B>` in the same way, if any bytes are an `A` (`transmute.view.try`) |
| Final value | When a `RefMut` is given up, its final value is the value then in the place |
| Lend held | A place held by `&` gives a `Ref<k, T>` with the held value's model for a fresh `k`, and one held by `&mut` a `RefMut<k, T>` with the held value's model as its starting model, provided `Alive(k)` is consumed while the place is still held |

The rules are stated over any permission, not only memory.

### Selecting a part

A program says which part it wants with a *selector*, a small copyable
value whose type implements one of three traits of `std::lifetime`. An
accessor of the selector yields the place, so the core checks where the
place comes from as it does for any accessor.

```
pub trait Part<T: ?Discard> {
    type Out: ?Discard;
    logic fn ok(s: ModelOf<Self>, w: ModelOf<T>) -> Prop;      // the whole `w` has the part
    logic fn shows(s: ModelOf<Self>, w: ModelOf<T>, v: ModelOf<Self::Out>) -> Prop;
    fn check(self, whole: &T) -> (b: bool)
        gives(@(b === true ==> Self::ok(self, whole)), @(b === false ==> !Self::ok(self, whole)));
    fn get(self, whole: &T) -> (r: &Self::Out)
        needs(@(Self::ok(self, whole))) gives(@(Self::shows(self, whole, r)));
}
pub trait PartMut<T: ?Discard>: Part<T> {
    fn get_mut(self, whole: &mut T) -> &mut <Self as Part<T>>::Out
        needs(@(<Self as Part<T>>::ok(self, whole)));
}
pub trait Split<T: ?Discard> {
    type Left: ?Discard;
    type Right: ?Discard;
    logic fn ok(s: ModelOf<Self>, w: ModelOf<T>) -> Prop;
    fn check(self, whole: &T) -> (b: bool) gives(@(b === true ==> Self::ok(self, whole)));
    fn split(self, whole: &mut T) -> (a: &mut Self::Left, b: &mut Self::Right)
        needs(@(Self::ok(self, whole)));
}
```

r[life.project]
`project_ref(r, part)` takes a `Ref<k, T>`, a selector that is `Part<T>`
and the proof of its `ok`, borrows `&Alive<k>`, and returns a
`Ref<k, Part::Out>` to the place `part.get` yields, with the proof of
`shows`. The part has the lifetime of the whole. Nothing says that it lies
within the whole: `get` may yield a static ([static.read](03-values-and-places.md)),
which outlives every lifetime. `find_ref` checks `ok` first and returns
`None`, with the proof that `ok` is false, when the part does not exist.

r[life.project.exclusive]
`project_mut(r, part)` consumes a `RefMut<k, T>` and returns `Ok` of a
`RefMut<k, Part::Out>` to the place `part.get_mut` yields when `part.check`
holds, and `Err` of a `RefMut` to the whole when it does not. This part lies
within the whole, or in storage reached through a permission the whole
holds. Consuming the whole does not settle its final value: the part can
still be written, so nothing is known of `final!(r)` until the lifetime ends
(`life.final`).

r[life.split]
`split_mut(r, part)` consumes a `RefMut<k, T>` and returns `Ok` of a
`RefMut` to each of the two places `part.split` yields, or `Err` of a
`RefMut` to the whole. The two places are apart, as the components of any
accessor's result are ([fn.accessor.one](04-functions.md)). As for
[life.project.exclusive], the final value of the whole stays unknown until
the lifetime ends.

The parts are not joined back into the whole. The owner has its place
again when the lifetime ends; to have the whole again sooner, lend the
part for a shorter lifetime.

r[life.final]
`final!(r)` for a `RefMut` `r` is the value the referent has when the borrow
ends. It is subject to [logic.final.pending](05-logic.md).

```
fn smaller_mut<k: Lifetime>(a: RefMut<k, u32>, b: RefMut<k, u32>) -> (r: RefMut<k, u32>)
    needs(&Alive(k))
    gives(@(if decide!(a <= b) { r === a && final!(a) === final!(r) && final!(b) === b }
            else               { r === b && final!(b) === final!(r) && final!(a) === a }))
{ if *a <= *b { a } else { b } }
```

r[life.final.loops]
Nothing is promised about the final value of a `RefMut` that is replaced
inside a loop, as a cursor is. Such a loop is accepted; what it did to the
structure it walked is not known to the proof.

## Scopes

r[life.scope]
A lifetime is usually introduced by a method that takes a closure. The
method creates the lifetime, lends the place, runs the closure, ends the
lifetime and reclaims the place. The closure is generic in `k`, so its
result type cannot mention `k` and no reference escapes.

```
impl<T> Box<T> {
    fn shared<R>(&self, f: |k: Lifetime, r: Ref<k, T>, alive: &Alive(k)| -> R) -> R
    fn exclusive<R>(&mut self, f: |k: Lifetime, r: RefMut<k, T>, alive: &Alive(k)| -> R) -> R
}

let mut x = 5u32;
let mut y = 9u32;
(&mut x, &mut y).exclusive(|k, rx, ry, alive| {
    let mut m = smaller_mut(rx, ry);
    *m += 100;
});
// x is 105 and y is 9
```

r[life.lend]
A lifetime is also introduced by `using` ([ops.using](06-operations.md))
over a lent place. The body is ordinary code of the enclosing function, so
`return`, `break` and `?` behave as usual.

```
struct Lending<T: ?Discard> { value: T }   // T, seen as something to lend, at T's address
struct LendingMut<T: ?Discard> { value: T }

trait Lend    { fn lend(&self) -> (view: &Lending<Self>) gives(@(view.value === self)); }                // one implementation, for every type
trait LendMut { fn lend_mut(&mut self) -> (view: &mut LendingMut<Self>) gives(@(view.value === self)); }

impl<T: ?Discard> Scope for Lending<T> {
    type Key = Lifetime;
    type Inside<k> = Ref<k, T>;
    type Held<k> = Alive(k);
    logic fn entered<k: Lifetime>(s: ModelOf<Self>, r: ModelOf<Ref<k, T>>) -> Prop { r === s.value }

    fn enter(&self) -> (k: Lifetime, r: Ref<k, T>) gives(Alive(k), @(r === self.value));
    fn exit<k: Lifetime>(&self) needs(alive: Alive(k)) { end(alive); }
}

impl<T: ?Discard> ScopeMut for LendingMut<T> {
    type Key = Lifetime;
    type Inside<k> = RefMut<k, T>;
    type Held<k> = Alive(k);
    logic fn entered<k: Lifetime>(s: ModelOf<Self>, r: ModelOf<RefMut<k, T>>) -> Prop { r === s.value }

    fn enter(&mut self) -> (k: Lifetime, r: RefMut<k, T>) gives(Alive(k), @(r === self.value));
    fn exit<k: Lifetime>(&mut self) needs(alive: Alive(k)) { end(alive); }
}

let mut n = 5u32;
using n.lend_mut() as r {                  // r: RefMut<k, u32>; n cannot be touched
    prove!(model!(r) === 5u32);            // from the fact entering gives; n cannot be named here
    bump(r);
}                                          // k ends; n is whatever r last held
```

`Lend` and `LendMut` are derived traits
([gen.impl.no-blanket](07-generics.md)). `lend`, `lend_mut`, and
`begin_shared` and `begin_mutable`, which the two `enter` functions call,
are trusted; they are the rule *Lend held*. Its condition
holds because `using` holds the place for the block and consumes
`Alive(k)` at every exit from it: the core checks both, by
[core.check.hold](13-core.md) and [core.check.enter.pinned](13-core.md),
without knowing that the scope is a lifetime.

r[life.lend.several]
Several places are lent under one lifetime by lending a tuple of them. A
reference to a tuple is split into references to its parts, by the rules
Project and Split.

```
using (&xs, &allowed).lend() as r {
    let (xs, allowed) = r.split();         // Ref<k, Vec<User>>, Ref<k, Set<Id>>
}
```

r[life.one-lifetime]
A reference keeps the lifetime it was made with. No rule turns a reference
at one lifetime into a reference at another, so references that must share
a type are lent under one lifetime.

r[life.lend.final]
When a `LendingMut` scope exits, the value then in the place is the final
value of the `RefMut` it lent. The core gives the place a new content at
the exit and no fact that relates it to `final!(r)`, so nothing about what
the block wrote can be proved after it.

## Lookups

*(informative)* The standard library's conventions for a function whose
result may be absent.

| Case | Form |
|---|---|
| Always present: indexing, `get_or_insert`, `first` of a collection proved non-empty | An accessor that returns a place. No scope |
| May be absent, read | `fn get<k: Lifetime>(self: Ref<k, Self>, key: &K) -> Option<Ref<k, V>>` |
| May be absent, written | `fn get_mut<k: Lifetime>(self: RefMut<k, Self>, key: &K) -> Result<RefMut<k, V>, RefMut<k, Self>>`: a miss returns the reference it was given |
| A `Copy` value, or a quick read | `get_copy(&key) -> Option<V>`; `with(&key, \|v\| ..) -> Option<R>`. No scope |
| A position | An index returned with a fact about it, as `str::find` does |

```
using map.lend() as m {
    match m.get(&id) {
        Some(u) => u.score,
        None    => 0,
    }
}
```

There is no optional place in the language.

## Where the library is needed

*(informative)* Recursion over an owned structure needs only second-class
borrows. The library is needed for a reference kept in a local across loop
iterations (a cursor), a reference stored in a collection, and a reference
returned inside another value.
