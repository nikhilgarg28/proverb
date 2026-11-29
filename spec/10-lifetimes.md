# 10. Lifetimes and first-class references

References in the language are second-class
([values.second-class](03-values-and-places.md)). A reference that can be
stored, returned and kept in a collection is provided by the lifetime
library. The library is ordinary Minim code over a small set of trusted
rules. The language knows nothing about it.

## Types

r[life.types]
The library defines these types.

```
Lifetime                                   // an opaque logical type
perm Alive(k: Lifetime)                    // the lifetime has not ended
prop Dead(k: Lifetime)                     // it has; a proof, so it can be duplicated

struct Ref<k: Lifetime, T>: Copy { .. }    // a shared reference, valid while k is alive
struct RefMut<k: Lifetime, T> { .. }       // an exclusive reference; move-only
linear struct Lent<k: Lifetime, B> { .. }  // what the lender holds while its B is lent out
```

`T` may be a slice type: `Ref<k, [u8]>`.

r[life.alive-explicit]
Every operation that reads or writes through a reference takes
`ref Alive(k)` in its `needs` block. This is always written; a lifetime
parameter does not imply it.

```
impl<k: Lifetime, T> Ref<k, T> {
    fn get(self) -> (x: T) where T: Copy
        needs(ref Alive(k))
        gives(@(x === self))
    fn deref(self) -> ref T
        needs(ref Alive(k))
}
```

## Trusted rules

r[life.rules]
The library rests on eleven trusted rules. Each is a logic fn or a runtime
primitive with an assumed contract.

| Rule | Statement |
|---|---|
| New | From nothing, a fresh lifetime `k` and `Alive(k)` |
| End | `Alive(k)` is consumed and gives `@Dead(k)` |
| Lend | Ownership of a place is exchanged for a `RefMut<k, T>` and a `Lent<k, ..>` |
| Reclaim | A `Lent<k, B>` and `@Dead(k)` give the place back |
| Open | A `RefMut<k, T>` with `ref Alive(k)` yields the place it refers to |
| Freeze | A `RefMut<k, T>` becomes a `Ref<k, T>` |
| Read | A `Ref<k, T>` with `ref Alive(k)` yields a read-only place |
| Project | A `Ref<k, T>` gives a `Ref<k, U>` to a part of what it refers to |
| Split | A `RefMut<k, T>` gives `RefMut`s to disjoint parts |
| Shorten | With a proof that `k` outlives `j`, a reference at `k` becomes one at `j` |
| Final value | When a `RefMut` is given up, its final value is the value then in the place |

The rules are stated over any permission, not only memory.

r[life.final]
`final(r)` for a `RefMut` `r` is the value the referent has when the borrow
ends. It is subject to [logic.final.pending](05-logic.md).

```
fn smaller_mut<k: Lifetime>(a: RefMut<k, u32>, b: RefMut<k, u32>) -> (r: RefMut<k, u32>)
    needs(ref Alive(k))
    gives(@(if a <= b { r === a && final(a) === final(r) && final(b) === b }
            else      { r === b && final(b) === final(r) && final(a) === a }))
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
    fn shared<R>(ref self, f: |k: Lifetime, r: Ref<k, T>, ref alive: Alive(k)| -> R) -> R
    fn exclusive<R>(mut self, f: |k: Lifetime, r: RefMut<k, T>, ref alive: Alive(k)| -> R) -> R
}

let mut x = 5u32;
let mut y = 9u32;
(mut x, mut y).exclusive(|k, rx, ry, ref alive| {
    let mut m = smaller_mut(rx, ry);
    *m += 100;
});
// x is 105 and y is 9
```

## Where the library is needed

*(informative)* Recursion over an owned structure needs only second-class
borrows. The library is needed for a reference kept in a local across loop
iterations (a cursor), a reference stored in a collection, and a reference
returned inside another value.
