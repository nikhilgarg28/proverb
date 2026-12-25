# 148. Proposed: following a type to its value (RFC 0148)

**Every rule in this chapter is proposed by
[RFC 0148](../design/rfcs/0148-deref.md). None is accepted.** Rules marked
"revised" replace their namesakes in chapters 3, 6 and 10 if the RFC is
accepted. Until then those chapters keep their text.

A `Box`, a `Ref` or a `Static` is a value that *leads to* another value. The
language has no pointer types of its own that do this. A type leads to a value because it
implements `Deref`, and any type may.

## The traits

r[ops.deref.trait]
`std::ops` declares two traits.

```
pub trait Deref {
    type Target: ?Discard;
    type Needs: ?Discard + Fungible;

    logic fn shows(p: Snap<Self>, v: Snap<Self::Target>) -> Prop;

    fn deref(&self) -> (r: &Self::Target)
        needs(&Self::Needs)
        gives(@(Self::shows(snap!(self), snap!(r))));
}

pub trait DerefMut: Deref {
    fn deref_mut(&mut self) -> (r: &mut <Self as Deref>::Target)
        needs(&<Self as Deref>::Needs)
        gives(
            @(<Self as Deref>::shows(snap!(self), snap!(r))),
            @(<Self as Deref>::shows(snap!(final!(self)), snap!(final!(r)))),
        );
}
```

`Target` is the type of the value that is led to. It may be `str` or `[U]`, as
[types.static](52-proposed-static-data.md) lets the target of `Deref` be. Generic code that does
not know which type `D::Target` is may therefore lend a value of it and take its snapshot. It is an
error to store one, to take or return one by value, or to ask for its size
(P0263), unless a bound on `D::Target` is one that only a sized type meets, such as `Copy`.
`Needs` is the permission that reading it takes, `()` if none. `shows(p, v)` is
what is known of the value `v` when the handle is `p`. It is a relation and not a
function, because a `RefMut` says nothing about the value it leads to now
([life.shared-model](10-lifetimes.md)).

After a write through `deref_mut`, the caller knows of the handle what `shows` says and
nothing more. What a handle keeps besides, such as the `id` of `Named` below, is
no longer known.

An implementation may write its contract with `shows` opened
([gen.trait.contract.restate](41-proposed-range-loops.md)). A call at a known
type then gives that fact.

```
pub struct Named { id: u32, pub at: Point }
impl Deref for Named {
    type Target = Point;
    type Needs = ();
    logic fn shows(p: Snap<Self>, v: Snap<Point>) -> Prop { v === p.at }
    fn deref(&self) -> (r: &Point)
        needs(&Self::Needs)
        gives(@(unfold!(Self::shows(snap!(self), snap!(r)))))
    { self.at }
}
```

r[ops.deref.std]
These types of `std` implement `Deref`. Those with a "yes" implement
`DerefMut` too.

| Type | `Target` | `Needs` | `shows(p, v)` | `DerefMut` |
|---|---|---|---|---|
| `Box<T, A>` | `T` | `()` | `v === Box::value(p)` | yes |
| `Vec<T, A>` | `[T]` | `()` | `snapshots<T>(v) === Vec::elems(p)` | yes |
| `Static<T>` | `T` | `()` | `v === p` | no |
| `Ref<k, T>` | `T` | `Alive<k>` | the model of `v` is the model of `p` | no |
| `RefMut<k, T>` | `T` | `Alive<k>` | nothing | yes |

`Ptr<T>` implements neither ([ptr.borrow](82-proposed-machine-model.md)), and no
built-in type does. A place taken by `&` or `&mut` is written by its name, with no `*`.

`life.rules`, *Open*, revised: A `RefMut<k, T>` with `&Alive(k)` yields the place it
refers to, read-only if the `RefMut` is held by `&` and exclusively if it is
held by `&mut`.

## The star

`ops.deref`, revised: `*x` is the place that `x` leads to. `x` is what `&x` may lend: a
place, a constant, a const parameter, or a field or an element of one of these. Its type implements
`Deref`, and `*x` is the place that `Deref::deref(&x)` yields. Where that place or a part of it
is assigned, lent by `&mut` or the receiver of a method that takes `&mut self`, it is the place that
`DerefMut::deref_mut(&mut x)` yields, and the type must implement `DerefMut`.

In `*x = e`, and where a part of `*x` is assigned, `e` is evaluated first and
then `deref_mut` is called. So `e` may read `x`. The same holds for `*x += e` and the other
compound assignments, which call `deref_mut` once.

`*x` is like any place that an accessor yields. A `Copy` value is copied out of
it. No other value is moved out of it. `x` is held for as long as
`*x` is in use, and what `deref` needs is found as for any call. A function
that has `x` as a local or takes it by value therefore cannot return `*x`
([fn.accessor.origin](04-functions.md)). `Ref::deref(self)` and
`Static::get(self)` stay, which hold only the lifetime or nothing.

```
*b = Point { x: 5, y: 6 };          // accept: b is a `let mut` of type Box<Point>
*b = Point { x: b.y, y: b.x };      // accept: the right side is read first
let n = *count;                     // accept: count is a Box<u32>
let p = *b;                         // reject: Point is not Copy
width(&*make_box())                 // reject: a computed value is no place
```

r[ops.deref.logic]
`*x` is runtime code, and so is a dot or an argument that follows a type. In a
contract, a proof or a logic fn none of them is written. A type gives a logic
fn for its value where it has one, as `Box::value`.

## Steps

r[ops.deref.chain]
The types that a place of type `T` leads to are `T` itself, then its `Target` if
it implements `Deref`, then the `Target` of that, and so on. They
end at the first type that does not implement `Deref`. If the rule for a dot or for an argument
has to look at more than 16 types, the program is rejected.

The `Target` of a type is known when it is known which implementation of `Deref` the type has. If that
depends on an argument that is not known yet, and the rule has to look further,
the program is rejected, and the message asks for the type. No implementation is
chosen because its `Target` would fit.

`ops.deref.dot`, revised: `x.f` is the field `f` of the first type, among those that
`x` leads to, which has such a field. `x.m(..)` is the method `m` of the
first type that has such a method. Each step before it is a `*`. So a member of the type
itself is always preferred.

- A method whose receiver has a written type ([fn.method.receiver](04-functions.md)) is a method
  of that type, after the type's own. For `fn iter(self: Ref<k, Self>)` in `impl List`,
  `r.iter()` with `r: Ref<k, List>` takes `r` by value and no step is made.
- If `x` is a computed value, the steps start from the local `t` that holds it
  ([values.place.fresh](03-values-and-places.md)). So `pick(r, s).x` reads a field
  through the `Ref` that `pick` returns. A written `*` still needs a name.

r[ops.deref.argument]
Where a parameter has the type `&T`, the argument `&x` lends the first place, among
those that `x` leads to, whose type can be `T`. It means what it means with each
step written, `&*x` or `&**x`. The same holds for `&mut T` and `&mut x`, and then each
step is one of `DerefMut`.

- A type *can be* `T` if the two are equal for some choice of the type, const and
  logical arguments that are not known yet. An associated type whose implementation is not known
  yet can be any type. So nothing is followed if the type of
  `x` can be `T`. That is so for a parameter `&U` whose `U` is still open.
- Arguments are taken from left to right. The choice is made when an argument is
  reached, with what the arguments before it have fixed. The type that is
  expected of the call's result is not used.
- If no type on the way can be `T`, the argument is checked as if nothing were
  followed. If that is an error, the message says which types `x` leads to.
- The rule holds for each argument of a call: of a function, a method, a path,
  a function pointer or a closure, and for an entry written after `#`. It holds only for an argument
  written with `&` or `&mut`. It does not hold for an operand, a `let`, a result, a
  field, a captured name or an entry of `needs` that is found by its type.

```
fn width(p: &Point) -> u32 { p.x }
fn count(xs: &[u32]) -> usize { xs.len() }
fn kind<T: Kind>(x: &T) -> u32 { x.kind() }

width(&b);          // accept: `&*b`, for b: Box<Point>
width(&r);          // accept: `&**r`, for r: Ref<k, Box<Point>>, where Alive<k> is held
count(&v);          // accept: `&*v`, for v: Vec<u32>
greet(&NAME);       // accept: `&*NAME`, for const NAME: Static<str>
kind(&b);           // the box is lent: `T` is Box<Point>, which must implement Kind
same(&p, &b);       // accept: `p: Point` fixes `T`, so `&*b`, for fn same<T: ?Discard>(x: &T, y: &T)
same(&b, &p);       // reject: `b` fixes `T` as Box<Point>
width(b);           // reject: values.modes.call-site
count(&a);          // reject: an array leads to nothing; write `&a[..]`
```

`values.modes.call-site`, revised: An argument is marked with the mode of its
parameter: `f(x, &y, &mut z)`. What `&y` and `&mut z` lend is the place that is
written, or one that it leads to ([ops.deref.argument](#steps)). A receiver in a dot call takes no
marker, as in `v.push(x)`.
