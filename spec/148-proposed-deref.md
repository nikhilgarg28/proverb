# 148. Proposed: following a type to its value (RFC 0148)

**Every rule in this chapter is proposed by
[RFC 0148](../design/rfcs/0148-deref.md). None is accepted.** Rules marked
"revised" replace their namesakes in chapters 6, 10 and 30 if the RFC is
accepted. Until then those chapters keep their text.

A `Box`, a `Ref` or a `Static` is a value that *leads to* another value. The
language has no pointer types of its own that do this. A type leads to a value because it
implements `Deref`, and any type may. The program follows it by writing `x.*`.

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
built-in type does. A place taken by `&` or `&mut` is written by its name, with no `.*`.

`life.rules`, *Open*, revised: A `RefMut<k, T>` with `&Alive(k)` yields the place it
refers to, read-only if the `RefMut` is held by `&` and exclusively if it is
held by `&mut`.

## The step

`ops.deref`, revised: `x.*` is the place that `x` leads to. The type of `x` implements `Deref`, and
`x.*` is the place that the call `Deref::deref(&x)` yields. Where that place or a part of it
is assigned, lent by `&mut` or the receiver of a method that takes `&mut self`, it is the place that
`DerefMut::deref_mut(&mut x)` yields, and the type must implement `DerefMut`.
`x` may be all that the receiver of a method call may be: a place, a constant or a computed
value, which is then held for as long as such a receiver is.

`x.*` is like any place that an accessor yields. A `Copy` value is copied out of
it. No other value is moved out of it. `x` is held for as long as
`x.*` is in use, and what `deref` needs is found as for any call. A function
that has `x` as a local or takes it by value therefore cannot return `x.*`
([fn.accessor.origin](04-functions.md)). `Ref::deref(self)` and
`Static::get(self)` stay, which hold only the lifetime or nothing.

In `x.* = e`, and where a part of `x.*` is assigned, `e` is evaluated first and
then `deref_mut` is called. So `e` may read `x`. The same holds for `x.* += e` and the other
compound assignments, which call `deref_mut` once.

```
b.* = Point { x: 5, y: 6 };         // accept: b is a `let mut` of type Box<Point>
b.* = Point { x: b.y, y: b.x };     // accept: the right side is read first
let n = count.*;                    // accept: count is a Box<u32>
let w = width(&r.*.*);              // accept: r is a Ref<k, Box<Point>>, where Alive<k> is held
let p = b.*;                        // reject: Point is not Copy
```

r[ops.deref.explicit]
Only a dot and an index follow a type without a `.*`, and each of them follows one
([ops.deref.dot](#the-dot-and-the-index)). `&x` lends `x` itself,
whatever the type of the parameter is, and an operand, an argument, a
`let` and a result are what is written. Where the type of `x` is not the one
expected, and `x.*`, or `x.*.*` and so on, has that type, the error suggests it.

```
fn width(p: &Point) -> u32 { p.x }
fn kind<T: ?Discard + Kind>(x: &T) -> u32 { x.kind() }

width(&b.*);        // accept: b is a Box<Point>
width(&b);          // reject: `b` is a `Box<Point>`: write `&b.*`
greet(&NAME.*);     // accept: const NAME: Static<str>
n.* == 3            // accept: n is a Box<u32>
n == 3              // reject: write `n.*`
kind(&b);           // the box is lent: `T` is Box<Point>, which must implement Kind
kind(&b.*);         // the point is lent
```

r[ops.deref.logic]
`x.*` is runtime code, and so is a dot or an index that follows a type. In a
contract, a proof or a logic fn none of them is written. A type gives a logic
fn for its value where it has one, as `Box::value`.

## The dot and the index

`ops.deref.dot`, revised: `x.f` is the field `f` of the type of `x`. If that type has no field `f` and
implements `Deref`, `x.f` is `x.*.f`. `x.m(..)` is the method `m` of the type of `x`. If that type has no
method `m` and implements `Deref`, it is `x.*.m(..)`. So a member of the type itself is
always preferred, and at most one step is left out. A second one is written.

- A method whose receiver has a written type ([fn.method.receiver](04-functions.md)) is a method
  of that type, after the type's own. For `fn iter(self: Ref<k, Self>)` in `impl List`,
  `r.iter()` with `r: Ref<k, List>` takes `r` by value and no step is made.
- If `x` is a computed value, the rule starts from the local that holds it
  ([values.place.fresh](03-values-and-places.md)). So `pick(r, s).x` reads a field
  through the `Ref` that `pick` returns.
- If it depends on an argument that is not known yet which implementation of `Deref` the type of `x` has,
  the program is rejected, and the message asks for the type. No implementation is chosen because its
  `Target` has the member.

r[ops.deref.index]
`x[i]` and `x[a..b]` index `x` if its type is an array or a slice or implements
`Index` ([ops.index](06-operations.md)). If it is none of these and implements `Deref`, they are `x.*[i]` and
`x.*[a..b]`. As with a dot, at most one step is left out.

```
p.x                 // `p.*.x`, for p: Ref<k, Point>
p.x = 3;            // `p.*.x = 3`, for p: RefMut<k, Point>
r.x                 // reject: r is a Ref<k, Box<Point>>; write `r.*.x`
b[1]                // `b.*[1]`, for b: Box<[u32; 4]>
```

## How it is written

`ops.precedence`, revised: In the first row, method calls, field access, calls, indexing and `?`
are joined by `.*`. The second row is prefix `-`, `!`, `&` and `&mut`: there is no prefix `*`. So `&b.*`
lends what `b` leads to, `-n.*` negates it, and `v.*[0]` and `b.*.x` are parts of it.

`syntax.expr`, revised: The `postfix` production gains `.*`, and `prefix` loses `*`. Where a
program writes a prefix `*`, the error names `x.*`, with the fix.

`syntax.lex.tokens`, revised: Adds: "`.*` is one token." So `n.*=1` assigns to `n.*`. `.*` followed at once
by a `*` is an error, and `n.* * m` is a product.

Where another chapter writes `*x` for following a type, it means `x.*`: `ops.index`,
`ops.pat.modes`, `ptr.borrow`, `values.match.place`, `life.final`, `life.scope`, `ops.by.operands`, chapter 14 and
chapter 40.
