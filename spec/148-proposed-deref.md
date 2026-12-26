# 148. Proposed: following a type to its value (RFC 0148)

**Every rule in this chapter is from
[RFC 0148](../design/rfcs/0148-deref.md), which the owner accepted on 2026-12-25. It is not built yet.**
Rules marked "revised" replace their namesakes in chapters 6, 10 and 30. Those chapters keep their
text until the build.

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

An implementation may write its contract with `shows` opened, and a call at a known type then gives
that fact. [gen.trait.contract.restate](41-proposed-range-loops.md) allows this in an
`impl Deref`, where `shows` is a member. For an `impl DerefMut` that rule is revised: the logic members
that an implementation may write out are its own and those of the implementations that meet its trait's
supertraits for the same type. So `deref_mut` may open `<Self as Deref>::shows`, and after
`b.* = 7` a program knows that the box holds 7.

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
| `Static<T>` | `T` | `()` | `v === Static::value(p)` | no |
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

`x` may be a place, a constant, a const parameter, or a computed value. A constant is not
followed where `deref_mut` is needed, since the write would go to a copy. A computed value goes
into an unnamed local that lasts to the end of the statement, so `width(&make().*)` is accepted. It has to be consumed
or discarded there like any local, and `let p = &make().*;`, which would outlast it, is
rejected: the message says to name the value first.

`x.*` is like any place that an accessor yields. A `Copy` value is copied out of
it. No other value is moved out of it. `x` is held for as long as
`x.*` is in use, and what `deref` needs is found as for any call. A function
that has `x` as a local or takes it by value therefore cannot return `x.*`
([fn.accessor.origin](04-functions.md)). `Ref::deref(self)` and
`Static::get(self)` stay, which hold only the lifetime or nothing.

Wherever a place is used, the indices in it are evaluated from left to right before any step in it is
made. In an assignment `e` comes before them. So `b.* = e` and `b.*[i] = e` may read `b` in `e` and in `i`.
The same holds for `b.* += e` and the other compound assignments, which call `deref_mut` once.

A written step is a call like any other. `x.* # (&a)` gives it what it needs, and `let n # h = x.*;`
names what it proves.

```
b.* = Point { x: 5, y: 6 };         // accept: b is a `let mut` of type Box<Point, Malloc>
b.* = Point { x: b.y, y: b.x };     // accept: the right side is read first
v.*[v.len() - 1] = 0;               // accept: the index is evaluated first, and `0 < v.len()` is known
let n = count.*;                    // accept: count is a Box<u32, Malloc>
let w = width(&r.*.*);              // accept: r is a Ref<k, Box<Point, Malloc>>, where Alive<k> is held
let p = b.*;                        // reject: Point is not Copy
HOME.* = p;                         // reject: HOME is a constant
```

r[ops.deref.explicit]
Only a dot and an index follow a type without a `.*`, and each of them follows one
([ops.deref.dot](#the-dot-and-the-index)). `&x` lends `x` itself,
whatever the type of the parameter is, and an operand, an argument, a
`let` and a result are what is written. Where the type of `x` is not the one
expected, and `x.*` or `x.*.*` has that type, the error suggests it.

```
fn width(p: &Point) -> u32 { p.x }
fn kind<T: ?Discard + Kind>(x: &T) -> u32 { x.kind() }

width(&b.*);        // accept: b is a Box<Point, Malloc>
width(&b);          // reject: `b` is a `Box<Point, Malloc>`: write `&b.*`
greet(&NAME.*);     // accept: const NAME: Static<str>
n.* == 3            // accept: n is a Box<u32, Malloc>
n == 3              // reject: write `n.*`
kind(&b);           // the box is lent: `T` is Box<Point, Malloc>, which must implement Kind
kind(&b.*);         // the point is lent
```

r[ops.deref.logic]
`x.*` is runtime code, and so is a dot or an index that follows a type. In a
contract, a proof or a logic fn none of them is written. A type gives a logic
fn for its value where it has one, as `Box::value`.

## The dot and the index

`ops.deref.dot`, revised: `x.f` is the field `f` of the type of `x`, a name or a position. If that type
has no field `f` that is visible here and implements `Deref`, `x.f` is `x.*.f`. `x.m(..)` is the method
`m` of the type of `x`. If that type has no method `m` that is visible here and
whose bounds hold, and implements `Deref`, it is `x.*.m(..)`. So a member of the type itself is
always preferred, and what a type keeps private never hides a member of the value it leads to. At
most one step is left out. A second one is written.

- A method whose receiver has a written type ([fn.method.receiver](04-functions.md)) is a method
  of that type, after the type's own. For `fn iter(self: Ref<k, Self>)` in `impl List`,
  `r.iter()` with `r: Ref<k, List>` takes `r` by value and no step is made.
- If `x` is a computed value and the step is made, `x.f` is `x.*.f` in everything, so `pick(r, s).x` is
  a place behind the `Ref` that `pick` returns. A field of the type itself is read
  by [values.place.fresh](03-values-and-places.md), as before.
- If the choice depends on an argument that is not known yet, such as which implementation of `Deref` the
  type of `x` has, the program is rejected, and the message asks for the type. Nothing is
  chosen because it has the member.

r[ops.deref.index]
`x[i]` indexes `x` if its type is an array or a slice, or implements `Index` for any type of index
([ops.index](06-operations.md)). Otherwise, if the type implements `Deref`, it is `x.*[i]`. A range is a part of
an array or a slice only, so `x[a..b]` is `x.*[a..b]` if the type of `x` is neither and implements `Deref`.
As with a dot, at most one step is left out.

Each step is a call of its own, and what is known of the value that one yields is known of the next only
as far as `shows` says. For a `Box`, a `Vec` or a `Ref` that is enough: `if i < v.len() { v.*[i] }` is
accepted. A `RefMut` says nothing, so a test and an index that relies on it go through one step,
`let s = &mut m.*;`. The place that a step yields has no name in logic ([ops.by.operands](37-proposed-proof-slots.md)), so `b[i] by h`
is rejected as `b.*[i] by h` is, and is written with such an `s`.

```
p.x                 // `p.*.x`, for p: Ref<k, Point>
p.x = 3;            // `p.*.x = 3`, for p: RefMut<k, Point>
r.x                 // reject: r is a Ref<k, Box<Point, Malloc>>; write `r.*.x`
b[1]                // `b.*[1]`, for b: Box<[u32; 4], Malloc>
b.cell              // `b.*.cell`, for b: Box<Node, Malloc>: the box has a field of that name, which is private
```

## How it is written

`ops.precedence`, revised: In the first row, method calls, field access, calls, indexing and `?`
are joined by `.*`. The second row is prefix `-`, `!`, `&` and `&mut`: there is no prefix `*`. So `&b.*`
lends what `b` leads to, `-n.*` negates it, and `v.*[0]` and `b.*.x` are parts of it.

`syntax.expr`, revised: The `postfix` production gains `.*`, and `prefix` loses `*`. Where a
program writes a prefix `*`, the error names `x.*`, with the fix.

`syntax.lex.tokens`, revised: Adds: "`.*` is one token." So `n.*=1` assigns to `n.*`. `.*` followed at once
by a `*` is an error, and `n.* * m` is a product.

`ops.index`, revised in one phrase: "as prefix `*r` is bound" becomes "as the postfix `r.*` is bound".
[ops.deref.index](#the-dot-and-the-index) says when an index follows a type first.

Other chapters write a prefix `*` in two senses. Where it follows a type, it is now `x.*`: `ptr.borrow`,
`values.match.place`, `life.final`, `life.scope`, chapter 14 and chapter 40. Where it stands before a
place that is lent already, it is dropped, since such a place is written by its name: `ops.pat.modes`, whose `&*e` is `&e`, the
"`*r` of a reference" in `ops.by.operands`, and the `*self` of chapter 60.
