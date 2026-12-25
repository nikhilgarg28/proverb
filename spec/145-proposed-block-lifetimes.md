# 145. One lifetime per `using` block

[RFC 0145](../design/rfcs/0145-one-lifetime-per-block.md) proposes these rules,
and none is implemented. They change chapters 6, 7, 10 and 13. The table at
the end names what changes.

r[ops.using.period]
A key type may implement `Period`, which begins and ends the permission of a
key. A scope of the trait `During`, or `DuringMut`, is entered for a key
that already exists:

```
trait Period: Logical {
    type Held<k: Self>: ?Discard + Fungible;
    fn begin() -> (k: Self) gives(Self::Held<k>);
    fn end<k: Self>() needs(Self::Held<k>);
}

trait During {
    type Key: Period;
    type Inside<k: Key>;
    logic fn entered<k: Key>(s: ModelOf<Self>, x: ModelOf<Inside<k>>) -> Prop;
    fn enter<k: Key>(&self) -> (x: Inside<k>)
        needs(&<Key as Period>::Held<k>) gives(@(Self::entered::<k>(self, x)));
}
```

`DuringMut` has the same members, and its `enter` takes `&mut self`. A
component of a `using` head may be of a type that implements `During` or
`DuringMut`. Which one is used is decided as between `Scope` and `ScopeMut`
([ops.using.exclusive](06-operations.md)). A type implements neither `Scope`
nor `ScopeMut` beside `During` or `DuringMut`.

r[ops.using.period.one]
The components of one head whose `Key` is the same type `P` share one key. The block

1. holds every component's place;
2. enters the components left to right. Before the first of those that share
   `P` it calls `P::begin`, and each of them is entered for that key;
3. runs the body;
4. at every exit from it, leaves the components right to left. Where it would leave the first
   of those that share `P`, it calls `P::end` for the key, with the block's
   permission ([ops.using.deed](06-operations.md));
5. releases every hold, right to left, after all of these calls.

r[ops.using.period.key]
In `using<K>` the head has one key for each `Period` type among its components,
and one for each component that is a `Scope` or `ScopeMut`, in the order in which each
first occurs. `K` is a single name if there is one key, and otherwise a tuple of that many.

r[ops.using.period.only]
`begin` and `end` of `Period`, and `enter` of `During` and `DuringMut`, are
called only by `using`, as [ops.using.only](06-operations.md) says of `Scope`.

r[life.block]
`Lifetime` implements `Period`, with `Held<k> = Alive<k>`. `begin` is the rule
*New* and `end` the rule *End*. `Lending<T>` implements `During` and
`LendingMut<T>` implements `DuringMut`, with `Key = Lifetime`. So the places that
one `using` head lends are lent for one lifetime, and no lifetime begins or ends in
another way. Two places that need separate lifetimes are lent by two blocks.

r[core.check.period]
`begin (k, o) := f() for (x1, .., xn)` calls `f`, which must be the function
that an implementation of `Period` names for `begin`. Each `xi` is a name
bound by a hold in force that has not been entered. The hold of each records
the function the same implementation names for `end`, and `k`.
`enter v := g<k>(&xi, &p) -> (ys)`, or with `&mut xi` where `g` implements `DuringMut`,
needs a hold `xi` that recorded `k` and a permission `p` of type `Held<k>`. The
implementation `g` belongs to has a `Key` equal to the type of `k`. Each such hold is entered once. The
function for `end` is called only as `end k := e<k>(o)`, with `o` as in
[core.check.enter.pinned](13-core.md), once, for the holds that recorded it.
`release xi` requires that it has been called. These functions are called by no other
statement. The core knows of no lifetime.

## Applying the patch

| Existing rule | Change on acceptance |
|---|---|
| `ops.using` (chapter 6) | A head may name a place of a type that implements `During` or `DuringMut`. |
| `ops.using.head` (chapter 6) | Each component may implement any of the four traits. |
| `ops.using.key` (chapter 6) | "`K` has the shape of the head's key" becomes `ops.using.period.key`. |
| `gen.scope.tuple` (chapter 7) | A tuple of lent places is no longer a `Scope`, since its components aren't. It is still a head. |
| `life.rules` (chapter 10) | *Lend* and *Reclaim* are removed, which leaves nine rules. *New* and *End* are called only by `using`. *Lend held* gives a reference for the block's `k` with `&Alive<k>`, and no longer makes a lifetime. |
| `life.types`, chapter 2 | `Lent` is removed. |
| `life.scope` (chapter 10) | Removed, with the methods `shared` and `exclusive` that take a closure. |
| `life.lend` (chapter 10) | The two implementations are those of `life.block`. |
| `life.lend.several` (chapter 10) | Removed. `using<k> (xs.lend(), allowed.lend())` says it. |
| `core.check.hold`, `core.check.enter` (chapter 13) | A hold may be entered for a period, by `core.check.period`. |
