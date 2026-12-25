# 145. One lifetime per `using` block

[RFC 0145](../design/rfcs/0145-one-lifetime-per-block.md) proposes these rules,
and none is implemented. They change chapters 6, 7, 10 and 13. The table at
the end names what changes.

r[ops.using.period]
A key type may implement `Period`, which begins and ends the time that a key
stands for. A scope of the trait `During`, or `DuringMut`, is entered for a key
that already exists, and is left once that time is over:

```
trait Period: Logical {
    type Held<k: Self>: ?Discard + Fungible;
    logic fn over(k: Self) -> Prop;
    fn begin() -> (k: Self) gives(Self::Held<k>);
    fn end<k: Self>() needs(Self::Held<k>) gives(@(Self::over(k)));
}

trait During {
    type Key: Period;
    type Inside<k: Key>;
    logic fn entered<k: Key>(s: ModelOf<Self>, x: ModelOf<Inside<k>>) -> Prop;
    fn enter<k: Key>(&self) -> (x: Inside<k>)
        needs(&<Key as Period>::Held<k>) gives(@(Self::entered::<k>(self, x)));
    fn exit<k: Key>(&self) needs(@(<Key as Period>::over(k)));
}
```

`DuringMut` has the same members, and its `enter` and `exit` take `&mut self`. A
component of a `using` head may be of a type that implements `During` or
`DuringMut`. Which one is used is decided as between `Scope` and `ScopeMut`, and the
place is held and kept from other uses as it is for those
([ops.using.exclusive](06-operations.md)). A type that implements `Scope`
or `ScopeMut` implements neither `During` nor `DuringMut`.

r[ops.using.period.one]
The components of one head whose `Key` is the same type `P` share one key. The block

1. holds every component's place;
2. calls `P::begin` once for each such `P`;
3. enters the components left to right, those that share `P` for its key;
4. runs the body, with one permission `Held<k>` for each `P`
   ([ops.using.deed](06-operations.md));
5. at every exit from the body, calls `P::end` with that permission and exits the components right to left,
   those that share `P` with the proof of `over(k)` that `end` gave;
6. releases every hold, right to left.

Whether two components have the same `Key` is decided where the block is checked. In
a generic function two keys are the same only if the bounds there say so, whatever
the types turn out to be. A head that names one place of a tuple type whose
components are such scopes means a head of the components, in order.

r[ops.using.period.key]
In `using<K>` the head has one key for each `Period` type among its components,
and one for each component that is a `Scope` or `ScopeMut`, in the order in which each
first occurs. `K` is a single name if there is one key, and otherwise a tuple of that many.

r[ops.using.period.only]
The functions of `Period`, and `enter` and `exit` of `During` and `DuringMut`, are
named only by the calls that `using` makes, as [ops.using.only](06-operations.md) says
of `Scope`. A program can't call them or use them as values.

r[life.block]
`Lifetime` implements `Period`, with `Held<k> = Alive<k>` and `over(k) = Dead(k)`. `begin` is the rule
*New* and `end` the rule *End*. `Lending<T>` implements `During` and
`LendingMut<T>` implements `DuringMut`, with `Key = Lifetime`. Their `enter` is the rule
*Lend held*, and their `exit` has an empty body. So the places that
one `using` head lends are lent for one lifetime, and no lifetime begins or ends in
another way. Two places that need separate lifetimes are lent by two blocks.

r[core.check.enter.key]
A function that implements `enter` of `During` or `DuringMut` is called only by
`enter v := f<k>(&x, args) -> (ys)`, or with `&mut x`. This is checked as
[core.check.enter](13-core.md) and [core.check.enter.exclusive](13-core.md) say,
except that `k` is an argument and `f` may take more than the place. The entry records
in the hold the implementation's `exit`, at `k`. That function is called as
[core.check.enter.pinned](13-core.md) says, with what its own `needs` asks for in place of a
permission `Held`. `release x` requires the exit, as it does for every entry. `begin` and `end` of
`Period` are ordinary calls.

## Applying the patch

| Existing rule | Change on acceptance |
|---|---|
| `ops.using`, `ops.using.exclusive`, `ops.using.head` (chapter 6) | A component may implement any of the four traits. `DuringMut` holds its place as `ScopeMut` does. |
| `ops.using.key`, `ops.using.only` (chapter 6) | Extended by `ops.using.period.key` and `ops.using.period.only`. |
| `ops.using.deed`, `ops.using.order` (chapter 6) | One permission for each key in place of one for each component. All `end` calls come before the exits that need them. |
| `gen.scope.tuple` (chapter 7) | A tuple of lent places no longer implements `Scope`, since its components don't. |
| `life.types`, chapter 2 | `Lent` is removed. |
| `life.rules` (chapter 10) | *Lend* and *Reclaim* are removed, which leaves nine rules. *Lend held* gives a reference for a given `k`, provided that the place stays held until `Dead(k)`. |
| `life.scope`, `life.lend.several` (chapter 10) | Removed, with the methods `shared` and `exclusive`. |
| `life.lend` (chapter 10) | The two implementations are those of `life.block`. |
| `core.check.enter`, `core.check.enter.exclusive`, `core.check.enter.pinned` (chapter 13) | Extended by `core.check.enter.key`. |
| The `using` row and `elab.hold` (chapter 14) | The calls of `ops.using.period.one`, on every way out of the block. |
| `trusted.lifetimes` (`design/TRUST.md`) | "Given that a scope's `exit` is passed a permission" becomes "given that a place is released only after an exit that was given `Dead(k)`". |
