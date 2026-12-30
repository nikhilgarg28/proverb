# 216. Proposed: partial values (RFC 0216)

**The rules in this chapter are from
[RFC 0216](../design/rfcs/0216-partial-values.md), which the owner has
accepted.** They are not built yet. The conversions build on
[RFC 0187](../design/rfcs/README.md), which is a draft too, and wait for it.

These rules make an exception to rules that stand elsewhere:

| Rule | What changes |
|---|---|
| `layout.order` | The struct that `partial.derive` declares takes the order of the original (`partial.derive.layout`) |
| `types.class.discard.fields`, `values.drop.fields` | That struct may have a field that is not `Discard` without saying so (`partial.drop`) |
| `types.class.discard.param` | `Slot<T>` is `Discard` as `partial.slot.discard` says, not wherever `T` is. Other unions stay as they are |
| The array form `[o; n]` of chapter 13 | With `Slot::Uninit` or `T::uninit()` for `o`, the element need not be `Copy`, and `T::uninit()` is called for each (`partial.slot.repeat`) |
| `ops.union`, `values.drop.union` | A slot that is `Discard` can be let go and assigned over with its variant unknown (`partial.drop`) |
| `values.drop.discard` | A derived partial struct, or an array of slots or of such structs, is let go as `partial.drop` says. For slots known to be `Uninit` that does what `forget_empty` does (`mem.inline.forget`) |
| `mod.std.trusted`, `reprchange.authority` (RFC 0187) | `std::partial` has a trusted function that gives proofs of `reinterprets` (`partial.slot.convert`) (`trusted.slot-image`) |
| `gen.derive` | `Partible` is derived by the compiler, as `Copy` is, and not from a shape |

r[partial.slot]
`std::heap` has `union Slot<T: ?Discard + ?Send> { Uninit, Init(T) }`, which
`std::partial` exports too. It is `Copy` where `T` is, and was not before. `s.write(x)` requires that `s` is `Uninit` and
leaves `Init(x)`. `s.get()` and `s.get_mut()` require `Init(x)` and lend `x`; when
a `&mut` loan ends, `s` is `Init` of what it left. `s.take()` requires `Init(x)`,
gives `x` and leaves `Uninit`.

r[partial.slot.discard]
`Slot<T>` is `Discard` exactly where `T` is `Discard` and letting a `T` go runs no
destructor, of its own or of a part. So a slot of a type
with a destructor can't be given to code that lets go of any `Discard` value.

r[partial.slot.layout]
`Slot<T>` has the size and the alignment of `T`, for every `T`, and the payload is
at offset 0. Making `Slot::Uninit` writes no byte, and neither does making
`[Slot::Uninit; N]` or assigning either of them.

r[partial.slot.repeat]
`[Slot::Uninit; N]` is an array of `N` slots that are each `Uninit`, for every `T`,
also one that is not `Copy`. For a `Partible` type `T`, `[T::uninit(); N]` calls
`T::uninit()` once for each element, so each is `T::nothing()`, and its type need not
be `Copy`. Where this implementation and those of the fields inside it are derived or
of `std::partial`, all of it is empty slots, and no byte is written. One written by
hand can have a `nothing()` with bytes in it, which its `uninit` then writes.

r[partial.slot.convert]
`std::partial` has one trusted function (`mod.std.trusted`). It is erased, as
`never_wraps` of `std::sync` is, so a call costs nothing:

```proverb-loose
#[attr(Erase)]
pub trusted "a filled slot stores its value at offset 0, and nothing else"
fn slot_image<T: ?Discard + ?Send>() -> (
    filled: @(forall |x: Snap<T>| reinterprets<Slot<T>, T>(Slot::Init(x), x)),
    back: @(forall |x: Snap<T>| reinterprets<T, Slot<T>>(x, Slot::Init(x))),
);
```

It holds for every `T` whose layout fits, so it needs no premise. It promises
nothing of `Slot::Uninit`. A proof for a struct or an array takes these facts as it
takes any other, and the library strategy for `reinterprets` stays as it is. `x`
crosses it whole, at its own type, so nothing has to be known of what is inside
it, and its obligations stay as they were. The slot adds none.

r[partial.trait]
A type is `Partible` if it has a type `Partial`, its value with nothing filled,
and proofs that a filled one converts to the type and back:

```proverb-loose
pub trait Partible: ?Discard {
    type Partial: ?Discard;
    fn uninit() -> (p: Self::Partial) gives(@(snap!(p) === Self::nothing()));
    open logic fn nothing() -> Snap<Self::Partial>;
    open logic fn full(p: Snap<Self::Partial>) -> Prop;
    open logic fn opened(v: Snap<Self>) -> Snap<Self::Partial>;
    open logic fn value(p: Snap<Self::Partial>, h: @(Self::full(p))) -> Snap<Self>;
    logic fn opens(v: Snap<Self>) -> @(Self::full(Self::opened(v)));
    logic fn closes(p: Snap<Self::Partial>, h: @(Self::full(p)))
        -> @(Self::opened(Self::value(p, h)) === p);
    logic fn returns(v: Snap<Self>)
        -> @(Self::value(Self::opened(v), Self::opens(v)) === v);
    #[attr(Erase)]
    fn converts() -> (
        to: @(forall |v: Snap<Self>| reinterprets<Self, Self::Partial>(v, Self::opened(v))),
        from: @(forall |v: Snap<Self>| reinterprets<Self::Partial, Self>(Self::opened(v), v)),
        size: @(layout_size<Self::Partial>() === layout_size<Self>()),
        align: @(layout_align<Self::Partial>() === layout_align<Self>()),
    );
}

pub type Partial<T: Partible> = <T as Partible>::Partial;
```

An implementation may be written by hand. It is checked like any other, so it can
promise only a conversion that it proves. Loans, boxes and arrays need the equal size
and alignment.

r[partial.trait.std]
The integer types, the floats, `bool` and `char` are `Partible` with
`Partial = Slot<Self>`. `[T; N]` is `Partible` where `T` is, with
`[Partial<T>; N]`. A tuple is not: the order of its parts in memory depends on
their types (`layout.order`), so a tuple of slots can have another one.

r[partial.trait.array]
For an array the members go by the elements. `full(p)` says that each `p[i]` is
full. The lemmas `nothing_at`, `opened_at` and `value_at` of `std::partial` say that
the element at `i` of `nothing()`, `opened(v)` and `value(p, h)` is `T::nothing()`,
`T::opened(v[i])` and `T::value(p[i], _)`. Proof search uses them.

r[partial.derive]
`#[derive(Partible)]` on a struct `S` declares `SPartial`, with the parameters and
the visibility of `S`, and implements `Partible` for `S`. `SPartial` has the
fields of `S`, with their names, order and visibility. The type of a field is
found from the type that is written for it in `S`:

- for an array, the array of what is found for its elements;
- for a type that is `Partible` where `S` is declared, its `Partial`;
- for any other type `F`, a tuple among them, `Slot<F>`.

A type parameter `T` is `Partible` here only if `S` declares `T: Partible`. A type
that derives `Partible` counts as one that is. A declaration that is called
`SPartial` already is an error, as two of one name are.

r[partial.derive.reject]
The derive is refused on

- an enum and a union;
- a struct with a `Drop` implementation of its own, or `!Discard`;
- a struct with a proof, a permission or a logical value among its fields, or with
  a field whose type mentions another field;
- a struct with a field that can be named in fewer places than the struct. Whoever
  can fill all fields can make the struct, also one whose fields have no bytes.

r[partial.derive.layout]
`SPartial` has the layout of `S`: the same size and alignment, and each field at
the same offset, for all arguments of the parameters. Its spare values are those
that its own fields leave (`layout.spare`), so a field that is a slot gives none.
The compiler supplies this fact, which the conversions of `partial.trait` rest on.

r[partial.drop]
`SPartial` is `Discard` exactly where all its fields are, and has no obligation
beside theirs. Wherever a value of that type is let go, at the end of a scope, by an
assignment over it or by `let _ = p`, that is done field by
field: a slot is let go where it is `Discard`, or known to be `Uninit`, or `Init` of a value
that can be let go. An array of slots or of such structs, or of arrays of them, is
let go element by element in the same way, with one fact for all elements where they
are not `Discard`. A `Partial` written by hand keeps the rules of its own type, as a
field and as an element.

r[partial.finish]
`std::partial::finish<T>(p)` takes a `Partial<T>` with a proof of `T::full(p)` and
returns the `v` with `T::opened(v) === p`, which is the only one. `open<T>(v)` takes a `T` and returns
`T::opened(v)`, with a proof that it is `full`. `finish_ref` and `open_ref` do so for
a `&`, within what `reprchange.borrow` allows, and `finish_box` and `open_box` for a
`Box`, in the same allocation. `finish_mut` lends a full partial value as a
`&mut T`: when the loan ends, the partial value is `opened` of what it left, and
`full`. `[Slot<T>; N]` and `&mut [Slot<T>]` have the same for any `T`. None
of them runs any code but the move of its argument.

r[partial.finish.mut]
A `&mut T` does not convert to `&mut Partial<T>`, since the borrower could leave a
slot `Uninit`.

r[partial.spare]
`v.spare()` borrows a `Vec<T, A>` by `&mut` and lends the part of its capacity that
is not in use, with every slot `Uninit`. It allocates nothing. `r.slots()` is a
`&mut [Slot<T>]` of it: its elements are the slots as they are, and the slots are
then what the loan left. The result is `!Discard`, and only `r.commit(k)` ends it,
which requires that the first `k` slots are `Init` and the others `Uninit`. The
vector then has those `k` values after the ones it had.
