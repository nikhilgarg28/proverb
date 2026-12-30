# 216. Proposed: partial values (RFC 0216)

**The rules in this chapter are from
[RFC 0216](../design/rfcs/0216-partial-values.md), a draft that the owner has not
accepted.** They change no other rule. The conversions build on
[RFC 0187](../design/rfcs/README.md), which is a draft too, and wait for it.

r[partial.slot]
`std::heap` has `union Slot<T> { Uninit, Init(T) }`, which `std::partial` exports
too. It is `Copy` where `T` is. `s.write(x)` requires that `s` is `Uninit` and
leaves `Init(x)`. `s.get()` and `s.get_mut()` require `Init(x)` and lend `x`; when
a `&mut` loan ends, `s` is `Init` of what it left. `s.take()` requires `Init(x)`,
gives `x` and leaves `Uninit`.

r[partial.slot.layout]
`Slot<T>` has the size and the alignment of `T`, for every `T`, and the payload is
at offset 0. Making `Slot::Uninit` writes no byte, and neither does making
`[Slot::Uninit; N]` or assigning either of them.

r[partial.slot.convert]
For every snapshot `x` of `T`, `reinterprets<Slot<T>, T>(Slot::Init(x), x)` and
`reinterprets<T, Slot<T>>(x, Slot::Init(x))` hold. There is no such proof for
`Slot::Uninit`. This is one more step of a proof on a region of storage: it
carries the parts of `x` across unchanged, and adds none.

r[partial.trait]
A type is `Partible` if it has a type `Partial`, its value with nothing filled,
and proofs that a filled one converts to the type and back:

```proverb-loose
pub trait Partible: ?Discard {
    type Partial: ?Discard;
    fn uninit() -> (p: Self::Partial) gives(@(snap!(p) === Self::nothing()));
    logic fn nothing() -> Snap<Self::Partial>;
    logic fn full(p: Snap<Self::Partial>) -> Prop;
    logic fn opened(v: Snap<Self>) -> Snap<Self::Partial>;
    logic fn value(p: Snap<Self::Partial>, h: @(Self::full(p))) -> Snap<Self>;
    logic fn opens(v: Snap<Self>) -> @(Self::full(Self::opened(v)));
    logic fn closes(p: Snap<Self::Partial>, h: @(Self::full(p)))
        -> @(Self::opened(Self::value(p, h)) === p);
    logic fn to_partial(v: Snap<Self>)
        -> @(reinterprets<Self, Self::Partial>(v, Self::opened(v)));
    logic fn from_partial(v: Snap<Self>)
        -> @(reinterprets<Self::Partial, Self>(Self::opened(v), v));
}

pub type Partial<T: Partible> = <T as Partible>::Partial;
```

An implementation may be written by hand. It is checked like any other, so it can
promise only a conversion that it proves.

r[partial.trait.std]
The integer types, the floats, `bool` and `char` are `Partible` with
`Partial = Slot<Self>`. A tuple and `[T; N]` are `Partible` where their parts are,
with a tuple of the parts' partial types and `[Partial<T>; N]`.

r[partial.derive]
`#[derive(Partible)]` on a struct `S` declares `SPartial`, with the parameters and
the visibility of `S`, and implements `Partible` for `S`. `SPartial` has the
fields of `S`, with their names, order and visibility. The type of a field is
found from the type that is written for it in `S`:

- for a tuple or an array, the same tuple or array of what is found for its parts;
- for a type that is `Partible` where `S` is declared, its `Partial`;
- for any other type `F`, `Slot<F>`.

A type parameter `T` is `Partible` here only if `S` declares `T: Partible`.

r[partial.derive.reject]
The derive is refused on an enum and on a union, on a struct with a `Drop`
implementation of its own or `!Discard`, and on a struct with a proof or a
permission among its fields, or with a field whose type mentions another field.

r[partial.derive.layout]
`SPartial` has the layout of `S`: the same size and alignment, and each field at
the same offset, for all arguments of the parameters.

r[partial.finish]
`std::partial::finish<T>(p)` takes a `Partial<T>` with a proof of `T::full(p)` and
returns the `T` whose `opened` is `p`. `open<T>(v)` takes a `T` and returns
`T::opened(v)`. Both have forms for `&`, and for `Box` in the same allocation.
`finish` has one for `&mut`: when the loan ends, the partial value is `opened` of
what it left. `[Slot<T>; N]` and `&mut [Slot<T>]` have the same for any `T`. None
of them runs any code but the move of its argument.

r[partial.finish.mut]
A `&mut T` does not convert to `&mut Partial<T>`, since the borrower could leave a
slot `Uninit`.

r[partial.spare]
`v.reserve_spare(n)` borrows a `Vec` and lends the unused part of its capacity, at
least `n` slots, all `Uninit`. `r.slots()` is a `&mut [Slot<T>]` of it. The
reservation has to be ended with `r.commit(k)`, which requires that the first `k`
slots are `Init` and the others `Uninit`. The vector then has those `k` values
after the ones it had.
