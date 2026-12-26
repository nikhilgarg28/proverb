# 111. Proposed: fixed layouts, valid bytes and transmute (RFC 0111)

**Every rule in this chapter is from
[RFC 0111](../design/rfcs/0111-repr-and-transmute.md), proposed. None is
on main. PR 600 builds `layout.repr.align`.** It builds on
[chapter 82](82-proposed-machine-model.md), whose `mach.value.size` (RFC 0112) gives
the size and the alignment of every type.
The amendments at the end say what changes in other chapters. The choices behind
the rules are on [repr-and-transmute](../issues/repr-and-transmute.md).

## Fixed layouts

r[layout.repr]
`#[repr(..)]` stands before a struct, an enum or a union, at most once, and fixes
its layout:

| Form | On | Layout |
|---|---|---|
| `C` | a struct, a union | `layout.repr.c` |
| `transparent` | a struct | `layout.repr.transparent` |
| an integer type | an enum whose variants have no payload with bytes | `layout.repr.tag` |
| `C`, then an integer type | an enum | `layout.repr.tag` |
| `align(N)`, alone or after `C` | a struct | `layout.repr.align` |

Any other form, and one that does not fit the declaration, is an error (P0296).
So is an integer type on an enum with no variant. So are `#[repr(C)]` on an enum
with no integer type, whose size C leaves to its compiler, and an integer type
alone on an enum with a payload, which Rust lays out in another way than `C`
with the integer type. `#[repr(..)]` on a logical type is an error, and so is
one on an `extern struct`, which has C's layout already. An `extern enum` takes
the same forms as an enum. A struct declared in a `spec mod` has its `repr` there, as
it has its derives, and not on the struct of the implementation (`mod.spec.fields`).

A type has a **fixed layout** if it has a `repr` other than `align(N)` alone, or is
an `extern struct`. The order and the offsets of its fields are known to the
program and to proofs. A type without one keeps the promise of
`mach.value.size` and no other. A tuple has no fixed layout. Element `i` of an
array is at `i` times the element's size, whatever the element is.

A field with no bytes counts for nothing here: a logical field, a proof, a
permission, `Phantom`, and a type of size 0. A field whose type mentions a type
parameter or a const parameter counts as one with bytes, whatever the
arguments are.

r[layout.repr.c]
`#[repr(C)]` on a struct places the fields in the order of their declaration.
The first is at 0 and each other at the next multiple of its alignment after the
one before it. The struct's alignment is the largest of its fields', and its
size is rounded up to a multiple of that. `#[repr(C)]` on a union places every
variant at 0, each as such a struct. Sizes and alignments are those of
`mach.value.size`, so they are the target's: `struct { a: u8, b: u64 }` has 12
bytes on i686 Linux and 16 on x86-64.

A field may have a type without a fixed layout. Its size and alignment are
known, so the fields after it have known offsets.

Where the `n` fields with bytes all have one and the same type `T`, and there is no
`align`, the struct has the layout of `[T; n]` by definition. So `layout_size<Rgb<T>>()`
is `layout_size<[T; 3]>()` for a type parameter `T` too, for
`#[repr(C)] struct Rgb<T> { r: T, g: T, b: T }`.

`#[repr(C)]` does not say that values may cross to C. An `extern struct` has this
layout and says that too (`trust.abi.type`).

r[layout.repr.transparent]
A `#[repr(transparent)]` struct has at most one field with bytes. It has the
size, the alignment and the calling convention of that field, for every type the
field may have, so `layout_size<W<T>>()` is `layout_size<T>()` for a type
parameter `T` too. With no such field it has no bytes. A struct with two fields
whose types mention a parameter is refused, since both may have bytes.

```
#[repr(transparent)]
struct Even { n: u32, h: @(n % 2 === 0) }      // stored and passed as a u32
```

r[layout.wrap]
A borrow of a value is a borrow of a struct around it, when the struct is
`#[repr(transparent)]`. For such a struct `W` with a field `f` of type `T` that has
bytes, or whose type mentions a parameter, the compiler gives three associated
functions. They can be named where every field of `W` is visible, so wherever
`W { f: t, .. }` may be written:

```
fn wrap(t: &T) -> (w: &W)            needs(..) gives(@(snap!(w).f === snap!(t)))
fn wrap_mut(t: &mut T) -> (w: &mut W)
    needs(..) gives(@(snap!(w).f === snap!(t)), @(snap!(final!(t)) === snap!(final!(w)).f))
logic fn wraps() -> Wraps<W, T>
```

`T` is any type, also `[U]` or `str` where the field has that type. A struct may have
a last field of such a type only if it is `#[repr(transparent)]`; it is then itself
unsized, and is used behind a borrow only. The other fields of `W` have no bytes. For
each that is a proof, `needs` has its proposition, with `t` for `f`. A field of type `()` is
made. A `W` with any other field has none of the three: no permission, token or other
logical value is ever made here, though its type has no bytes. Nor has a `W` that is
`!Discard` by its declaration or implements `Drop`: its values end in a way that those of `T` do not.

Both are accessors (`fn.accessor`). A `W` can be written through `wrap_mut`, and what
is left has the field that `final!(t)` is. Its own proofs held of every value on the way.

`Wraps<W, T>` of `foundation::mem` is `Logical` and `Copy`, and only `wraps` makes one.
It says that the two types have the same bytes in memory, so that library code can
convert what holds many of them:

```
impl<W: ?Discard, T: ?Discard> Wraps<W, T> {
    logic fn holds(self, t: Snap<T>) -> Prop;            // the propositions of `W`'s proof fields
    logic fn inner(self, w: Snap<W>) -> Snap<T>;         // the field
    logic fn exact(self) -> Prop;                        // `W` has no proof field, so `holds` is always so
}

fn wrap_each<W: ?Discard, T: ?Discard>(ts: &[T], h: Wraps<W, T>) -> (ws: &[W])
    needs(@(forall |i: Nat| i < ts.len() ==> h.holds(snap!(ts)[i])));
fn peel_each<W: ?Discard, T: ?Discard>(ws: &[W], h: Wraps<W, T>) -> (ts: &[T]);
fn wrap_each_mut<W: ?Discard, T: ?Discard>(ts: &mut [T], h: Wraps<W, T>) -> (ws: &mut [W])
    needs(@(forall |i: Nat| i < ts.len() ==> h.holds(snap!(ts)[i])));
fn peel_each_mut<W: ?Discard, T: ?Discard>(ws: &mut [W], h: Wraps<W, T>) -> (ts: &mut [T])
    needs(@(h.exact()));
```

Each gives that the lengths are equal and that `h.inner` of each `W` is the `T` at the
same index, and the last two the same of the final values. One borrow is peeled by
naming the field, `&w.f`. A function that hands out a `Wraps` hands out the right to
make a `W` wherever its proofs hold, so a type whose field is private keeps it so.

```
#[repr(transparent)]
struct Meters<T> { value: T }
let m = &Meters::wrap(&d);                              // d: f64, m: &Meters<f64>
let ms = &wrap_each(&ds, Meters::wraps());              // &[f64] to &[Meters<f64>]

#[repr(transparent)]
struct NonZero { n: u32, h: @(n !== 0) }
fn some(n: &u32) -> &NonZero needs(@(n !== 0)) { NonZero::wrap(n) }     // accept
fn any(n: &u32) -> &NonZero { NonZero::wrap(n) }                        // reject: P0312
```

r[layout.repr.tag]
The integer type in an enum's `repr` is the type of its tag: one of at most 64
bits, or `usize` or `isize`. In such an enum a variant may be followed by `= n`,
for an integer literal `n` with or without a `-`, which is its tag. A variant
without one has the tag of the variant before it plus 1, and the first has 0.
Two variants with one tag, and a tag that is not a value of the integer type,
are errors (P0298), as is `= n` in a union, or in an enum whose `repr` names no
integer type.

With an integer type alone, the enum has the size, the alignment and the bytes
of its tag as that integer. With `C` and an integer type it is laid out as a
`#[repr(C)]` struct of the tag and a `#[repr(C)]` union of the payloads. The tag is
always stored: an enum of nothing and a pointer with a `repr` is not a nullable
pointer.

```
#[repr(u8)]
enum Kind { Data = 1, Ack = 4, Reset }         // tags 1, 4 and 5

#[repr(C, u8)]
enum Shape { Dot, Line(u32), Box(u16, u16) }   // tag at 0, payloads at 4, 8 bytes

#[repr(u8)]
enum Bad { Dot, Line(u32) }                    // reject: P0296, write `repr(C, u8)`
```

r[layout.repr.align]
`align(N)` makes a struct's alignment `N` where it would be less, and rounds the
size up to a multiple of the alignment. It never lowers one. `N` is written as
an argument for a const parameter of type `usize` is (`types.param.const`): a
literal, a constant, a const parameter of the struct, or an operator expression
over these. It is a power of two of at most 2^28, the largest alignment that GCC
accepts. An `N` without a const parameter that is not one is an error (P0296),
and so is an `N` that depends on the size, the alignment or an offset of the
struct itself.

A const parameter may be given any number. Where `N` then is no such power of
two, a proof sees the layout that the struct would have without the `align`, and
a program is not built when a run-time type in it has such an `N`, also where
it has only a borrow of the type or a pointer to it. While the number is not known,
the size and the alignment of the struct are not known, nor whether an enum of
nothing and a pointer in the struct has a tag.

`align` is an error on a struct none of whose fields has bytes (P0296). Where the
arguments of a generic struct leave it with size 0, the alignment is 1, as for
every such type (`types.zero-size`). There is no `packed`: every field of every
struct can be borrowed, since each is aligned.

```
#[repr(align(64))]
struct Slot { head: u64 }                                   // 64 bytes, aligned to 64

#[repr(align(ALIGN))]
struct Block<const N: usize, const ALIGN: usize> { bytes: [u8; N] }

fn small(b: &Block<4096, 16>) {}                            // aligned to 16
fn odd(b: &Block<4096, 100>) {}                             // reject: not built
```

r[layout.offset]
`offset_of!(S, f)` is the offset in bytes of the field `f` of the struct `S`, a
`usize`, which evaluates to its number in a proof. It is an error (P0329) unless
`S` has a fixed layout and `f` is a visible field with bytes. Where it depends
on the layout of a type parameter, it is computed from that layout, as the size
is. For an `S` whose size is over the limit of `mach.value.size` it is 0 in a
proof, and a program that asks for it is not built. So it is always a value of
`usize`.

r[layout.repr.common]
What every variant of a `#[repr(C)]` union has at one place can be read without
knowing the variant. `foundation::mem` declares:

```
logic fn common<U, B>(o: Nat) -> Prop;
logic fn common_bytes<U>(u: Snap<U>, o: Nat, n: Nat) -> List<Snap<u8>>;
fn common_part<U, B: TryFromBytes>(u: &U, o: usize) -> (b: &B)
    needs(@(common<U, B>(o)),
          @(o % layout_align<B>() === 0 && layout_align<B>() <= layout_align<U>()),
          @(B::valid(common_bytes<U>(snap!(u), o, layout_size<B>()))))
    gives(@(B::reads(common_bytes<U>(snap!(u), o, layout_size<B>()), snap!(b))));
```

`common<U, B>(o)` holds where `U` is a union with `#[repr(C)]` and, in each of its
variants, each of the `layout_size<B>()` bytes from `o` on lies in a field whose type
is `IntoBytes`. The field may be the payload, a field of it, or lie further inwards in
structs with a fixed layout and in arrays. Of an enum inside, only the stored tag counts,
since its payload may be another variant's, and of a union inside only what is common to all
its variants. It is computed, as a size is, where the fields are visible and the
types known, and in no other case is anything known of it. A variant with no bytes at
one of them makes it false. `common_bytes(u, o, n)` is those bytes of the variant that
`u` is. `unfold!` opens it to a `match` on `u` with `part` of the bytes of each field.

So a type can store its own tag inside its largest variant, and state in a proof field
what the tag says:

```
#[repr(C)] #[derive(Copy)] struct Far { p: Ptr<u8>, len: usize, rest: [u8; 8] }
#[repr(C)] union Text { Near([u8; 24]), Far(Far) }      // 64-bit target
fn last(t: &Text) -> u8 { common_part<Text, u8>(t, 23) }         // accept
fn first(t: &Text) -> u8 { common_part<Text, u8>(t, 0) }         // reject: in `Far` it is of a pointer
```

A place that holds a pointer in some variants and a number in others is read as a number:

```
fn common_word<U>(u: &U, o: usize) -> (n: usize)
    needs(@(word_at<U>(o))) gives(@(n === word_of<U>(snap!(u), o)));
```

`word_at<U>(o)` is computed as `common` is. It holds where `o` is a multiple of a pointer's
alignment, that alignment is at most `U`'s, and in each variant the bytes of a `usize` at `o`
either are data as above, or are one field of type `Ptr<T>` or `Option<Ptr<T>>`. `word_of` is
the `usize` with these bytes, or the pointer's `addr()`, and 0 for `None`. The pointer itself is
had by a `match` on the union, with a proof of the variant. So a value can be a float or a
pointer in one word, and the word says which:

```
#[repr(C)] union Word { Num(u64), Obj(Ptr<Object>) }                 // 64-bit target
struct Value { w: Word, h: @(match w { Word::Obj(_) => word_of<Word>(w, 0) < pow2(48),
                                       Word::Num(n) => pow2(48) <= n }) }
```

## Values and bytes

r[bytes.class]
Three classes say how a type's values relate to its bytes in memory. They are
declared in `foundation::mem` and have the names of Rust's `zerocopy`:

| Class | Promise |
|---|---|
| `IntoBytes` | every byte of every value is data |
| `TryFromBytes` | it is known which runs of bytes are a value |
| `FromBytes` | every run of bytes as long as the type is a value; it includes `TryFromBytes` |

The integers, `f32`, `f64` and `()` have all three. `bool` and `char` have `IntoBytes`
and `TryFromBytes`. `[T; N]` and `[T]` have those that `T` has, and `str` has
`IntoBytes` and `TryFromBytes`. No other type has one unless its declaration derives it.
A type of vectors that a later rule adds, such as four `f32` in one register, has all
three.

`Self` of the three classes may be `[T]`, `str` or an unsized struct (`layout.wrap`). So may a
type argument for a parameter that has one of the three as a bound, for the parameter of
`fits`, `value_size`, `layout_align` and `layout_fits`, and for both parameters of `Wraps`. This is one more exception to `types.static`, beside `Merged` (`perm.merged`). A
function that takes or gives such a parameter by value is called with sized types only (P0263).

r[bytes.class.derive]
The three are derived by the compiler, as `Copy` is (`types.class.derive.compiler`),
and not through a shape, so `gen.derive.shape.no-mut` does not concern them:
an implementation that a program writes is an error (P0223), and the derive is an
error (P0297) unless

- the type is a struct or an enum with a fixed layout, or a struct with `align(N)`
  alone and at most one field with bytes, which is then at offset 0;
- every field has the class, also one with no bytes. For a field whose type
  mentions a type parameter, this follows from the parameter's bounds, as it
  must for `Copy`;
- the fields of every variant's payload count as an enum's fields here;
- there is no logical field but proofs of a struct, so no permission, and no `Phantom`
  one but `()`; the type is not `!Discard`, and it does not implement `Drop`;
- for `TryFromBytes`, each proof field has a run-time test, `#[check(c)]`;
- for `FromBytes`, it is a struct with no proof;
- for `IntoBytes`, it is not an enum with a payload, and there is no byte
  between or after the fields that belongs to none of them. Where the type of a
  field, or an `align`, mentions a type parameter or a const parameter, this must
  hold for every argument: the struct has no `align`, and all its fields with
  bytes have one and the same type.

`FromBytes` gives `TryFromBytes` too, and a declaration may name both.

In `#[check(c)]` before a proof field `h: @(P)`, `c` is an expression of type `bool` over
the fields with bytes, in which each is a shared place. It needs no permission. The
derive proves `c <==> P` for all values of the fields, as a hole does with what `c`
gives, and is an error (P0297) where it can't. `#[check(..)]` anywhere else is an error
(P0297). A proof does not count as a field that must have the class. So a type that keeps
a fact about its fields can come out of bytes, and the fact is proved or tested each time:

```
#[repr(C)]
#[derive(Copy, TryFromBytes, IntoBytes)]
struct Span { lo: u32, hi: u32, #[check(lo <= hi)] h: @(lo <= hi) }     // accept

#[repr(C)]
#[derive(TryFromBytes)]
struct Wrong { lo: u32, hi: u32, #[check(lo < hi)] h: @(lo <= hi) }     // reject: 3 and 3
```

A union has none of the classes, since its tag is logical. Nor has a pointer or a
function pointer, or a type that holds one: an integer never becomes a pointer
(`types.ptr`), nor a pointer an integer.

A derive is part of the type's interface. It lets code that cannot see the
type's fields make a value of it. That is why a field with no bytes counts: if
`pub struct Token { seal: () }` is made only by the functions of its module, a
type that holds one is not made from bytes. A proof field needs no such care, since what it
says is true of every value that is made. A logical parameter that no field
mentions is not checked: whoever derives `FromBytes` for
`struct Tag<k: Lifetime> { id: u32 }` lets every module make a `Tag<k>` for any
`k`.

```
#[repr(C)]
#[derive(Copy, FromBytes, IntoBytes)]
struct Header { kind: [u8; 2], len: [u8; 2], id: u32 }   // accept

#[repr(C)]
#[derive(IntoBytes)]
struct Gap { a: u8, b: u32 }                             // reject: 3 bytes after `a`

#[derive(FromBytes)]
struct Free { a: u8 }                                    // reject: no `repr`

#[repr(C, align(64))]
#[derive(IntoBytes)]
struct Line<T: IntoBytes> { a: T }                       // reject: `Line<u8>` would have 63 bytes after `a`
```

r[bytes.value]
Each class has logical members, which are fixed by the type:

```
trait IntoBytes {
    logic fn bytes(x: Snap<Self>) -> List<Snap<u8>>;                // the first byte first
}
trait TryFromBytes {
    logic fn valid(b: List<Snap<u8>>) -> Prop;                      // `b` is a value
    logic fn reads(b: List<Snap<u8>>, x: Snap<Self>) -> Prop;       // `b` is the value `x`
}
trait FromBytes: TryFromBytes {
    logic fn any(b: List<Snap<u8>>, n: @(fits<Self>(len(b)))) -> @(Self::valid(b));
}
logic fn fits<T>(n: Nat) -> Prop;                 // some value of `T` has `n` bytes
logic fn value_size<T>(x: Snap<T>) -> Nat;        // the number of bytes of `x`
```

| Type `T` | `fits<T>(n)` | `value_size<T>(x)` |
|---|---|---|
| a sized type | `n === layout_size<T>()` | `layout_size<T>()` |
| `[U]`, for a `U` with bytes | `n % layout_size<U>() === 0` | `len(x) * layout_size<U>()` |
| `[U]`, for a `U` with none | `n === 0` | 0 |
| `str` | always | the length of `x` |
| an unsized struct (`layout.wrap`) | as for its unsized field | as for that field |

The two are functions of `foundation::mem`. They are evaluated to what the table says
as soon as it is known which row holds, as `layout_size` is evaluated for a known type
(`mach.value.size`). `layout_align<[U]>()` is that of `U`, and `layout_align<str>()` is 1.

`valid(b)` and `reads(b, x)` hold only if `fits<T>(len(b))` does, and then:

| Type | `valid(b)` | `reads(b, x)` |
|---|---|---|
| an integer | always | `b` is `bytes(x)`: the bytes from which `from_ne_bytes` gives `x` (`ops.int.bytes`) |
| `f32`, `f64` | always | `b` is `bytes(x)`: the bytes of the integer `x.to_bits()` |
| `bool` | `b` is the byte 0 or 1 | that byte is 1 where `x` is `true` and 0 where it is `false` |
| `char` | `b` is the bytes of a `u32` that is a Unicode scalar value | that number is `x`'s |
| `()` | always | always |
| `[T; N]`, `[T]` | the bytes of each element are valid | each element of `x` is read from its bytes, and there are no others |
| `str` | `utf8` holds of `b` (`text.str.valid`) | `b` is `bytes(x)`: the bytes of the text |
| a struct | the bytes of each field, at its offset, are valid, and the proposition of each proof field holds of the values that they are read as | each field of `x` with bytes is read from its bytes |
| an enum | its first bytes are a variant's tag, and the bytes of that variant's payload are valid | `x` is that variant, and its payload is read from its bytes |

Bytes that belong to no field may be anything. A variant's payload is read as a
struct of its fields.

`bytes(x)` is, for an integer, the list of the bytes that `to_ne_bytes` gives;
for a float, that of its bits; for a `bool`, the byte 0 or 1; for a `char`, that
of its number as a `u32`; for an enum, that of its tag as the integer type of
its `repr`; for text, its bytes; and for an array, a slice or a struct, those of its
elements or fields, one after another. With `TryFromBytes` it is the one list from which `x` is read.

A type whose own size is over the limit of `mach.value.size` has a layout with
no bytes in a proof. For it `bytes(x)` is the empty list, and `valid(b)` and
`reads(b, x)` say only that `b` is empty. The same holds for a variant's payload
whose size as a struct is over it. No program has a place of such a type.

`part(b, i, n)` of `foundation::mem` is the `n` entries of `b` from entry `i`.
The table above is written with it: the bytes of a field at offset `o` are
`part(b, o, layout_size<T>())`, those of element `i` of an array are
`part(b, i * layout_size<T>(), layout_size<T>())`.

`unfold!` opens `bytes`, `valid` and `reads` to what the table says, in terms of
the members of the parts, wherever the fields of the type are visible, and so
everywhere for a type that has none. A hole and `compute` do not open them. The
laws are functions of `foundation::mem`:

```
logic fn bytes_len<T: IntoBytes>(x: Snap<T>) -> @(len(T::bytes(x)) === value_size<T>(x));
logic fn reads_bytes<T: IntoBytes + TryFromBytes>(x: Snap<T>) -> @(T::reads(T::bytes(x), x));
logic fn bytes_read<T: IntoBytes + TryFromBytes>(b: List<Snap<u8>>, x: Snap<T>, r: @(T::reads(b, x)))
    -> @(T::bytes(x) === b);
logic fn reads_valid<T: TryFromBytes>(b: List<Snap<u8>>, x: Snap<T>, r: @(T::reads(b, x))) -> @(T::valid(b));
logic fn reads_one<T: TryFromBytes>(b: List<Snap<u8>>, x: Snap<T>, y: Snap<T>,
    p: @(T::reads(b, x)), q: @(T::reads(b, y)), f: @(layout_fits<T>())) -> @(x === y);
logic fn array_part<T: IntoBytes, const N: usize>(x: Snap<[T; N]>, i: Nat, h: @(i < N), f: @(layout_fits<[T; N]>()))
    -> @(part(<[T; N] as IntoBytes>::bytes(x), i * layout_size<T>(), layout_size<T>()) === T::bytes(x[i]));
logic fn slice_part<T: IntoBytes>(x: Snap<[T]>, i: Nat, h: @(i < len(x)))
    -> @(part(<[T] as IntoBytes>::bytes(x), i * layout_size<T>(), layout_size<T>()) === T::bytes(x[i]));
logic fn there_and_back<A: IntoBytes + TryFromBytes, B: IntoBytes + TryFromBytes>(x: Snap<A>, y: Snap<B>, z: Snap<A>,
    r: @(B::reads(A::bytes(x), y)), q: @(A::reads(B::bytes(y), z)), f: @(layout_fits<A>())) -> @(z === x);
```

A struct `S` that derives `TryFromBytes` also has the law that its parts make it, an
associated logic fn visible where all its fields are. It has a parameter for the bytes of
each field with bytes, in their order, and for each proof field:

```
// for `struct Msg { kind: Kind, urgent: bool, len: u16, id: u32 }`
logic fn Msg::valid_parts(b: List<Snap<u8>>, n: @(len(b) === layout_size<Msg>()),
    kind: @(Kind::valid(part(b, 0, 1))), urgent: @(bool::valid(part(b, 1, 1))),
    len: @(u16::valid(part(b, 2, 2))), id: @(u32::valid(part(b, 4, 4)))) -> @(Msg::valid(b));
```

A proof field `h: @(P)` has a parameter that is a function from the values of the fields and
the proofs that each is read from its bytes to a proof of `P`.

`layout_fits<T>()` is the proposition that the size of `T`, of every type that
is a part of it, and of every variant's payload in it, taken as a struct, is
within the limit of `mach.value.size`. For `[U]` it says so of `U`, and that `U` has
bytes: else the bytes do not say how many elements there are. It is computed as the size is, so it is
known for a type without parameters, and generic code that needs it asks for it.
Without it two values of a type over the limit, which both have no bytes, would
be equal.

Each integer type also has a law that says which number its bytes are, with the
sum of `ops.int.bytes` for the target's byte order. For `u32` and a little-endian
target:

```
logic fn u32::sum_of_bytes(b: Snap<[u8; 4]>, x: Snap<u32>, r: @(u32::reads(<[u8; 4] as IntoBytes>::bytes(b), x)))
    -> @(u32::model(x) === u8::model(b[0]) + 256 * u8::model(b[1])
                           + 65536 * u8::model(b[2]) + 16777216 * u8::model(b[3]));
```

These are facts about snapshots, which keep every bit of a float, and not
about models, in which two NaNs are the same.

r[bytes.order]
A proof knows the target's byte order, as it knows the pointer width
(`types.target.proofs`). That the bytes `[1, 0, 0, 0]` are the `u32` 1 is
provable in a build for a little-endian target, and not in one for a big-endian
target. A proof or cached artifact that used it is reused only for targets with
the same order. A hole opens no definition, so the proof names the law:

```
let b = [1u8, 0u8, 0u8, 0u8];
let n: u32 = b.transmute();
let sum = u32::sum_of_bytes(snap!(b), snap!(n), _);     // n is b[0] + 256 * b[1] + ..
prove!(n === 1);                                        // accept on x86-64, reject on s390x
```

## Transmute

r[transmute.value]
`transmute` gives the value that has the bytes of its receiver. It is a method of
`IntoBytes`, as are `try_transmute`, `view` and `view_mut`. Every type with the class
has the same four, since no implementation of it is written (`bytes.class.derive`).
An inherent method of the same name still comes first (`mod.method.clash`):

```
trait IntoBytes {
    fn transmute<B: TryFromBytes>(self) -> (b: B)
        needs(@(layout_size<Self>() === layout_size<B>()),
              @(B::valid(Self::bytes(snap!(self)))))
        gives(@(B::reads(Self::bytes(snap!(self)), snap!(b))));
}
```

It consumes the receiver and runs no destructor, and neither type has one. It
copies bytes at most. The target `B` is written at the call, or comes from its
context, as for any generic function (`fn.contract.determined`, as amended
below). Where the sizes are known and differ, the error gives both and names the
target.

```
let x: f32 = 1u32.transmute();               // the f32 with these bits, 1.4e-45
let x = 1u32.transmute<f32>();               // the same
let b = 2u8.transmute<bool>();               // reject: P0312
let y: u64 = [0u8; 4].transmute();           // reject: 4 bytes and 8 bytes
let z = 1u32.transmute();                    // reject: P0201, nothing says which type
if n.transmute() == 1 { .. }                 // an i32, as for any unsuffixed literal (`types.primitive`)
```

For generic code, `foundation::mem` has the equations between sizes that do not
follow by computing: `[T; N]` is `N` times as large as `T` where
`layout_fits<[T; N]>()`, and `[T; N]` and `[U; N]` have one size where `T` and
`U` have one size and one alignment.

r[transmute.try]
`try_transmute` tests at run time whether the bytes are a value, and gives the
argument back when they are not:

```
fn try_transmute<B: TryFromBytes>(self) -> (r: Result<B, Self>)
    needs(@(layout_size<Self>() === layout_size<B>()))
    gives(@(match snap!(r) {
        Ok(b) => B::reads(Self::bytes(snap!(self)), b),
        Err(e) => e === snap!(self) && !B::valid(Self::bytes(snap!(self))),
    }));
```

r[transmute.proof]
`logic.hole.laws` gains two steps, which apply only to a goal of the form
`B::valid(A::bytes(x))`, or of `valid` with a part of these bytes:

1. Where there is evidence that `A` is `IntoBytes` and `B` is `FromBytes`, it
   holds when `fits<B>(value_size<A>(x))` does, by `A`'s `bytes_len` and `B::any`. For
   sized types that is `layout_size<A>() === layout_size<B>()`. The same step proves
   `B::valid(part(A::bytes(x), i, n))` where `i + n <= value_size<A>(x) && fits<B>(n)`
   holds.
2. Where `B` is `bool`, `char` or an enum whose `repr` is an integer type alone,
   and `A` is `u8` for `bool`, `u32` for `char` and that integer type for an
   enum, it holds when the condition on the number `n` of `x` does. `n` is the
   model of `x`, so for a goal about `snap!(m)` it is `m`. The condition is
   `n < 2` for `bool` and `n < 0xD800 || 0xE000 <= n && n < 0x110000` for
   `char`. For an enum it is one part for each run of tags without a gap, joined
   by `||`: `n === t` for a run of one, and `lo <= n && n <= hi` for a longer
   one, without a bound that every value of the integer type meets. From 0 to
   `k - 1` of an unsigned type it is written `n < k`. Where every value of the
   type is a tag, the goal holds with no condition.

Evidence is an implementation or a bound in scope, as for the other steps of
`logic.hole.laws`. The goal has `A::bytes(x)` as written, so neither step
opens a definition. Each leaves one goal, which is proved once, as any other. The
condition of step 2 and its proof belong to the type, like `valid` itself. A goal
that neither step fits is proved with the laws of `bytes.value`.

```
#[repr(u8)] enum Kind { Data = 1, Ack = 4, Reset }                    // n === 1 || 4 <= n && n <= 5
#[repr(u8)] enum Color { Red, Green, Blue }                           // n < 3

fn bits(n: u32) -> f32 { n.transmute() }                              // accept: step 1
fn each<B: FromBytes>(p: [u8; 8]) -> B
    needs(@(layout_size<B>() === 8)) { p.transmute() }                // accept: step 1, by the bound
fn flag(n: u8) -> bool needs(@(n < 2)) { n.transmute() }              // accept: step 2
fn wrong(n: u8) -> bool needs(@(n < 3)) { n.transmute() }             // reject: P0312
```

r[transmute.view]
A borrow of an `A` can be used as a borrow of a `B`, without a copy. `Self` is `A`, and
each of the two is a sized type, a slice or `str`:

```
fn view<B: TryFromBytes>(&self) -> (b: &B)
    needs(@(fits<B>(value_size<Self>(snap!(self)))),
          @(layout_align<B>() <= layout_align<Self>()),
          @(B::valid(Self::bytes(snap!(self)))))
    gives(@(value_size<B>(snap!(b)) === value_size<Self>(snap!(self))),
          @(B::reads(Self::bytes(snap!(self)), snap!(b))));
```

It is an accessor (`fn.accessor`): the viewed place stays borrowed while `b` is
in use. In the machine model `b` is a part of that place, as a field is. An access through
`b` or a part of `b` is an access to exactly the bytes of that part, for races
(`mach.race`), for other borrows and for the compiled program: two halves of a view may be
written by two threads. A read gives the value of the bytes read, and after a write the place
holds the `A` that has the new bytes. So memory keeps its record of an `A` (`mach.model`), and nothing
about the permission to the place changes. The alignment is compared between the
types, since no proof speaks of the address of a borrow (`mem.no-local-ptr`). A
buffer that is viewed as aligned data says so in its type, with `align(N)`.

The elements of a slice may be split or joined, since only the number of bytes counts:

```
let raw = &h.view<[u8]>();                    // the 8 bytes of a `Header`
let px = &raw.view<[Rgb]>();                  // needs `raw.len() % 3 === 0`
let h = &s.view<Header>();                    // s: &[u32], needs `s.len() * 4 === 8`
let on = &raw.view<[bool]>();                 // needs a proof that each byte is 0 or 1
let t = &raw.view<str>();                     // needs a proof that the bytes are UTF-8
```

The viewed elements are in memory, which has no more bytes than a `usize` can count,
so the length of `b` is a `usize` too.

r[transmute.view.mut]
A view for writing needs any bytes to be a value of `A`, and every byte
of both types to be data, since what is written through `b` is read back as an `A`. The
bytes there at the start must be a `B`, as for `view`:

```
fn view_mut<B: IntoBytes + TryFromBytes>(&mut self) -> (b: &mut B)
    where Self: FromBytes
    needs(@(fits<B>(value_size<Self>(snap!(self)))),
          @(layout_align<B>() <= layout_align<Self>()),
          @(B::valid(Self::bytes(snap!(self)))))
    gives(@(value_size<B>(snap!(b)) === value_size<Self>(snap!(self))),
          @(B::reads(Self::bytes(snap!(self)), snap!(b))),
          @(Self::reads(B::bytes(snap!(final!(b))), snap!(final!(self)))));
```

r[transmute.view.part]
The front or the back of a run of bytes is viewed, and the rest is a slice again. These
are methods of `[u8]`:

```
fn view_prefix<B: TryFromBytes>(&self) -> (b: &B, rest: &[u8])
    needs(@(layout_size<B>() <= self.len()), @(layout_align<B>() === 1),
          @(B::valid(part(<[u8]>::bytes(snap!(self)), 0, layout_size<B>()))));
fn view_suffix<B: TryFromBytes>(&self) -> (rest: &[u8], b: &B)  needs(..);
```

with `view_prefix_mut` and `view_suffix_mut`, which ask of `B` what `view_mut` does. Each
is `split_at` and then `view`, and gives what these two give. `B` is sized. A type with a larger alignment is viewed by `transmute.view.try`, or read
by `transmute.read`.

r[transmute.view.try]
A run of bytes from a file or a device has the type `[u8]`, whose alignment is 1
whatever its address is. These test the length, the address and the bytes at run time.
They are methods of `Ref<k, A>` and `RefMut<k, A>` for an `A: IntoBytes`, which may be a
slice:

```
fn try_view<B: TryFromBytes>(self) -> (r: Option<Ref<k, B>>)
    needs(&Alive<k>)
    gives(@(match r { Some(b) => reads_model<A, B>(self, b), None => 0 === 0 }));
fn try_view<B: IntoBytes + TryFromBytes>(self) -> (r: Result<RefMut<k, B>, Self>)     // of `RefMut`, `A: FromBytes`
    needs(&Alive<k>);
```

They take and give a `Ref`, since an `Option` holds no borrow
(`values.second-class`). A `Ref` keeps the model of its place and not the
snapshot. So `reads_model<A, B>(a, b)` is the proposition that some `x: Snap<A>` with the
model `a` and some `y: Snap<B>` with the model `b` have `B::reads(A::bytes(x), y)`, and which
bits a NaN has is not known. A `None` proves nothing, since a proof does not
know the address.

`try_view_prefix` and `try_view_suffix`, for an `A` that is `[u8]` and a sized `B`, test
the bytes at that end alone and give the rest too, in an `Option` of a pair, or for a `RefMut`
in a `Result` that gives the argument back. They are `try_view` of a part of the reference
(`life.rules`). For a run of elements that starts somewhere, the part is taken first:

```
let (h, rest) = bytes.try_view_prefix<Header>()?;                     // a header and what follows
let table = project_range(bytes, at, at + n)?.try_view<[u32]>()?;     // an aligned run of numbers
```

`align_to` cuts a slice where the alignment of `B` allows it. It never fails, and the
middle may be empty:

```
fn align_to<B: FromBytes>(self) -> (front: Ref<k, [A]>, mid: Ref<k, [B]>, back: Ref<k, [A]>)     // of `Ref<k, [A]>`
    needs(&Alive<k>)
    gives(@(cut_model<A, B>(self, front, mid, back)));
```

`cut_model` says that `front`, some `[A]` that `mid` is read from as in `reads_model`, and
`back` are, one after another, `self`. `RefMut` has the same, for an `A` and a `B` with all three
classes. For a type of size 0 the middle is empty.

r[transmute.read]
A value is read out of bytes that may lie at any address, by a copy:

```
fn read_as<B: TryFromBytes>(&self) -> (b: B)
    needs(@(fits<B>(value_size<Self>(snap!(self)))), @(B::valid(Self::bytes(snap!(self)))))
    gives(@(B::reads(Self::bytes(snap!(self)), snap!(b))));
fn try_read_as<B: TryFromBytes>(&self) -> (r: Option<B>)
    gives(@(match snap!(r) {
        Some(b) => B::reads(Self::bytes(snap!(self)), b),
        None => !B::valid(Self::bytes(snap!(self))),
    }));
```

Both are methods of `IntoBytes`. Nothing is asked of the alignment. `Self` is not consumed,
and need not be `Copy`: whoever can name `B` can make one from the same bytes. Bytes are
written with `view<[u8]>` and the copy of a slice, which has no alignment to ask for either.

```
let id: u32 = p[4..8].read_as();                                     // 4 bytes at any address
out[at..at + 8].copy_from_slice(&h.view<[u8]>());                    // out: &mut [u8]
```

r[transmute.zeroed]
`zeroed` gives the value whose bytes are all 0, for a type that says it has one:

```
trait Zeroable {
    logic fn zero() -> Snap<Self>;
}
fn zeroed<T: Zeroable>() -> (x: T) gives(@(snap!(x) === T::zero()));
logic fn zeros(n: Nat) -> List<Snap<u8>>;                            // `n` bytes, each 0
logic fn zero_reads<T: Zeroable + TryFromBytes>() -> @(T::reads(zeros(layout_size<T>()), T::zero()));
```

`Zeroable` of `foundation::mem` is a class like those of `bytes.class`. The integers and floats
have it with 0, `bool` with `false`, `char` with the character 0, `()`, and `Option<Ptr<T>>` and
an `Option` of a function pointer with `None`. `[T; N]` has it where `T` has. Any other type derives
it. The derive is an error (P0297) unless the type is

- a struct each of whose fields has the class or is a proof, or an enum with an integer in its
  `repr` that has a variant of tag 0, for whose payload the same holds;
- not `!Discard`, without `Drop`, and without another logical field.

`T::zero()` has the zero of each field, or that variant. The derive proves the proposition of each
proof field for these values, as a hole does. The struct needs no `repr`, since a field is 0
wherever it lies, and padding may be anything. The C struct of an operating system call is made
this way, pointers included:

```
#[repr(C)]
#[derive(Copy, Zeroable)]
struct Message { name: Option<Ptr<u8>>, len: u32, flags: u32 }
let m: Message = zeroed();                                           // m.name is None
```

`unfold!` opens `zero` where the fields are visible. A union is written with its variant, as in
`U::A(zeroed())`.

## Conversions of any type

These convert types that need not have a class of `bytes.class`, because no value is made
from its bytes: each value stays what it is, at its own type.

r[array.regroup]
Arrays have no bytes between their elements, so the elements of an array of arrays are
those of one array. `T` is any type, also one that is linear or holds a pointer:

```
impl<T: ?Discard, const N: usize, const M: usize> [[T; N]; M] {
    fn flatten<const K: usize>(self) -> (a: [T; K])
        needs(@(M * N === K))
        gives(@(forall |i: Nat, j: Nat| i < M && j < N ==> snap!(a)[i * N + j] === snap!(self)[i][j]));
}
impl<T: ?Discard, const K: usize> [T; K] {
    fn group<const N: usize, const M: usize>(self) -> (a: [[T; N]; M])
        needs(@(M * N === K))
        gives(@(forall |i: Nat, j: Nat| i < M && j < N ==> snap!(a)[i][j] === snap!(self)[i * N + j]));
}
impl<T: ?Discard, const N: usize> [[T; N]] {
    fn as_flattened(&self) -> (s: &[T])
        needs(@(0 < layout_size<T>() || self.len() * N <= usize::MAX))
        gives(@(s.len() === self.len() * N), ..);
}
impl<T: ?Discard> [T] {
    fn as_chunks<const N: usize>(&self) -> (c: &[[T; N]], rest: &[T])
        needs(@(0 < N))
        gives(@(c.len() === self.len() / N), @(rest.len() === self.len() % N), ..);
}
```

`..` stands for the equation of the elements, as `flatten` has it, and in `as_chunks` for
that of the rest too. The `needs` of `as_flattened` is known of a `T` with bytes: only
elements without any can be more than a `usize` counts. `as_rchunks` leaves the rest at the front. The last three have `_mut` forms, which also
say the same of the final values. A borrowed array is regrouped as the slice of its elements,
with `as_array` (`types.slice.array-loan`) for a length that is known. In the core each is a
projection of a place, as that loan is, so an element keeps its place and its loans.

```
let flat: [Name; 6] = grid.flatten();                 // from [[Name; 3]; 2]
let (c, rest) = &s.as_chunks<16>();                   // c: &[[T; 16]]
let bad: [Name; 5] = grid.flatten();                  // reject: 2 * 3 is not 5
```

r[types.same]
Generic code can ask whether two types are one, and use a value at the other name:

```
fn same_type<T: ?Discard + Typed, U: ?Discard + Typed>() -> (b: bool)
    gives(@(b <==> typeid<T>() === typeid<U>()));
fn cast<T: ?Discard + Typed, U: ?Discard + Typed>(x: T) -> (y: U)
    needs(h: @(typeid<T>() === typeid<U>()))
    gives(@(snap!(y) === cast_snap<T, U>(snap!(x), h)));
logic fn cast_snap<T: ?Discard + Typed, U: ?Discard + Typed>(x: Snap<T>, h: @(typeid<T>() === typeid<U>())) -> Snap<U>;
logic fn cast_snap_same<T: ?Discard + Typed>(x: Snap<T>, h: @(typeid<T>() === typeid<T>())) -> @(cast_snap<T, T>(x, h) === x);
```

They are functions of `foundation::marker`. `cast_ref` and `cast_mut` are accessors that do
the same with a borrow. Two types have one `typeid` only if they are one type, const arguments
and the lengths of arrays included: `[u8; 4]` and `[u8; 8]` have different ones. `same_type` is a constant once the types are known, so the branch not
taken is not in the program. A type with a logical index is not `Typed`, so a lifetime is
never changed this way.

```
fn sum<T: Typed + Copy>(xs: &[T]) -> f32 {
    if same_type<T, f32>() { fast(&cast_each<T, f32>(&xs)) } else { slow(&xs) }
}
```

`cast_each` is `cast_ref` for a slice, and `cast_each_mut` its exclusive form.

r[ptr.tag]
A pointer to aligned memory has low bits that are 0. `Tagged<T, ALIGN>` of `foundation::mem`
keeps a number in them. It has the size and the alignment of a pointer, is `Copy`, and grants
nothing, as `Ptr<T>` does:

```
impl<T: ?Discard, const ALIGN: usize> Tagged<T, ALIGN> {
    fn new(p: Option<Ptr<T>>, tag: usize) -> (t: Self)
        needs(@(is_pow2(ALIGN)), @(p.addr() % ALIGN === 0), @(tag < ALIGN))
        gives(@(t.ptr() === p), @(t.tag() === tag));
    logic fn ptr(self) -> Option<Ptr<T>>;
    logic fn tag(self) -> usize;
    fn get(self) -> (p: Option<Ptr<T>>, n: usize)
        gives(@(p === self.ptr()), @(n === self.tag()), @(n < ALIGN));
}
```

`addr` is that of `mem.addr`, which is 0 for `None`. A `Grants<T, a, n, f>` gives
`p.addr() % layout_align<T>() === 0` for its pointer (`Grants::aligned`). `ptr` gives back the
pointer that went in, with its provenance, so what the pointer may be used for does not
change. An atomic step (`mach.atomic`) may be on a `Tagged`, as on a `Ptr<T>`.

It is `Send` where `Ptr<T>` is.

`TaggedHigh<T, BITS>` keeps the number in the high bits instead. It has the same functions,
where `new` needs `BITS <= usize::BITS`, `p.addr() < pow2(BITS)` and `tag < pow2(usize::BITS - BITS)`.
No rule says how many bits an address has, so a program tests that with `Ptr::address`, and has
another way for a target where the test fails.

`Ptr::address(self) -> (n: usize)` gives `n === self.addr()` at run time, for a hash or a
comparison. No function makes a pointer from a number (`types.ptr`).

r[mem.recast]
Memory that a program owns changes its type together with what is in it, in place. These
are functions of `std::heap`. `recast` takes all the cells that a run of bytes was cut into
(`Bytes::into_grants`), with the `Spent` that remembers how, so that the run can be given
back afterwards. The first `k` cells are full, as in a `Vec`:

```
fn recast<A: IntoBytes, B: TryFromBytes, a: Loc, z: Nat, n: Nat>(
    p: Ptr<A>, g: Grants<A, a, n, FULL>, rest: Spent<a, z>, k: Nat, m: Nat, j: Nat,
) -> (q: Ptr<B>, h: Grants<B, a, m, FULL>, next: Spent<a, z>)
    needs(@(p.loc() === a), @(rest.size() === layout_size<A>() && rest.count() === n),
          @(0 < layout_size<A>() && 0 < layout_size<B>()),
          @(n * layout_size<A>() === m * layout_size<B>()), @(k * layout_size<A>() === j * layout_size<B>()),
          @(layout_align<B>() <= rest.align()),
          @(filled(g.slots(), k)), @(<[B]>::valid(<[A]>::bytes(values(g.slots(), k)))))
    gives(@(q.loc() === a), @(filled(h.slots(), j)),
          @(<[B]>::reads(<[A]>::bytes(values(g.slots(), k)), values(h.slots(), j))),
          @(next.size() === layout_size<B>() && next.count() === m),
          @(next.align() === rest.align() && next.block_align() === rest.block_align()));
fn wrap_cells<W: ?Discard, T: ?Discard, a: Loc, n: Nat>(p: Ptr<T>, g: Grants<T, a, n, FULL>, h: Wraps<W, T>)
    -> (q: Ptr<W>, g2: Grants<W, a, n, FULL>)
    needs(@(p.loc() === a), @(forall |i: Nat| i < n ==> slot_holds(h, g.slots()[i])))
    gives(@(q.loc() === a), @(forall |i: Nat| i < n ==> slot_inner(h, g2.slots()[i]) === g.slots()[i]));
fn peel_cells(..);                                                    // the other way, with no proof to give
```

`filled(s, k)` says that `k` is at most the number of cells and that exactly the first `k` are
full, and `values(s, k)` is what they hold, as a `Snap` of a slice. `slot_holds` is `h.holds` of the value of
a full cell, and holds of an empty one. `slot_inner` has `h.inner` of that value, and leaves an
empty cell empty. The size, the alignment and the number of cells stay for `wrap_cells`, so it
needs no `Spent`, and may be used on a part of a run. The whole permission is asked for, since a
cell has one type for all who may read it: what is shared is viewed (`transmute.view`), not
recast. Each is a step of the machine that no instruction stands for: it has the effect of a
`take` of every full cell, `transmute` of the values and an `init` of the new cells. Std's owners are built on them, as any other container can be:

| Function | Asks for |
|---|---|
| `Box<A, L>::recast<B>(self) -> Box<B, L>` | one size, one alignment, valid bytes |
| `Vec<A, L>::recast<B>(self) -> Result<Vec<B, L>, Self>` | one alignment, `fits<[B]>` of the bytes of the elements, valid bytes. `Err` gives the argument back, where the size of `B` does not divide that of the whole buffer |
| `Box::wrap_all(self, h)`, `Vec::wrap_all(self, h)`, and `peel_all` | what `h.holds` says of the elements |

The alignments are equal there, and not only enough, because the allocator is told on release
what it was told before.

## Amended rules

`fn.contract.determined` becomes:

> The type of every entry of a `needs` or `gives` block follows from the call's
> generic arguments. The permissions and proofs in scope never fix one of these,
> however few would fit. A generic argument, logical or type, is what the call
> writes, or what an entry passed with `#` shows, if it occurs in that entry's type
> outside any associated type and any operator. Where a call does both, or passes
> two such entries, that they agree is an obligation at the call, discharged as a
> hole, as for the indices of a passed permission (`perm.index-eq`). Where it does
> neither, the argument is inferred, by the same steps and with the same defaults
> as for a function without a contract: the types of the ordinary arguments, the
> type the result must have, a later use of the result and the bounds can each fix
> it. A name that the call gives to an outgoing entry is used like a result here.
> What is inferred may mention only names in scope at the call. A call that leaves a
> parameter of an entry's type without an argument is rejected.

`fn.contract.determined.gives`: "If its only ordinary occurrence is in the result
type, that occurrence cannot fix it from an expected type. The call fixes it
under `fn.contract.determined`" becomes "If its only ordinary occurrence is in the
result type, it is fixed as any other (`fn.contract.determined`)".

`fn.contract.find`: "by exactly its type, which the call's ordinary arguments,
generic arguments and passed entries give" becomes "by exactly its type, which the
call's generic arguments give (`fn.contract.determined`)", and gains "They are the
permissions in scope at the call, also where a later use of the result fixes an
argument".

```
fn make<k: Lifetime>() -> Ref<k, u32> needs(&Alive<k>) { .. }

fn caller<k: Lifetime>() -> Ref<k, u32> needs(&Alive<k>) { make() }    // accept: the result says k
fn dropped<k: Lifetime>() needs(&Alive<k>) { make(); }                 // reject: only the scope has a k

let r = make();
using<k> xs.lend() as x { touch<k>(r); }                               // reject: k is not in scope at `make()`
```

`types.struct`: "an ordinary struct has implementation-defined layout" gains
"unless it has a `repr` (`layout.repr`)".

`syntax.attr`: the table gains the row `#[repr(..)]`, at most one, before a struct,
an enum or a union, with the rule `layout.repr`, and the row `#[check(expr)]`, at most
one, before a proof field of a struct, with the rule `bytes.class.derive`.

`types.static`: "nowhere else is a stored value of an unsized type formed" gains "but
behind a borrow, by a `#[repr(transparent)]` struct whose last field is declared with the
type `str` or `[U]` (`layout.wrap`)", and "a type parameter of any other declaration
stands only for a sized type" gains "except those that `bytes.class` names". `types.slice`
and `text.str`: a struct of that kind is used where the slice or the text it holds may be.

`types.ptr`: "There are no casts between pointers and integers" gains "`Ptr::address` gives
a pointer's address as a number, and `Tagged` and `TaggedHigh` keep a number beside a pointer (`ptr.tag`).
Nothing makes a pointer from a number". `mach.atomic`: "A step is on an integer, a `bool`
or a `Ptr<T>`" becomes "A step is on an integer, a `bool`, a `Ptr<T>`, a `Tagged<T, N>` or a
`TaggedHigh<T, N>`". `types.class.send`: these two reach `T`, as `Ptr<T>` does.

`ops.union`: gains "What all variants have in common may be read without knowing the variant
(`layout.repr.common`)".

`syntax.data`: a variant is
`attr* name (`(` list(type) `)`)? (`=` `-`? integer)?`, and "A variant has no
`= value`" becomes "A variant's `= value` is its tag (`layout.repr.tag`)".

`types.array`: "Its layout is implementation-defined unless a supported extern
representation is specified" becomes "Element `i` is at `i` times the size of an
element, and nothing else about its layout is promised".

`builtin.syntax`: the list of forms gains `offset_of!(...)`. `const.expr`:
"`size_of` and `align_of`" becomes "`size_of`, `align_of` and `offset_of!`".

`ops.no-reinterpret` gains "except through the functions of the rules `transmute.*` and
`mem.recast`, for types that derive it (`bytes.class`), and through `layout.wrap`,
`array.regroup` and `types.same`, which leave every value what it is", and
`mem.retype`'s "initialized memory cannot be retyped" gains "but by `mem.recast`, though it
may be viewed at another type (`transmute.view`)".

`trust.base` and `mod.std.trusted`: the lists of what is trusted gain "`transmute`,
`try_transmute`, `view`, `view_mut`, `try_view`, `align_to`, `read_as`, `try_read_as` and
`zeroed`; the bytes of the scalars and of `str` (`bytes.value`), and that zeros are the value `zero()`
(`transmute.zeroed`); `wrap`, `wrap_mut` and the four
functions on a `Wraps`; `common_part` and `common_word`; `cast`, `cast_ref`, `cast_mut`, `cast_each`,
`cast_each_mut` and `same_type`; `Tagged`, `TaggedHigh` and `Ptr::address`; and `recast`, `wrap_cells` and
`peel_cells`". `array.regroup` is checked by the core, and the other functions of this chapter
are ordinary code over these.

`trust.layout`: "Ordinary user-defined types have implementation-defined layout
and no promised C ABI" gains "except as their `repr` says (`layout.repr`). A `repr`
promises a layout and not that a value may cross to C".

`mem.layout`: "They follow C's layout rules for admitted extern types" gains "and
for types with `#[repr(C)]`".

`mach.value`: "No proof sees the order or the offsets of a type's fields" gains
"unless the type has a fixed layout (`layout.repr`)", and "No other fact about a
type's bytes is available" becomes "The other facts about a type's bytes are those
of `bytes.value`".

`mach.value.size` gains "Where arithmetic is proved, the size and the alignment of a type
that are known count as their numbers, also as a factor: `n * layout_size<u16>()` is `n * 2`".
Also a struct, a union or an enum with a `repr` has the size and
alignment that its form gives (`layout.repr.c`, `layout.repr.transparent`,
`layout.repr.tag`, `layout.repr.align`). An enum of nothing and one pointer has
no tag only if the structs and tuples around the pointer have its size and
alignment, so `Option<Line>` has a tag for
`#[repr(align(64))] struct Line { p: Ptr<u32> }`.

`types.class.derive.compiler`: `IntoBytes`, `TryFromBytes`, `FromBytes` and `Zeroable` join the
classes that the compiler derives, with what `bytes.class.derive` requires.

`types.target.proofs`: "that same selected width" gains "and the target's byte order
(`bytes.order`)".

`logic.unfold.lookup` gains: "The members `bytes`, `valid` and `reads` of the
classes of `bytes.class`, which no one writes, are opened wherever the fields of
their type are visible (`bytes.value`)".

Chapter 12: the row "Seeing plain data as bytes in place; packed layouts and bit-fields;
integers of other widths" becomes "Packed layouts and bit-fields; integers of other widths".

`logic.hole.laws` (RFC 0084): "gains six rules" becomes "gains eight rules", the
last two being those of `transmute.proof`. RFC 0104's list of steps names
`logic.hole.laws` and stays as it is.
