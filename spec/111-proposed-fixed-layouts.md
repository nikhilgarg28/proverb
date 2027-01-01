# 111. Proposed: fixed layouts, valid bytes and transmute (RFC 0111)

**Every rule in this chapter is from
[RFC 0111](../design/rfcs/0111-repr-and-transmute.md), which the owner accepted on 2026-12-27. Only
`layout.repr.align` is built on main.** It builds on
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
permission, `Phantom`, and a type of size 0. Any other field
whose type mentions a type parameter or a const parameter counts as one with
bytes, whatever the arguments are.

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

Its last field may have the type `str` or `[U]`. The struct is then itself unsized, and is
used behind a borrow only.

```
#[repr(transparent)]
struct Even { n: u32, h: @(n % 2 === 0) }      // stored and passed as a u32
```

r[layout.repr.tag]
The integer type in an enum's `repr` is the type of its tag: one of at most 64
bits, or `usize` or `isize`. In such an enum a variant may be followed by `= n`,
for an integer literal `n` with or without a `-`, which is its tag. A variant
without one has the tag of the variant before it plus 1, and the first has 0.
Two variants with one tag, and a tag that is not a value of the integer type,
are errors (P0342), as is `= n` in a union, or in an enum whose `repr` names no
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
knowing the variant. The compiler gives each such union `U` a method `common`, which copies it
out. An inherent method of the same name comes first (`mod.method.clash`):

```
fn common<B: TryFromBytes>(&self, o: usize) -> (b: B)
    needs(@(common_at<U, B>(o)), @(B::valid(common_bytes<U>(snap!(self), o, layout_size<B>()))))
    gives(@(B::reads(common_bytes<U>(snap!(self), o, layout_size<B>()), snap!(b))));
logic fn common_at<U, B>(o: Nat) -> Prop;                                    // of `foundation::mem`
logic fn common_bytes<U>(u: Snap<U>, o: Nat, n: Nat) -> List<Snap<u8>>;
logic fn common_len<U, B>(u: Snap<U>, o: Nat, h: @(common_at<U, B>(o)))
    -> @(len(common_bytes<U>(u, o, layout_size<B>())) === layout_size<B>());
```

`common_at<U, B>(o)` holds where, in each of its
variants, each of the `layout_size<B>()` bytes from `o` on lies in a field whose type
is `IntoBytes`. The field may be the payload, a field of it, or lie further inwards in
structs with a fixed layout and in arrays. Of an enum inside, only the stored tag counts,
since its payload may be another variant's, and of a union inside only what is common to all
its variants. It is computed, as a size is, where the fields are visible and the
types known, and in no other case is anything known of it. A variant with no bytes at
one of them makes it false. `common_bytes(u, o, n)` is those bytes of the variant that
`u` is. `unfold!` opens it to a `match` on `u` with `part` of the bytes of each field.

Where `B` is `usize`, a variant may also have at `o` one field of type `Ptr<T>` or
`Option<Ptr<T>>`. Its bytes are then those of the `usize` that is its address, 0 for `None`.
The word is read as a pointer and its address taken (`ptr.tag`), whatever the variant is. No
other `B` reads a pointer's bytes. The pointer itself is had by a `match` on the union, with a
proof of the variant.

So a type can store its own tag inside its largest variant, or be a number or a pointer in one
word, and state in a proof field what these bytes say:

```
#[repr(C)] #[derive(Copy)] struct Far { p: Ptr<u8>, len: usize, rest: [u8; 8] }
#[repr(C)] union Text { Near([u8; 24]), Far(Far) }                   // 64-bit target
fn last(t: &Text) -> u8 { t.common(23) }                             // accept
fn first(t: &Text) -> u8 { t.common(0) }                             // reject: in `Far` it is of a pointer

#[repr(C)] union Word { Num(usize), Obj(Ptr<Object>) }
fn bits(w: &Word) -> usize { w.common(0) }                           // accept: the number, or the address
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

`Self` of the three classes may be `[T]`, `str` or an unsized struct (`layout.repr.transparent`). So may a
type argument, in a function, method or law that this chapter declares, for a parameter that has one of the three as a bound, for the parameter of
`fits`, `value_size`, `layout_align` and `layout_fits`, and for both types of the four functions of
`coerce.match`, of `coerce_ref` and of `coerce_mut`, whose trait `Coerce` unsized types have too. This is one more exception to `types.static`, beside `Merged` (`perm.merged`). A
function that takes or gives such a parameter by value is called with sized types only (P0263).
Any other declaration's type parameter stands for a sized type, also with one of the three as a bound. So
in its body `fits` and `value_size` are those of a sized type:

```
fn raw<T: IntoBytes>(x: &T) -> (b: &[u8]) gives(@(b.len() === layout_size<T>())) { x.view() }     // accept
let b = &raw<str>(name);                                                      // reject: P0263
```

r[bytes.class.derive]
The three are derived by the compiler, as `Copy` is (`types.class.derive.compiler`),
and not through a shape, so `gen.derive.shape.no-mut` does not concern them:
an implementation that a program writes is an error (P0223), and the derive is an
error (P0341) unless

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
gives, and is an error (P0341) where it can't. The proof fields are taken in their order: `c`, `P` and
the proof of `c <==> P` may use the ones before as facts, and a test runs only where all tests
before it hold. In `valid` too, each proposition is asked for where those before it hold. `#[check(..)]` anywhere else is an error
(P0341). A proof does not count as a field that must have the class. So a type that keeps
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
(`types.ptr`), and a pointer's address is no part of its bytes in a proof.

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
    fn check(b: &[u8]) -> (ok: bool)                                // tests `valid` at run time
        gives(@(layout_fits<Self>() ==> (ok <==> Self::valid(<[u8] as IntoBytes>::bytes(snap!(b))))));
}
trait FromBytes: TryFromBytes {
    logic fn any(b: List<Snap<u8>>, n: @(fits<Self>(len(b)))) -> @(Self::valid(b));
}
logic fn fits<T>(n: Nat) -> Prop;                 // `n` bytes say which value of `T` they are, if any
logic fn value_size<T>(x: Snap<T>) -> Nat;        // the number of bytes of `x`
```

| Type `T` | `fits<T>(n)` | `value_size<T>(x)` |
|---|---|---|
| a sized type | `n === layout_size<T>()` | `layout_size<T>()` |
| `[U]` | `0 < layout_size<U>() && n % layout_size<U>() === 0 && n / layout_size<U>() <= usize::MAX` | `len(x) * layout_size<U>()` |
| `str` | `n <= usize::MAX` | the length of `x` |
| an unsized struct (`layout.repr.transparent`) | as for its unsized field | as for that field |

The two are functions of `foundation::mem`. They are evaluated to what the table says
as soon as it is known which row holds, as `layout_size` is evaluated for a known type
(`mach.value.size`). `layout_align<[U]>()` is that of `U`, and `layout_align<str>()` is 1.

For a slice whose elements have no bytes, no bytes say how many there are, so none are a value of
it: `fits` is false. A list in a proof may be longer than any slice, hence the bound on the length.
`fits<[U]>(value_size<[U]>(x))` is evaluated to `0 < layout_size<U>()`, since the length of an `x` is a
`usize`, and `fits<str>(value_size<str>(x))` to true. For an unsized struct both are as for its field.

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
| a struct | the bytes of each field that is no proof, at its offset, are valid, and the proposition of each proof field holds of the values that they are read as | each field of `x` that is no proof is read from its bytes |
| an enum | its first bytes are a variant's tag, and the bytes of that variant's payload are valid | `x` is that variant, and its payload is read from its bytes |

Bytes that belong to no field may be anything. A variant's payload is read as a
struct of its fields.

A field without bytes counts too, and its bytes are the empty list. They need not be a value of its
type, since that type may have a proof that never holds:

```
#[repr(C)]
#[derive(TryFromBytes)]
struct Guard { #[check(false)] h: @(1 === 2) }          // no bytes, and no value

#[repr(C)]
#[derive(TryFromBytes)]
struct Outer { b: u8, guard: Guard }                    // no bytes are an `Outer`
```

For every type with the class, `valid(b)` holds exactly if some `x` has `reads(b, x)`, given
`layout_fits<T>()` (below). A derive proves this from the same fact about each field, as part of
what it generates, and no program names it. With `reads_one` there is then exactly one such `x`.

`bytes(x)` is, for an integer, the list of the bytes that `to_ne_bytes` gives;
for a float, that of its bits; for a `bool`, the byte 0 or 1; for a `char`, that
of its number as a `u32`; for an enum, that of its tag as the integer type of
its `repr`; for text, its bytes; and for an array, a slice or a struct, those of its
elements or fields, one after another. With `TryFromBytes`, and where `fits` holds of its length, it is the one list from which `x` is read.

A type whose own size is over the limit of `mach.value.size` has a layout with
no bytes in a proof. For it `bytes(x)` is the empty list, and `valid(b)` and
`reads(b, x)` say only that `b` is empty. The same holds for a variant's payload
whose size as a struct is over it. No program has a place of such a type.

`part(b, i, n)` of `foundation::mem` is the `n` entries of `b` from entry `i`.
The table above is written with it: the bytes of a field at offset `o` are
`part(b, o, layout_size<T>())`, those of element `i` of an array are
`part(b, i * layout_size<T>(), layout_size<T>())`. The unsized last field of a struct has all of
`b`, since no other field of that struct has bytes.

`unfold!` opens `bytes`, `valid` and `reads` to what the table says, in terms of
the members of the parts, wherever the fields of the type are visible, and so
everywhere for a type that has none. A hole and `compute` do not open them. The
laws are functions of `foundation::mem`:

```
logic fn bytes_len<T: IntoBytes>(x: Snap<T>) -> @(len(T::bytes(x)) === value_size<T>(x));
logic fn reads_bytes<T: IntoBytes + TryFromBytes>(x: Snap<T>, f: @(fits<T>(value_size<T>(x)))) -> @(T::reads(T::bytes(x), x));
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
each field that is no proof, also of one that has none, in their order, and for each proof field:

```
// for `struct Msg { kind: Kind, urgent: bool, len: u16, id: u32 }`
logic fn Msg::valid_parts(b: List<Snap<u8>>, n: @(fits<Msg>(len(b))),           // `len(b) === 8`
    kind: @(Kind::valid(part(b, 0, 1))), urgent: @(bool::valid(part(b, 1, 1))),
    len: @(u16::valid(part(b, 2, 2))), id: @(u32::valid(part(b, 4, 4)))) -> @(Msg::valid(b));
```

A proof field `h: @(P)` has a parameter that is a function from the values of the fields, the
proofs that each is read from its bytes and the proof fields before `h` to a proof of `P`. An
unsized struct has the law too:

```
// for `#[repr(transparent)] struct Path { text: str }`
logic fn Path::valid_parts(b: List<Snap<u8>>, n: @(fits<Path>(len(b))), text: @(str::valid(b))) -> @(Path::valid(b));
```

`layout_fits<T>()` is the proposition that the size of `T`, of every type that
is a part of it, and of every variant's payload in it, taken as a struct, is
within the limit of `mach.value.size`. It is computed as the size is, so it is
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
    needs(@(layout_size<Self>() === layout_size<B>()), @(layout_fits<B>()))
    gives(@(match snap!(r) {
        Ok(b) => B::reads(Self::bytes(snap!(self)), b),
        Err(e) => e === snap!(self) && !B::valid(Self::bytes(snap!(self))),
    }));
```

It is not trusted. Its body is written in Proverb: it calls `B::check` on `self.view<[u8]>()`, and then
`transmute`, or gives `self` back. `check` (`bytes.value`) is the one run-time test that a type has. The
derive writes it from those of the parts, with the tests of `#[check(c)]`, and it is checked like any
other function. It ignores the bytes that are data of no field: padding, and the bytes of an enum's
payload that its variant does not use.

r[transmute.proof]
`logic.hole.laws` gains two steps, which apply only to a goal of the form
`B::valid(A::bytes(x))`, or of `valid` with a part of these bytes or with those of `common`:

1. Where there is evidence that `A` is `IntoBytes` and `B` is `FromBytes`, it
   holds when `fits<B>(value_size<A>(x))` does, by `A`'s `bytes_len` and `B::any`. For
   sized types that is `layout_size<A>() === layout_size<B>()`. The same step proves
   `B::valid(part(A::bytes(x), i, n))` where `i + n <= value_size<A>(x) && fits<B>(n)`
   holds, and that of `common_bytes<U>(u, o, layout_size<B>())` where `common_at<U, B>(o)` does.
2. Where `B` is `bool`, `char` or an enum whose `repr` is an integer type alone and whose variants
   have no field, but for ones whose type is `FromBytes`,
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
types. This is a choice of scope: a proof may speak of the address of a slice (`asm.mem.address`), and
`view` does not use such a proof yet. A buffer that is viewed as aligned data says so in its type,
with `align(N)`.

The elements of a slice may be split or joined, since only the number of bytes counts:

```
let raw = &h.view<[u8]>();                    // the 8 bytes of a `Header`
let px = &raw.view<[Rgb]>();                  // needs `raw.len() % 3 === 0`
let h = &s.view<Header>();                    // s: &[u32], needs `s.len() * 4 === 8`
let on = &raw.view<[bool]>();                 // needs a proof that each byte is 0 or 1
let t = &raw.view<str>();                     // needs a proof that the bytes are UTF-8
```

A part is viewed after it is cut out, with `split_at` or an index. Where the address may be
any, the bytes are copied out as an array (`types.slice.array-loan`), which is then transmuted:

```
let (front, rest) = &s.split_at(8);
let h = &front.view<Header>();                                       // needs `8 <= s.len()`
let id: u32 = p[4..8].as_array<4>().transmute();                     // at any address
out[at..at + 8].copy_from_slice(&h.view<[u8]>());                    // out: &mut [u8]
```

The viewed elements are in memory, which has no more bytes than a `usize` can count. So at a call of
`view` or `view_mut` the compiler takes the bound on the length in `fits` as proved, for `Self` and
for `B`. This is trusted, and holds of no other list of bytes.

r[transmute.view.mut]
A view for writing needs any bytes to be a value of `A`, and every byte
of both types to be data, since what is written through `b` is read back as an `A`. The
bytes there at the start must be a `B`, as for `view`:

```
fn view_mut<B: IntoBytes + TryFromBytes>(&mut self) -> (b: &mut B)
    where Self: FromBytes
    needs(@(fits<B>(value_size<Self>(snap!(self)))), @(fits<Self>(value_size<Self>(snap!(self)))),
          @(layout_align<B>() <= layout_align<Self>()),
          @(B::valid(Self::bytes(snap!(self)))))
    gives(@(value_size<B>(snap!(b)) === value_size<Self>(snap!(self))),
          @(B::reads(Self::bytes(snap!(self)), snap!(b))),
          @(Self::reads(B::bytes(snap!(final!(b))), snap!(final!(self)))));
```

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
(`values.second-class`). They are trusted rules of lifetimes (`life.rules`, as amended below): the
result refers to the very bytes whose address and content were tested, and the loan that `self` came from
keeps them live and unchanged but through the result. So it may outlive the call, and is used only with
`&Alive<k>`. The content is tested with `B::check`. A `Ref` keeps the model of its place and not the
snapshot. So `reads_model<A, B>(a, b)` is the proposition that some `x: Snap<A>` with the
model `a` and some `y: Snap<B>` with the model `b` have `B::reads(A::bytes(x), y)`, and which
bits a NaN has is not known. A slice of elements without bytes is viewed
neither way. A `None` proves nothing, since a proof does not
know the address.

A header with what follows it, or a run of elements that starts somewhere, is a part of the
reference first (`life.rules`):

```
let h = project_range(bytes, 0, 8)?.try_view<Header>()?;
let table = project_range(bytes, at, at + n)?.try_view<[u32]>()?;     // an aligned run of numbers
```

`align_to` cuts a slice where the alignment of `B` allows it. It never fails, and the
middle may be empty:

```
fn align_to<B: FromBytes>(self) -> (front: Ref<k, [A]>, mid: Ref<k, [B]>, back: Ref<k, [A]>)     // of `Ref<k, [A]>`
    needs(&Alive<k>, @(0 < layout_size<B>()))
    gives(@(cut_model<A, B>(self, front, mid, back)));
```

`cut_model` says that `front`, some `[A]` that `mid` is read from as in `reads_model`, and
`back` are, one after another, `self`. `RefMut` has the same, for an `A` and a `B` with all three
classes.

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
it. The derive is an error (P0341) unless the type is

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

## Coerce

These conversions make no value from bytes, so no type needs a class of `bytes.class`. Each value
stays what it is, and its type gets another name. They hold for every type, also for one that is
linear, holds a pointer or has a `Drop`.

r[coerce.match]
Two types can be one in memory: a value of one is a value of the other, with the same parts. Four
logic functions of `foundation::mem` speak of it:

```
logic fn coerces<A, B>() -> Prop;                              // the types are one in memory
logic fn same_parts<A, B>(a: Snap<A>, b: Snap<B>) -> Prop;     // `a` and `b` are the same, as an `A` and as a `B`
logic fn takes<A, B>(a: Snap<A>) -> Prop;                      // some `B` has the parts of `a`
logic fn returns<A, B>() -> Prop;                              // every `B` has the parts of some `A`
```

What they mean depends on the two types alone, and not on who asks. Every sized type is made of
one or more *parts*, all of one type:

- An array `[A; N]` with `0 < N` has the parts of each of its elements, one after another.
- An array `[A; 0]` is one part that holds nothing, of a type that says only of what
  type the parts of `A` are, and not how many there are.
- A `#[repr(transparent)]` struct with exactly one field with bytes, whose other fields are only
  proofs or of type `()`, has the parts of that field. This goes by its declaration, whatever the
  arguments are. One that is `!Discard` by its declaration or implements `Drop` does not count, since
  its values end in a way that those of the field do not.
- Any other type is one part.

A slice has the parts of its elements, one after another, and a newtype of a slice or of `str` those
of its field. `coerces<A, B>()` says that the parts of `A` and `B` have the same type, and for sized
types that there are as many. `same_parts(a, b)` says that `a` and `b` have as many parts, with the
same values. `returns` speaks, for a slice, only of a `B` with as many parts as some `A` has.

No one can open the four (`logic.fn.opaque`). They are proved by the compiler, for an entry of a
`needs` that is `coerces`, `takes` or `returns` of two types, or that ends in one of them after
`forall` and `==>`. An entry that is a fact in scope as written is proved by that fact. For any other,
the compiler compares the types with the steps below, and leaves as goals what the table asks for.
Proof search has no part in this and gains no step. The first step that fits is taken:

1. A type with itself.
2. Two types for which `typeid<A>() === typeid<B>()` is a fact in scope as written, or with the
   sides exchanged.
3. `[A; N]` with `[B; N]`, and `[A]` with `[B]`, by `A` with `B`.
4. `#[repr(transparent)]` structs. One is taken off, and leaves its field with bytes, where it could be
   written at that place in the program: all its fields are visible, and it has the form that the
   meaning above asks for. Taking off one after another gives a chain of types on each side. The
   comparison goes on with the first type of the source's chain that matches one of the target's chain
   by step 1 or 2, and with the ends of both chains if there is none.
5. `[[T; N]; M]` with `[U; K]`, and `[[T; N]]` with `[U]`, by `T` with `U`, and the same with the sides
   exchanged. It fits only if its conditions on `M`, `N` and `K` hold, where these are known. One level of arrays is joined or cut at a time: two calls turn `[[T; 2]; 3]` into
   `[[T; 3]; 2]`.
6. Two types for which `coerces<A, B>()` is a fact in scope as written, or with the sides exchanged.

Where a step leaves two types that do not match, the later steps are tried in its place, so
`[[Meters; 3]; 2]` matches `[f64; 6]`. The steps look into no other type: a `Vec<f64, A>` and a
`Vec<Meters, A>` do not match (`coerce.inner`). Where no step fits, the error (P0312) names the two
types that differ.

| Step | `coerces` follows from | `takes(a)`, given `coerces` | `same_parts(a, b)`, given `coerces` | `returns` follows from |
|---|---|---|---|---|
| 1 | nothing | true | `a === b` | nothing |
| 2 | the fact | true | `a === b`, once the types are known to be one | nothing |
| 3 | that of the elements | that of each element | equal lengths, and that of the elements at each index | that of the elements |
| 4, off the source | that of the field | that of the field | that of the field of `a` | the struct has no proof, and that of the field |
| 4, off the target | that of the field | that of the field, and the struct's propositions | that of the field of `b` | that of the field |
| 5, joined | that of `T` and `U`, `0 < N`, and for two arrays `M * N === K` | that of each `a[i][j]`, and for slices `len(a) * N <= usize::MAX` | `len(b) === len(a) * N`, and that of `a[i][j]` and `b[i * N + j]` | that of `T` and `U` |
| 5, cut | the same | that of each element, and for slices `len(a) % N === 0` | `len(a) === len(b) * N`, and that of `a[i * N + j]` and `b[i][j]` | that of `T` and `U` |
| 6 | the fact | as written | as written | the fact, as written |

The columns for `takes` and `same_parts` hold in both directions where the types that the row goes
on with match. Those for `coerces` and `returns` hold in one: that `[[u8; 2]; 0]` and `[[u8; 3]; 0]`
match says nothing of `[u8; 2]` and `[u8; 3]`.

In the row that takes a struct off the target, its propositions are asked of the `Snap` that the
constructors build from `a`: for `struct Tall { v: Meters, h: @(p(v)) }` and an `f64`, of
`Meters { value: a }`. That is so where the comparison of the field ends by steps 1 and 4 alone. In
any other case they are asked of every `Snap` of the field that has `same_parts` with `a`.

At a call of `coerce_ref` or `coerce_mut`, the compiler proves the bound on `len(a) * N` from
`0 < layout_size<T>()` too: the receiver is then a slice in memory, whose bytes are at most
`isize::MAX`. This is trusted, and holds of no other `Snap` of a slice.

Where a call gives `same_parts(a, b)`, it is a fact in the form that the table shows. Generic code
that knows only `coerces<T, U>()` keeps it as written. Each row is a law about the four, proved in
Lean from their meaning, and so are these, which code may name:

```
logic fn coerces_layout<A, B>(h: @(coerces<A, B>()))           // sized types
    -> @(layout_size<A>() === layout_size<B>() && layout_align<A>() === layout_align<B>());
logic fn coerces_back<A, B>(h: @(coerces<A, B>())) -> @(coerces<B, A>());
logic fn parts_back<A, B>(a: Snap<A>, b: Snap<B>, h: @(same_parts<A, B>(a, b))) -> @(same_parts<B, A>(b, a));
logic fn parts_one<A, B>(a: Snap<A>, b: Snap<B>, c: Snap<B>,
    p: @(same_parts<A, B>(a, b)), q: @(same_parts<A, B>(a, c))) -> @(b === c);
```

For slices whose elements match, two more laws go from the slice to its elements and back:

```
logic fn takes_each<T, U>(a: Snap<[T]>, h: @(coerces<T, U>()))
    -> @(takes<[T], [U]>(a) <==> forall |i: Nat| i < len(a) ==> takes<T, U>(a[i]));
logic fn parts_each<T, U>(a: Snap<[T]>, b: Snap<[U]>, h: @(coerces<T, U>()))
    -> @(same_parts<[T], [U]>(a, b)
        <==> len(a) === len(b) && forall |i: Nat| i < len(a) ==> same_parts<T, U>(a[i], b[i]));
```

A function that gives `coerces<A, B>()` as a fact hands out the right to coerce, in both directions
(`coerces_back`), so a module that publishes it lets others make values of a type whose field is
private. One that wants only reading publishes a function that calls `coerce_ref` instead. A `B`
with a proof of its own still needs `takes`.

r[coerce.value]
`foundation::mem` declares the trait `Coerce`, which every type has, unsized ones too, and no program
implements:

```
trait Coerce {
    fn coerce<B: ?Discard>(self) -> (b: B)
        needs(@(coerces<Self, B>()), @(takes<Self, B>(snap!(self))))
        gives(@(same_parts<Self, B>(snap!(self), snap!(b))));
    fn coerce_ref<B: ?Discard>(&self) -> (b: &B)
        needs(@(coerces<Self, B>()), @(takes<Self, B>(snap!(self))))
        gives(@(same_parts<Self, B>(snap!(self), snap!(b))));
    fn coerce_mut<B: ?Discard>(&mut self) -> (b: &mut B)
        needs(@(coerces<Self, B>()), @(takes<Self, B>(snap!(self))), @(returns<Self, B>()))
        gives(@(same_parts<Self, B>(snap!(self), snap!(b))),
              @(same_parts<Self, B>(snap!(final!(self)), snap!(final!(b)))));
}
```

`coerce` consumes its receiver, runs no destructor, and copies bytes at most. The other two are
accessors (`fn.accessor`), and a view of the place like that of `transmute.view`: an access
touches the bytes of the accessed part only. `coerce_mut` asks for `returns`, since what is written
through `b` must be a `Self` at the end.

```
#[repr(transparent)] struct Meters<T> { value: T }
let m = &d.coerce_ref<Meters<f64>>();                                // accept: `value` is visible
let ms = &mut ds.coerce_mut<[Meters<f64>]>();                        // accept: a slice of them
let flat: [Name; 6] = grid.coerce();                                 // accept: from [[Name; 3]; 2]
let bad: [Name; 5] = grid.coerce();                                  // reject: 6 elements are not 5

#[repr(transparent)] struct NonZero { n: u32, h: @(n !== 0) }
fn some(n: &u32) -> &NonZero needs(@(n !== 0)) { n.coerce_ref() }    // accept
fn any(n: &u32) -> &NonZero { n.coerce_ref() }                       // reject: P0312
fn open(x: &mut NonZero) -> &mut u32 { x.coerce_mut() }              // reject: a 0 could be written
```

r[coerce.inner]
Memory that a program owns changes the type of what is in it the same way. `coerce_inner` is an
ordinary method of std's owners, and any other container may have one:

```
impl<T: ?Discard, A> Vec<T, A> {
    fn coerce_inner<U: ?Discard>(self) -> (v: Vec<U, A>)
        needs(@(coerces<T, U>()),
              @(forall |i: Nat| i < len(Self::elems(snap!(self))) ==> takes<T, U>(Self::elems(snap!(self))[i])))
        gives(@(len(Vec::elems(snap!(v))) === len(Self::elems(snap!(self)))),
              @(forall |i: Nat| i < len(Vec::elems(snap!(v)))
                  ==> same_parts<T, U>(Self::elems(snap!(self))[i], Vec::elems(snap!(v))[i])));
}
impl<T: ?Discard, A> Box<T, A> {
    fn coerce_inner<U: ?Discard>(self) -> (b: Box<U, A>)
        needs(@(coerces<T, U>()), @(takes<T, U>(Self::value(snap!(self)))))
        gives(@(same_parts<T, U>(Self::value(snap!(self)), Box::value(snap!(b)))));
}
```

`elems` is the list of the elements and `value` the content, as std's contracts name them. It cannot
fail. The compiler knows nothing of these types: they are built on one function of `std::heap`, which rests on `corp.convert`, on
the permission to `n` cells, and on `coerces_layout`:

```
fn coerce_cells<T: ?Discard, U: ?Discard, a: Loc, n: Nat>(p: Ptr<T>, g: Grants<T, a, n, FULL>)
    -> (q: Ptr<U>, g2: Grants<U, a, n, FULL>)
    needs(@(coerces<T, U>()), @(p.loc() === a),
          @(forall |i: Nat| i < len(g.slots()) ==> slot_takes<T, U>(g.slots()[i])))
    gives(@(q.loc() === a), @(len(g2.slots()) === len(g.slots())),
          @(forall |i: Nat| i < len(g2.slots()) ==> slot_same<T, U>(g.slots()[i], g2.slots()[i])));
```

`slot_takes` is `takes` of the value of a full cell, and holds of an empty one. `slot_same` says that
both cells are empty, or that both are full and `same_parts` holds of their values. Both are ordinary
logic functions that match on the cell, so a proof may unfold them. The size, the
alignment and the number of the cells stay, so the block is given back as it was, and the function may
be used on a part of a run. The whole permission is asked for, since a cell has one type for all who
may read it: what is shared is seen through `coerce_ref`.

r[types.same]
Generic code asks at run time whether two types are one, with a function of `foundation::marker`:

```
fn same_type<T: ?Discard + Typed, U: ?Discard + Typed>() -> (b: bool)
    gives(@(b <==> typeid<T>() === typeid<U>()));
```

It is a constant once the types are known, so the branch not taken is not in the program. In the
branch where it is so, step 2 of `coerce.match` has its fact. Two types have one `typeid`
only if they are one type, const arguments and the lengths of arrays included: `[u8; 4]` and
`[u8; 8]` have different ones. A type is `Typed` only if, as
written, it has no logical argument, a lifetime included, and each type argument, element, component
and type in a function's signature is `Typed` too. The fields of its declaration do not matter. So
`Vec<u8, Malloc>` is `Typed`, and a lifetime is never changed this way, nor one inside
`Vec<Ref<k, u8>, A>`.

```
fn sum<T: Typed + Copy>(xs: &[T]) -> f32 {
    if same_type<T, f32>() { fast(&xs.coerce_ref<[f32]>()) } else { slow(&xs) }
}
```

## Pointers and owned memory

r[ptr.tag]
A pointer to aligned memory has low bits that are 0, and on many targets high ones too.
`Tagged<T, MASK>` of `foundation::mem` keeps a number in the bits that `MASK` has. It has the size
and the alignment of a pointer, is `Copy`, and grants nothing, as `Ptr<T>` does:

```
impl<T: ?Discard, const MASK: usize> Tagged<T, MASK> {
    fn new(p: Option<Ptr<T>>, tag: usize) -> (t: Self)
        needs(@(clear<MASK>(p.addr())), @(inside<MASK>(tag)))
        gives(@(t.ptr() === p), @(t.tag() === tag));
    fn get(self) -> (p: Option<Ptr<T>>, tag: usize)
        gives(@(p === self.ptr()), @(tag === self.tag()), @(inside<MASK>(tag)));
    logic fn ptr(self: ModelOf<Self>) -> Option<Ptr<T>>;
    logic fn tag(self: ModelOf<Self>) -> usize;
}
```

`clear<MASK>(n)` says that the number `n` has no bit of `MASK`, and `inside<MASK>(n)` that it has no
other. For the two usual kinds of mask they are evaluated to arithmetic, with `W` the number of bits
of a `usize`:

| `MASK` | `clear<MASK>(n)` | `inside<MASK>(n)` |
|---|---|---|
| the low `k` bits, `pow2(k) - 1` | `n % pow2(k) === 0` | `n < pow2(k)` |
| the bits from `k` up, `pow2(W) - pow2(k)` | `n % pow2(W) < pow2(k)` | `n % pow2(k) === 0 && n < pow2(W)` |

`addr` is that of `mem.addr`, which is 0 for `None`. A `Grants<T, a, n, f>` with `0 < n` gives
`p.addr() % layout_align<T>() === 0` for its pointer (`Grants::aligned`). No rule says how many bits
an address has, so a program tests high ones with `Ptr::address`, and has another way for a target
where the test fails.
`get` gives back the pointer that went in, with its provenance, so what the pointer may be used for
does not change. It is `Send` where `Ptr<T>` is. An atomic step (`mach.atomic`) may be on a
`Tagged`, as on a `Ptr<T>`.

`Ptr::address(self) -> (n: usize)` gives `n === self.addr()` at run time, for a hash or a
comparison. No function makes a pointer from a number (`types.ptr`).

r[mem.recast]
Memory that a program owns changes its type together with what is in it, in place. `recast`
is a function of `std::heap`. It takes all the cells that a run of bytes was cut into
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
```

`filled(s, k)` says that `k` is at most the number of cells and at most `usize::MAX`, and that exactly
the first `k` are full. `values(s, k)` is what they hold, as a `Snap` of a slice, and takes the proof of
`filled` as an argument that is left out above. The whole permission is asked for, since a
cell has one type for all who may read it: what is shared is viewed (`transmute.view`), not
recast. It is a step of the machine that no instruction stands for: it has the effect of a
`take` of every full cell, `transmute` of the values and an `init` of the new cells. The methods
of std's owners are built on it, as those of any other container can be:

| Function | Asks for |
|---|---|
| `Box<A, L>::recast<B>(self) -> Box<B, L>` | one size above 0, one alignment, valid bytes |
| `Vec<A, L>::recast<B>(self) -> Result<Vec<B, L>, Self>` | elements with bytes on both sides, one alignment, a number of bytes `n` in the elements that the size of `B` divides, and `fits<[B]>(n) ==> <[B]>::valid(..)` of these bytes. `Err` gives the argument back, where the size of `B` does not divide that of the whole buffer |

The bound on the length in `fits` is no condition for the caller: std proves it from the size of the
buffer, which is one block of memory.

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
type `str` or `[U]` (`layout.repr.transparent`)", and "a type parameter of any other declaration
stands only for a sized type" gains "except those that `bytes.class` names". `types.slice`
and `text.str`: a struct of that kind is used where the slice or the text it holds may be.

`types.ptr`: "There are no casts between pointers and integers" gains "`Ptr::address` gives
a pointer's address as a number, and `Tagged` keeps a number beside a pointer (`ptr.tag`).
Nothing makes a pointer from a number". `mach.atomic`: "A step is on an integer, a `bool`
or a `Ptr<T>`" becomes "A step is on an integer, a `bool`, a `Ptr<T>`, or a
`Tagged<T, MASK>`". `types.class.send`: it reaches `T`, as `Ptr<T>` does.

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
`mem.recast` and the method `common` of a union, for types that derive it (`bytes.class`), and through `coerce`, which leaves
every value what it is (`coerce.value`)", and
`mem.retype`'s "initialized memory cannot be retyped" gains "but by `mem.recast` and `coerce.inner`, though it
may be viewed at another type (`transmute.view`)".

`trust.base` and `mod.std.trusted`: the lists of what is trusted gain "`transmute`,
`view`, `view_mut`, `try_view`, `align_to` and `zeroed`; the bytes of the scalars
and of `str` (`bytes.value`), and that zeros are the value `zero()` (`transmute.zeroed`); the laws
of `coerce.match`, with `coerce`, `coerce_ref`, `coerce_mut`, `coerce_cells` and `same_type`; the
method `common` of a union; `Tagged` and `Ptr::address`; and `recast`". The other functions of
this chapter are ordinary code over these.

`fn.contract.find`: gains "An entry that ends in `coerces`, `takes` or `returns` of two types is proved
by comparing them (`coerce.match`)".

`life.rules`: "eleven" becomes "twelve", and the table gains "| View | A `Ref<k, A>` with
`&Alive(k)` gives a `Ref<k, B>` to exactly the bytes of its referent, or to a run of them, where their
address is a multiple of `B`'s alignment and they are a value of `B`, and a `RefMut<k, A>` becomes a
`RefMut<k, B>` in the same way, if any bytes are an `A` |" (`transmute.view.try`).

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
