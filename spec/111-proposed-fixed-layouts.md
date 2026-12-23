# 111. Proposed: fixed layouts, valid bytes and transmute (RFC 0111)

**Every rule in this chapter is from
[RFC 0111](../design/rfcs/0111-repr-and-transmute.md), a draft. None is
implemented.** It builds on [chapter 82](82-proposed-machine-model.md) as RFC 0112
changes it: `mach.value.size` gives the size and the alignment of every type.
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

Any other form, and one that does not fit the declaration, is an error (P0294).
So are `#[repr(C)]` on an enum with no integer type, whose size C leaves to its
compiler, and an integer type alone on an enum with a payload, which Rust lays
out in another way than `C` with the integer type. `#[repr(..)]` on a logical type is an
error, and so is one on an `extern` type, which has C's layout already.

A type has a **fixed layout** if it has a `repr` other than `align(N)` alone, or is
an `extern struct`. The order and the offsets of its fields are known to the
program and to proofs. A type without one keeps the promise of
`mach.value.size` and no other. A tuple has no fixed layout. Element `i` of an
array is at `i` times the element's size, whatever the element is.

A field with no bytes counts for nothing here: a logical field, a proof, a
permission, `Phantom`, and a type of size 0.

r[layout.repr.c]
`#[repr(C)]` on a struct places the fields in the order of their declaration. The first is
at 0 and each other at the next multiple of its alignment after the one before
it. The struct's alignment is the largest of its fields', and its size is
rounded up to a multiple of that. `#[repr(C)]` on a union places every variant at
0, each as such a struct. Sizes and alignments are those of
`mach.value.size`, so they are the target's: `struct { a: u8, b: u64 }` has 12 bytes on
i686 Linux and 16 on x86-64.

A field may have a type without a fixed layout. Its size and alignment are
known, so the fields after it have known offsets.

`#[repr(C)]` does not say that values may cross to C. An `extern struct` has this
layout and says that too (`trust.abi.type`).

r[layout.repr.transparent]
A `#[repr(transparent)]` struct has at most one field with bytes. It has the size,
the alignment and the calling convention of that field, for every type the
field may have, so `layout_size<W<T>>()` is `layout_size<T>()` for a type parameter `T`
too. With no such field it has no bytes.

```
#[repr(transparent)]
struct Even { n: u32, h: @(n % 2 === 0) }      // stored and passed as a u32
```

r[layout.repr.tag]
The integer type in an enum's `repr` is the type of its tag: one of at most 64
bits, or `usize` or `isize`. In such an enum a variant may be followed by `= n`, for an integer
literal `n` with or without a `-`, which is its tag. A variant without one has the
tag of the variant before it plus 1, and the first has 0. Two variants with one
tag, and a tag that is not a value of the integer type, are errors (P0295), as is `= n`
in an enum whose `repr` names no integer type.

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
enum Bad { Dot, Line(u32) }                    // reject: P0294, write `repr(C, u8)`
```

r[layout.repr.align]
`align(N)`, for a literal power of two `N` of at most 2^29, makes a struct's
alignment `N` where it would be less, and rounds the size up to a multiple of
the alignment. It never lowers one. There is no `packed`: every field of every
struct can be borrowed, since each is aligned.

r[layout.offset]
`offset_of!(S, f)` is the offset in bytes of the field `f` of the struct `S`, a `usize`, which
evaluates to its number in a proof. `S` has a fixed layout and `f` is visible; otherwise it is an
error (P0296). Where the offset depends on the size of a type parameter, it is not
known to proofs beyond being one value for the type.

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
and `TryFromBytes`. `[T; N]` has those that `T` has. No other type has one unless its
declaration derives it.

r[bytes.class.derive]
The three are derived by the compiler, as `Copy` is (`types.class.derive.compiler`):
no implementation is written, and the derive is an error (P0297) unless

- the type is a struct or an enum with a fixed layout, or a struct with `align(N)`
  alone and at most one field with bytes;
- every field has the class, also one with no bytes; where a field's type is a
  type parameter, the class is a bound that the type then asks of its argument;
- there is no logical field, permission, proof or `Phantom`, the type is not
  `!Discard`, and it does not implement `Drop`;
- for `FromBytes`, it is a struct;
- for `IntoBytes`, it is not an enum with a payload, and there is no byte
  between or after the fields that belongs to none of them. Where a field's
  type is a parameter, this holds for every argument: the fields with bytes
  all have one type.

A union has none of the classes, since its tag is logical. Nor has a pointer or a
function pointer, or a type that holds one: an integer never becomes a pointer
(`types.ptr`), nor a pointer an integer.

A derive is part of the type's interface. It lets code that cannot see the
type's fields make a value of it. That is why a field with no bytes counts: if
`struct Token {}` is made only by the functions of its module, a type that holds
one is not made from bytes.

```
#[repr(C)]
#[derive(Copy, FromBytes, IntoBytes)]
struct Header { kind: [u8; 2], len: [u8; 2], id: u32 }   // accept

#[repr(C)]
#[derive(IntoBytes)]
struct Gap { a: u8, b: u32 }                             // reject: 3 bytes after `a`

#[derive(FromBytes)]
struct Free { a: u8 }                                    // reject: no `repr`
```

r[bytes.value]
Each class has logical members, which are fixed by the type and sealed:

```
trait IntoBytes {
    logic fn bytes(x: Snap<Self>) -> List<Snap<u8>>;      // the first byte first
}
trait TryFromBytes {
    logic fn valid(b: List<Snap<u8>>) -> Prop;
    logic fn value(b: List<Snap<u8>>, h: @(Self::valid(b))) -> Snap<Self>;
}
trait FromBytes: TryFromBytes {
    logic fn any(b: List<Snap<u8>>, n: @(len(b) === layout_size<Self>())) -> @(Self::valid(b));
}
```

`valid(b)` holds only if `b` is as long as the type, and then:

| Type | `valid(b)` | `value(b)` |
|---|---|---|
| an integer | always | the integer that `from_ne_bytes` gives (`ops.int.bytes`), so in the target's byte order |
| `f32`, `f64` | always | the float with the bits of that integer |
| `bool` | the byte is 0 or 1 | `false` or `true` |
| `char` | the `u32` is a Unicode scalar value | that `char` |
| `[T; N]` | the bytes of each element are valid | the array of their values |
| a struct | the bytes of each field, at its offset, are valid | the struct of their values |
| an enum | the tag is a variant's, and the bytes of that variant's payload are valid | that variant |

Bytes that belong to no field may be anything. `unfold!` opens a member to what the
table says, in terms of the members of the parts. Where the type and the bytes, or
the value, are known, `compute` evaluates it.

The laws have names in `foundation::mem`, so that a program can use them:

```
logic fn bytes_len<T: IntoBytes>(x: Snap<T>) -> @(len(T::bytes(x)) === layout_size<T>());
logic fn bytes_valid<T: IntoBytes + TryFromBytes>(x: Snap<T>) -> @(T::valid(T::bytes(x)));
logic fn value_of_bytes<T: IntoBytes + TryFromBytes>(x: Snap<T>, v: @(T::valid(T::bytes(x))))
    -> @(T::value(T::bytes(x), v) === x);
logic fn bytes_of_value<T: IntoBytes + TryFromBytes>(b: List<Snap<u8>>, v: @(T::valid(b)))
    -> @(T::bytes(T::value(b, v)) === b);
```

Each integer type `I` also has a law that says which number its bytes are, with the
sum of `ops.int.bytes` for the target's byte order. For `u32` and a little-endian
target:

```
logic fn u32::sum_of_bytes(b: Snap<[u8; 4]>)
    -> @(u32::model(u32::value(<[u8; 4]>::bytes(b), _))
         === b[0] + 256 * b[1] + 65536 * b[2] + 16777216 * b[3]);
```

These are facts about the snapshot, which keeps every bit of a float, and not
about the model, in which two NaNs are the same.

r[bytes.order]
A proof knows the target's byte order, as it knows the pointer width
(`types.target.proofs`). That the bytes `[1, 0, 0, 0]` are the `u32` 1 is provable
in a build for a little-endian target, and not in one for a big-endian target.
A proof or cached artifact that used it is reused only for targets with the same order.
A hole does not open `value`, so the proof names the law:

```
let b = [1u8, 0u8, 0u8, 0u8];
let n: u32 = transmute(b);
let sum = u32::sum_of_bytes(snap!(b));     // n is b[0] + 256 * b[1] + ..
prove!(n === 1);                           // accept on x86-64, reject on s390x
```

## Transmute

r[transmute.value]
`transmute` gives the value that has the bytes of its argument:

```
pub fn transmute<A: IntoBytes, B: TryFromBytes>(a: A) -> (b: B)
    needs(@(layout_size<A>() === layout_size<B>()),
          v: @(B::valid(A::bytes(snap!(a)))))
    gives(@(snap!(b) === B::value(A::bytes(snap!(a)), v)));
```

It consumes `a` and runs no destructor, and neither type has one. It copies bytes
at most. Where the sizes are known and differ, the error gives both and names
the target.

```
let x: f32 = transmute(1u32);              // the f32 with these bits, 1.4e-45
let b: bool = transmute(2u8);              // reject: P0312
let y: u64 = transmute([0u8; 4]);          // reject: 4 bytes and 8 bytes
```

r[transmute.try]
`try_transmute` tests at run time whether the bytes are a value, and gives the
argument back when they are not:

```
pub fn try_transmute<A: IntoBytes, B: TryFromBytes>(a: A) -> (r: Result<B, A>)
    needs(@(layout_size<A>() === layout_size<B>()))
    gives(@(match snap!(r) {
        Ok(b) => reads<B>(A::bytes(snap!(a)), b),
        Err(e) => e === snap!(a) && !B::valid(A::bytes(snap!(a))),
    }));
```

`reads<B>(b, x)` is the proposition that `b` is valid for `B` and `x` is its value.

r[transmute.proof]
`logic.hole.laws` gains two steps, which apply only to a goal whose head is `valid`
of a type:

1. `B::valid(b)`, where there is evidence that `B` is `FromBytes`, holds when
   `len(b) === layout_size<B>()` does, by `B::any`.
2. `B::valid(A::bytes(n))`, where `B` is `bool`, `char` or an enum whose `repr` is
   an integer type alone, and `A` is `u8` for `bool`, `u32` for `char` and that integer
   type for an enum, holds when the condition on the number `n` does: `n < 2` for `bool`; `n < 0xD800 ||
   0xE000 <= n && n < 0x110000` for `char`; and that `n` is one of the tags,
   `n === 1 || n === 4 || n === 5`, for an enum.

Evidence is an implementation or a bound in scope, as for the other steps of
`logic.hole.laws`. In step 2 the goal has `A::bytes(n)` as written, so neither step
opens a definition. Each leaves one goal, which is proved once, as any other. The
condition of step 2 and its proof belong to the type, like `valid` itself. A goal
that neither step fits is proved with the laws of `bytes.value`.

In a call of `transmute` the length that step 1 leaves is known from the law
`len(A::bytes(x)) === layout_size<A>()` and the first `needs`, which is proved before.

```
fn bits(n: u32) -> f32 { transmute(n) }                               // accept: step 1
fn each<B: FromBytes>(p: [u8; 8]) -> B
    needs(@(layout_size<B>() === 8)) { transmute(p) }                 // accept: step 1, by the bound
fn flag(n: u8) -> bool needs(@(n < 2)) { transmute(n) }               // accept: step 2
fn wrong(n: u8) -> bool needs(@(n < 3)) { transmute(n) }              // reject: P0312
```

r[transmute.view]
A borrow of an `A` can be used as a borrow of a `B`, without a copy:

```
pub fn view<A: IntoBytes, B: TryFromBytes>(a: &A) -> (b: &B)
    needs(@(layout_size<A>() === layout_size<B>()),
          @(layout_align<B>() <= layout_align<A>()),
          v: @(B::valid(A::bytes(snap!(a)))))
    gives(@(snap!(b) === B::value(A::bytes(snap!(a)), v)));
```

It is an accessor (`fn.accessor`): `a` stays borrowed while `b` is in use. The
alignment is compared between the types, since no proof speaks of the address
of a borrow (`mem.no-local-ptr`). A buffer that is viewed as aligned data says so in
its type, with `align(N)`.

`view_slice` does the same for a slice, whose elements may be split:

```
pub fn view_slice<A: IntoBytes, B: FromBytes>(a: &[A]) -> (b: &[B])
    needs(@(layout_size<B>() > 0 && layout_size<A>() % layout_size<B>() === 0),
          @(layout_align<B>() <= layout_align<A>()))
    gives(@(b.len() * layout_size<B>() === a.len() * layout_size<A>()));
```

It also gives that element `j` of `b` is the value of the `layout_size<B>()` bytes that begin at
`j * layout_size<B>()` in the bytes of the elements of `a`, one after another.

r[transmute.view.mut]
`view_mut<A, B>(a: &mut A) -> (b: &mut B)` needs both types to be `IntoBytes` and
`FromBytes`, and the same sizes and alignments as `view`. What is written through `b` is read back as an
`A`, so every value of each type must be a value of the other. When the access
ends, `a` holds the value of the bytes left in `b`:
`reads<A>(B::bytes(snap!(final!(b))), snap!(final!(a)))`. `view_slice_mut` does the same for
slices, with the sizes and the alignments that `view_slice` needs.

r[transmute.view.try]
A run of bytes from a file or a device has the type `[u8]`, whose alignment is 1
whatever its address is. `try_view` tests the length, the address and the bytes
at run time:

```
pub fn try_view<k: Lifetime, B: TryFromBytes>(a: Ref<k, [u8]>) -> (r: Option<Ref<k, B>>)
    needs(&Alive<k>);
```

It takes and gives a `Ref`, since an `Option` holds no borrow (`values.second-class`). A `Some`
holds the value of the bytes of `a`. A `None` proves nothing, since a proof does not
know the address.

## Amended rules

`types.struct`: "an ordinary struct has implementation-defined layout" gains "unless it
has a `repr` (`layout.repr`)".

`syntax.attr`: the table gains the row `#[repr(..)]`, at most one, before a struct,
an enum or a union, with the rule `layout.repr`.

`syntax.data`: a variant is `attr* name (`(` list(type) `)`)? (`=` `-`? integer)?`, and "A variant
has no `= value`" becomes "A variant's `= value` is its tag (`layout.repr.tag`)".

`trust.layout`: "Ordinary user-defined types have implementation-defined layout
and no promised C ABI" gains "except as their `repr` says (`layout.repr`). A `repr`
promises a layout and not that a value may cross to C".

`mem.layout`: "They follow C's layout rules for admitted extern types" gains "and
for types with `#[repr(C)]`".

`mach.value`: "No proof sees the order or the offsets of a type's fields" gains
"unless the type has a fixed layout (`layout.repr`)", and "No other fact about a
type's bytes is available" becomes "The other facts about a type's bytes are those
of `bytes.value`".

`mach.value.size`: a struct, a union or an enum with a `repr` has the size and
alignment that its form gives (`layout.repr.c`, `layout.repr.transparent`,
`layout.repr.tag`, `layout.repr.align`).

`types.class.derive.compiler`: `IntoBytes`, `TryFromBytes` and `FromBytes` join the
classes that the compiler derives, with what `bytes.class.derive` requires.

`types.target.proofs`: "that same selected width" gains "and the target's byte order
(`bytes.order`)".

`logic.hole.laws` (RFC 0084): "gains six rules" becomes "gains eight rules", the last two
being those of `transmute.proof`. RFC 0104's list of steps names `logic.hole.laws` and
stays as it is.
