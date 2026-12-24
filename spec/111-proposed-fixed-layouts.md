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
- there is no logical field, permission or proof, and no `Phantom` one but `()`; the
  type is not `!Discard`, and it does not implement `Drop`;
- for `FromBytes`, it is a struct;
- for `IntoBytes`, it is not an enum with a payload, and there is no byte
  between or after the fields that belongs to none of them. Where the type of a
  field, or an `align`, mentions a type parameter or a const parameter, this must
  hold for every argument: the struct has no `align`, and all its fields with
  bytes have one and the same type.

`FromBytes` gives `TryFromBytes` too, and a declaration may name both.

A union has none of the classes, since its tag is logical. Nor has a pointer or a
function pointer, or a type that holds one: an integer never becomes a pointer
(`types.ptr`), nor a pointer an integer.

A derive is part of the type's interface. It lets code that cannot see the
type's fields make a value of it. That is why a field with no bytes counts: if
`pub struct Token { seal: () }` is made only by the functions of its module, a
type that holds one is not made from bytes. A logical parameter that no field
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
    logic fn any(b: List<Snap<u8>>, n: @(len(b) === layout_size<Self>())) -> @(Self::valid(b));
}
```

`valid(b)` and `reads(b, x)` hold only if `b` is as long as the type, and then:

| Type | `valid(b)` | `reads(b, x)` |
|---|---|---|
| an integer | always | `b` is `bytes(x)`: the bytes from which `from_ne_bytes` gives `x` (`ops.int.bytes`) |
| `f32`, `f64` | always | `b` is `bytes(x)`: the bytes of the integer `x.to_bits()` |
| `bool` | `b` is the byte 0 or 1 | that byte is 1 where `x` is `true` and 0 where it is `false` |
| `char` | `b` is the bytes of a `u32` that is a Unicode scalar value | that number is `x`'s |
| `()` | always | always |
| `[T; N]` | the bytes of each element are valid | each element of `x` is read from its bytes |
| a struct | the bytes of each field, at its offset, are valid | each field of `x` is read from its bytes |
| an enum | its first bytes are a variant's tag, and the bytes of that variant's payload are valid | `x` is that variant, and its payload is read from its bytes |

Bytes that belong to no field may be anything. A variant's payload is read as a
struct of its fields.

`bytes(x)` is, for an integer, the list of the bytes that `to_ne_bytes` gives;
for a float, that of its bits; for a `bool`, the byte 0 or 1; for a `char`, that
of its number as a `u32`; for an enum, that of its tag as the integer type of
its `repr`; and for an array or a struct, those of its elements or fields, one
after another. With `TryFromBytes` it is the one list from which `x` is read.

A type whose own size is over the limit of `mach.value.size` has a layout with
no bytes in a proof. For it `bytes(x)` is the empty list, and `valid(b)` and
`reads(b, x)` say only that `b` is empty. The same holds for a variant's payload
whose size as a struct is over it. No program has a place of such a type.

`part(b, i, n)` of `foundation::mem` is the `n` entries of `b` from entry `i`.
The table is written with it: the bytes of a field at offset `o` are
`part(b, o, layout_size<T>())`, those of element `i` of an array are
`part(b, i * layout_size<T>(), layout_size<T>())`.

`unfold!` opens `bytes`, `valid` and `reads` to what the table says, in terms of
the members of the parts, wherever the fields of the type are visible, and so
everywhere for a type that has none. A hole and `compute` do not open them. The
laws are functions of `foundation::mem`:

```
logic fn bytes_len<T: IntoBytes>(x: Snap<T>) -> @(len(T::bytes(x)) === layout_size<T>());
logic fn reads_bytes<T: IntoBytes + TryFromBytes>(x: Snap<T>) -> @(T::reads(T::bytes(x), x));
logic fn bytes_read<T: IntoBytes + TryFromBytes>(b: List<Snap<u8>>, x: Snap<T>, r: @(T::reads(b, x)))
    -> @(T::bytes(x) === b);
logic fn reads_valid<T: TryFromBytes>(b: List<Snap<u8>>, x: Snap<T>, r: @(T::reads(b, x))) -> @(T::valid(b));
logic fn reads_one<T: TryFromBytes>(b: List<Snap<u8>>, x: Snap<T>, y: Snap<T>,
    p: @(T::reads(b, x)), q: @(T::reads(b, y)), f: @(layout_fits<T>())) -> @(x === y);
logic fn array_part<T: IntoBytes, const N: usize>(x: Snap<[T; N]>, i: Nat, h: @(i < N), f: @(layout_fits<[T; N]>()))
    -> @(part(<[T; N] as IntoBytes>::bytes(x), i * layout_size<T>(), layout_size<T>()) === T::bytes(x[i]));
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
    needs(@(layout_size<Self>() === layout_size<B>()))
    gives(@(match snap!(r) {
        Ok(b) => B::reads(Self::bytes(snap!(self)), b),
        Err(e) => e === snap!(self) && !B::valid(Self::bytes(snap!(self))),
    }));
```

r[transmute.proof]
`logic.hole.laws` gains two steps, which apply only to a goal of the form
`B::valid(A::bytes(x))`:

1. Where there is evidence that `A` is `IntoBytes` and `B` is `FromBytes`, it
   holds when `layout_size<A>() === layout_size<B>()` does, by `A`'s `bytes_len`
   and `B::any`.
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
A borrow of an `A` can be used as a borrow of a `B`, without a copy. `Self` is `A`:

```
fn view<B: TryFromBytes>(&self) -> (b: &B)
    needs(@(layout_size<Self>() === layout_size<B>()),
          @(layout_align<B>() <= layout_align<Self>()),
          @(B::valid(Self::bytes(snap!(self)))))
    gives(@(B::reads(Self::bytes(snap!(self)), snap!(b))));
```

It is an accessor (`fn.accessor`): the viewed place stays borrowed while `b` is
in use. In the machine model `b` is a part of that place, as a field is. A read
through it reads the place at the type `A` and gives the value of the bytes
read, and a write through a `view_mut` writes to the place the `A` that has the
new bytes. So memory keeps its record of an `A` (`mach.model`), and nothing
about the permission to the place changes. The alignment is compared between the
types, since no proof speaks of the address of a borrow (`mem.no-local-ptr`). A
buffer that is viewed as aligned data says so in its type, with `align(N)`.

`view_slice` does the same for a slice, whose elements may be split. It and
`view_slice_mut` are methods of `[A]`:

```
fn view_slice<B: IntoBytes + FromBytes>(&self) -> (b: &[B])          // A: IntoBytes
    needs(@(layout_size<B>() > 0 && layout_size<A>() % layout_size<B>() === 0),
          @(layout_align<B>() <= layout_align<A>()))
    gives(@(b.len() * layout_size<B>() === self.len() * layout_size<A>()),
          @(slice_bytes<B>(snap!(b)) === slice_bytes<A>(snap!(self))));
```

`slice_bytes<T>(s)` is the bytes of the elements of `s`, one element after
another, and `slice_part` says of it what `array_part` says of an array. The
viewed elements are in memory, which has no more bytes than a `usize` can count,
so the length of `b` is a `usize` too.

r[transmute.view.mut]
A view for writing needs any bytes to be a value of both types, and every byte
of both to be data, since what is written through `b` is read back as an `A`:

```
fn view_mut<B: IntoBytes + FromBytes>(&mut self) -> (b: &mut B)
    where Self: FromBytes
    needs(@(layout_size<Self>() === layout_size<B>()),
          @(layout_align<B>() <= layout_align<Self>()))
    gives(@(B::reads(Self::bytes(snap!(self)), snap!(b))),
          @(Self::reads(B::bytes(snap!(final!(b))), snap!(final!(self)))));

fn view_slice_mut<B: IntoBytes + FromBytes>(&mut self) -> (b: &mut [B])    // A: IntoBytes + FromBytes
    needs(@(layout_size<B>() > 0 && layout_size<A>() % layout_size<B>() === 0),
          @(layout_align<B>() <= layout_align<A>()))
    gives(@(b.len() * layout_size<B>() === self.len() * layout_size<A>()),
          @(slice_bytes<B>(snap!(b)) === slice_bytes<A>(snap!(self))),
          @(slice_bytes<A>(snap!(final!(self))) === slice_bytes<B>(snap!(final!(b)))));
```

r[transmute.view.try]
A run of bytes from a file or a device has the type `[u8]`, whose alignment is 1
whatever its address is. `try_view`, a method of `Ref<k, [u8]>`, tests the length,
the address and the bytes at run time:

```
fn try_view<B: TryFromBytes>(self) -> (r: Option<Ref<k, B>>)
    needs(&Alive<k>)
    gives(@(match r { Some(b) => reads_model<B>(self, b), None => 0 === 0 }));
```

It takes and gives a `Ref`, since an `Option` holds no borrow
(`values.second-class`). A `Ref` keeps the model of its place and not the
snapshot. So `reads_model<B>(a, b)` is the proposition that some `x: Snap<B>`
with the model `b` is read from bytes whose numbers are the list `a`, and which
bits a NaN has is not known. A `None` proves nothing, since a proof does not
know the address.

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
an enum or a union, with the rule `layout.repr`.

`syntax.data`: a variant is
`attr* name (`(` list(type) `)`)? (`=` `-`? integer)?`, and "A variant has no
`= value`" becomes "A variant's `= value` is its tag (`layout.repr.tag`)".

`types.array`: "Its layout is implementation-defined unless a supported extern
representation is specified" becomes "Element `i` is at `i` times the size of an
element, and nothing else about its layout is promised".

`builtin.syntax`: the list of forms gains `offset_of!(...)`. `const.expr`:
"`size_of` and `align_of`" becomes "`size_of`, `align_of` and `offset_of!`".

`ops.no-reinterpret` gains "except through the functions of `transmute.value`,
`transmute.try`, `transmute.view`, `transmute.view.mut` and
`transmute.view.try`, for types that derive it (`bytes.class`)", and
`mem.retype`'s "initialized memory cannot be retyped" gains "though it may be
viewed at another type (`transmute.view`, `transmute.view.mut`,
`transmute.view.try`)".

`trust.base` and `mod.std.trusted`: the lists of what is trusted gain "the
functions of `transmute.value`, `transmute.try`, `transmute.view`,
`transmute.view.mut` and `transmute.view.try`, and the bytes of the scalars
(`bytes.value`)".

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
`layout.repr.tag`, `layout.repr.align`). An enum of nothing and one pointer has
no tag only if the structs and tuples around the pointer have its size and
alignment, so `Option<Line>` has a tag for
`#[repr(align(64))] struct Line { p: Ptr<u32> }`.

`types.class.derive.compiler`: `IntoBytes`, `TryFromBytes` and `FromBytes` join the
classes that the compiler derives, with what `bytes.class.derive` requires.

`types.target.proofs`: "that same selected width" gains "and the target's byte order
(`bytes.order`)".

`logic.unfold.lookup` gains: "The members `bytes`, `valid` and `reads` of the
classes of `bytes.class`, which no one writes, are opened wherever the fields of
their type are visible (`bytes.value`)".

`logic.hole.laws` (RFC 0084): "gains six rules" becomes "gains eight rules", the
last two being those of `transmute.proof`. RFC 0104's list of steps names
`logic.hole.laws` and stays as it is.
