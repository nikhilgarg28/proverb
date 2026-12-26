# RFC 0111: Fixed layouts and transmute

- **Status:** proposed
- **Issue:** issues/repr-and-transmute.md
- **Supersedes:** none

## Summary

A type can promise where its bytes are, with `#[repr(..)]`. A type can
promise which bytes are its values, with a derive. Two types that make both
promises can be converted by reading the bytes of one as the other:
`transmute`. The compiler checks the sizes, the caller proves that the
bytes are a value of the target, which the compiler finds by itself when
every run of bytes is one, and no unsafe code is involved.

This is the second phase that RFC 0082 planned. It adds rules and changes
the text of `trust.layout`, `mem.layout` and `types.struct`. It also corrects
`fn.contract.determined` (RFC 0003), which kept a type parameter that a contract
names from being inferred. It depends on
proofs computing the size and alignment of every concrete type, which the
owner chose on 2026-12-23 and which RFC 0112, now accepted, specifies.

PR 600, a draft, builds its `align(..)` with `const` parameters, for a block of
bytes with a size and an alignment. Nothing else in it has been built or run.
Its choices are T1 to T11 in the issue, and the text below takes the owner's
answers. The rules are in
[chapter 111](../../spec/111-proposed-fixed-layouts.md).

## Motivation

A packet arrives as eight bytes. Today a program must build the header
field by field:

```proverb
let id = u32::from_ne_bytes([p[4], p[5], p[6], p[7]]);
let h = Header { kind: [p[0], p[1]], len: [p[2], p[3]], id };
```

For a header that costs little. For a page of table rows, an array of
samples or a memory-mapped index, it is a copy of the whole thing where the
machine needs none. In Rust these programs use `transmute` or a crate such
as `zerocopy`, because the compiler cannot see that the bytes are valid. In
Proverb that can be a fact.

Nothing states it today. A struct's fields may be anywhere in it
(`trust.layout`). Proofs know nothing about a value's bytes (`mach.value`).
`extern struct` has C's layout, but it exists to cross to C: it must be
`Copy`, cannot be generic, cannot hold a proof, and its public form is
published in a C header.

## Design

### What it looks like

```proverb
#[repr(C)]
#[derive(Copy, FromBytes, IntoBytes)]
struct Header { kind: [u8; 2], len: [u8; 2], id: u32 }

fn read(packet: [u8; 8]) -> Header {
    packet.transmute()      // any 8 bytes are a Header, so nothing to write
}

fn write(h: Header) -> [u8; 8] {
    h.transmute()           // Header has no padding, so every byte is data
}
```

The target comes from the context, as it does for Rust's `into`, or is written:
`packet.transmute<Header>()`.

`transmute` always owes a proof that the bytes are a value of the target.
For `Header` the compiler finds it. `bool` has two values and 256 possible
bytes, so the caller must know something, or ask at run time:

```proverb
fn known(n: u8) -> bool
    needs(@(n < 2))
{
    n.transmute()
}

fn asked(n: u8) -> Option<bool> {
    match n.try_transmute<bool>() {
        Ok(b) => Some(b),
        Err(_) => None,
    }
}
```

### Fixing a layout (`layout.repr`)

`#[repr(..)]` stands before a struct, an enum or a union, at most once.

| Written | On | Promise |
|---|---|---|
| `repr(C)` | a struct or a union | C's layout for the target |
| `repr(transparent)` | a struct | the layout and the calling convention of its one field with bytes |
| `repr(u8)` and the other integer types of at most 64 bits | an enum whose variants have no bytes besides the tag | the size, alignment and values of that integer |
| `repr(C, u8)` and the others | an enum | the tag, then a C union of the variants, each a C struct |
| `repr(align(N))`, alone or with `C` | a struct | an alignment of at least `N`, a number, a constant or a const parameter |

Logical fields take no space, so they count for none of this:

```proverb
#[repr(transparent)]
struct Even { n: u32, h: @(n % 2 === 0) }     // passed and stored as a u32
```

**A type with no `repr`** keeps the promise it has today, its size and
alignment on the target and nothing about the inside. Tuples are such
types. An array `[T; N]` places element `i` at `i * size_of<T>()`, as
`mem.layout` says of cells, whatever `T` is.

**C's layout** places fields in declaration order, each at the next
multiple of its alignment, and rounds the size up to the largest
alignment. A field's alignment comes from the target: a `u64` in a struct
is aligned to 4 on 32-bit x86 Linux and to 8 on x86-64, so
`struct { a: u8, b: u64 }` has 12 bytes on one and 16 on the other. A
scalar's alignment is therefore part of the target's description, checked
against its C compiler where there is one, and never computed from the
scalar's size.

The compiler on main computes it from the size, in the rule its backends
share and in the Lean model, so its rule gives that struct 16 bytes on both
targets. PR 546 corrects this for every type, with a `repr` or without, on the
branch of PR 463.

A field of a `repr(C)` struct may be of a type with no `repr`. Its size and
alignment are known, so the fields after it have known offsets, and nothing
is promised about its inside.

**`extern struct`** has the layout of `repr(C)`. It also keeps what it
means today: its values may cross to C, so it must satisfy
`trust.abi.values`, and a public one is published in the package's header.
`#[repr(C)]` alone asks for none of that. Writing both is an error, since
the first already says the second.

**`Option<Ptr<T>>`** is promised to be a nullable C pointer (`types.ptr`,
`trust.layout`): the size and alignment of a pointer, with `None` as null. PR
521 builds this for every enum of two variants where one has no bytes and the
other is a single `Ptr<T>`, and RFC 0112 states its size. It is part of the
layout of an enum with no `repr`. A pointer inside a struct with `align(N)` does
not count, since the struct is larger than the pointer. An enum that names its
tag with a `repr` always stores the tag, whatever its variants hold. The size of
`Option<T>` for a type parameter `T` is not known, since it depends on whether
`T` is a pointer.

**`offset_of!(S, f)`** is the offset of field `f`, a `usize` at run time
and its number in a proof, for a field with bytes of a struct with a fixed
layout. On any other type it is an error that names `repr(C)`.

### An enum's tag (`layout.repr.tag`)

```proverb
#[repr(u8)]
#[derive(Copy, TryFromBytes, IntoBytes)]
enum Kind { Data = 1, Ack = 4, Reset }        // 1, 4 and 5
```

A variant may give its tag as an integer literal. One that does not is one
more than the variant before it, and the first is 0. Two variants with one
value, and a value outside the integer type, are errors. Writing a tag
value needs a `repr` with an integer type.

An enum with payloads names its tag with `repr(C, u8)`. The meaning is
Rust's: a C struct of the tag and a C union, whose members are C structs of
each variant's payload.

```proverb
#[repr(C, u8)]
enum Shape { Dot, Line(u32), Box(u16, u16) }  // tag at 0, every payload at 4, 8 bytes
```

Rust's other form, a primitive `repr` on an enum with payloads, starts each
payload right after the tag and lays the same enum out differently. It is
rejected here with a message that names `repr(C, u8)`. `repr(C)` alone on
an enum is rejected too: its size is whatever the target's C compiler
picks, `int` on most and one byte on some.

### Which bytes are values (`bytes.class`)

Three classes of `foundation::mem`, derived by the compiler as `Copy` is, say how
a type's values relate to its bytes. They have the names and the meaning of
the traits of Rust's `zerocopy`.

| Class | Promise | Holds for |
|---|---|---|
| `IntoBytes` | every byte of every value is data | integers, floats, `bool`, `char`, tag-only enums |
| `TryFromBytes` | which bytes are values is known | the types above, and enums with a `repr` |
| `FromBytes` | every run of bytes of the right length is a value | integers and floats |

An array has each class its element has. A struct or an enum has one only
when its declaration derives it. The compiler checks the derive, and no
implementation can be written by hand:

- the type has a `repr`, or is an `extern struct`. A struct with `align(N)` alone
  has at most one field with bytes, since the order of two is not promised;
- each field has the class, also one with no bytes: a `struct Token { seal: () }`
  that only its module makes must not come out of nothing;
- there is no logical field, no `Drop`, and the type is not `!Discard`;
- for `IntoBytes`, there is no padding on the target, and an enum has no
  payload. A generic struct must have none for any argument, so its fields with
  bytes all have one type and it has no `align(N)`.

So these have none of the three: a type with no `repr`, a union (its tag is
logical), a pointer or function pointer or anything holding one, and a
type holding a proof or a permission.

The derive is a decision of the type's author, because it lets anyone make
a value from bytes without going through the type's functions:

```proverb
pub struct File { fd: i32 }          // only this file makes one, from open()
```

If `File` could be transmuted from an `i32` because its bytes fit, any
module could make a `File` that `open` never returned, and the trusted C
declarations that take a `File` rely on that not happening.

### What proofs know (`bytes.value`)

Each class has logical members, which the type fixes:

```proverb
pub trait IntoBytes {
    logic fn bytes(x: Snap<Self>) -> List<Snap<u8>>;              // first byte first
}
pub trait TryFromBytes {
    logic fn valid(b: List<Snap<u8>>) -> Prop;                    // these bytes are a value
    logic fn reads(b: List<Snap<u8>>, x: Snap<Self>) -> Prop;     // these bytes are the value x
}
pub trait FromBytes: TryFromBytes {
    logic fn any(b: List<Snap<u8>>, n: @(len(b) === layout_size<Self>())) -> @(Self::valid(b));
}
```

| Type | `valid(b)`, for a `b` as long as the type | `reads(b, x)` |
|---|---|---|
| an integer | always | `x` is the number, in the target's byte order (`from_ne_bytes`) |
| a float | always | `x` is the float with those bits |
| `bool` | the byte is 0 or 1 | `x` is `false` or `true` |
| `char` | the four bytes are a Unicode scalar value | `x` is that `char` |
| `[T; N]` | each element's bytes are valid | each element is read from its bytes |
| a struct | each field's bytes, at its offset, are valid; padding may be anything | each field is read from its bytes |
| an enum | the tag is a variant's, and that variant's payload is valid | `x` is that variant with that payload |

`reads` is a relation and not a function from bytes to a value. A logic fn is
total, and RFC 0112 gives a type over the size limit the layout of a type
with no bytes, so a function would have to name a value for the empty list
there. As a relation it holds of every value of such a type, and only the
law that two values read from the same bytes are equal asks that the type
fits, as `layout_fits<T>()`.

For a type with both `IntoBytes` and `TryFromBytes`, `x` is read from `bytes(x)`, and
from no other list. These speak of snapshots, which keep every bit of a float.
The models of two NaNs are the same.

A hole does not open these members. A program opens one with `unfold!` where
the fields of the type are visible, or uses the laws in `foundation::mem`, one of
which says which number an integer's bytes are.

Byte order is a fact about the target, as pointer width is
(`types.target.proofs`). A proof that `[1, 0, 0, 0]` reads as the `u32` 1
checks on a little-endian target and fails on a big-endian one. Code that
must mean the same on both stores `[u8; 4]` and uses `from_le_bytes`.

This makes the order of a scalar's bytes in memory part of what a backend
promises. Where the C compiler has no 128-bit integer, the C backend uses a
struct of two `u64`, today with the high half first on every target. Its
fields must follow the target's byte order before a `u128` has any of the
three classes.

### Transmute (`transmute.value`)

```proverb
// methods of `IntoBytes`; `Self` is the type converted from
fn transmute<B: TryFromBytes>(self) -> (b: B)
    needs(@(layout_size<Self>() === layout_size<B>()), @(B::valid(Self::bytes(snap!(self)))))
    gives(@(B::reads(Self::bytes(snap!(self)), snap!(b))));

fn try_transmute<B: TryFromBytes>(self) -> (r: Result<B, Self>)
    needs(@(layout_size<Self>() === layout_size<B>()))
    gives(..);       // `Ok` of the value of the bytes, or `Err(self)` where they are not valid
```

The target is written at the call or comes from its context (choice T9):

```proverb
let x: f32 = n.transmute();        // from the binding
let x = n.transmute<f32>();        // written
let x = n.transmute();             // reject, if no later use says which type
```

Today the compiler refuses the first line. `B` is in the contract and in no
parameter, and `fn.contract.determined` (RFC 0003) says that such a parameter
is never taken "from an expected type". Without its contract, the same method
checks. The rule is there so that the permissions and proofs a caller happens
to hold never choose what an entry of `needs` or `gives` means. A type that the
program has written, at the call or where the result goes, is not such a
choice, and the owner did not mean the rule to refuse it. So the words are
corrected, for every function and for logical parameters too:

- a parameter that the call leaves out is inferred as if there were no contract,
  with the same defaults, and the types of the entries follow from it;
- what is inferred names only what is in scope at the call. A lifetime that a later
  `using` block opens cannot be the one a call before it meant;
- the permissions and proofs in scope still never fix one, even if only one would
  fit.

A `parse` or a `collect` that promises something about its result gains by this
as well. One recorded example expects the refusal,
`litmus-packages/fn-determined/expected-result-does-not-fix.reject.json`, and
two tests of the compiler read it. The build replaces it by
`litmus/fn-contract/result-index-from-context.accept.prvb`.

An inferred target follows the context when that changes. If a field goes from
`f32` to `i32`, `Sample { level: n.transmute() }` still checks, and gives
another number. In Rust the same slip can be undefined behavior. Here it can
only be a wrong number, and code that depends on which can write the type
or prove a fact about the result.

`transmute` is the only primitive, and every call owes the same two proofs.
The result has the bits of the receiver: `transmute` of the `u32` 1 is the `f32`
1.4e-45, as with `f32::from_bits`, and a pattern that is a NaN gives a NaN.

`try_transmute` tests the bytes, with a test the compiler generates from
the table above, and gives the value back when they are not valid. Both
consume the receiver and run no destructor, and there is none to run.

A size that differs is reported at the call with both sizes and the
target. In generic code the sizes of the two types are unknown, and the
function passes the requirement on to its caller.

Some equations hold in generic code but do not follow by computing. The
library proves these as lemmas, each with the size limit of
`mach.value.size` where it is needed:

- `[T; N]` and `[U; N]` have one size when `T` and `U` have one size and one
  alignment;
- `[T; N]` is `N` times as large as `T`.

A `repr(transparent)` struct has the layout of its field by definition, so
its size needs no lemma, for a type parameter as well.

### Finding the proof (`transmute.proof`)

The second proof is usually left out, and a hole finds it (T8). A hole
opens no definition and calls no lemma (`logic.hole.narrow`), so
`logic.hole.laws` gains two steps. They are of the kind it has: evidence that a type
has a trait lets the hole use that trait's law.

1. A goal `B::valid(A::bytes(x))`, where `B` has `FromBytes` evidence, holds when
   the sizes of `A` and `B` are equal (by `B::any`). That is the first proof the call
   owes. The evidence may be a bound, so generic code writes nothing either.
2. The same goal, where `B` is `bool`, `char` or an enum whose `repr` is an integer
   type alone, and `A` is the integer type of its tag, holds when the
   condition on the number does: `n < 2` for `bool`, and `n === 1 ||
   4 <= n && n <= 5` for `Kind` above. The derive writes the condition, with one
   part for each run of tags, and proves the law.

```proverb
let x: f32 = n.transmute();                         // step 1
let k: Kind = 4u8.transmute();                      // step 2, then `compute`
fn known(n: u8) -> bool needs(@(n < 2)) { n.transmute() }    // step 2, then the fact
```

Both meet the two conditions of RFC 0104: the goal says which law, and what
is left is one other goal, proved once. That RFC's list of steps names
`logic.hole.laws` already. They run only on a goal whose head is `valid`, so any
other goal costs one comparison more. For the rest, such as `[u8; 2]` to a struct of
two `bool`s, the caller writes the proof from the laws of the parts, or
uses `try_transmute`.

### Viewing a borrow at another type (`transmute.view`)

```proverb
// methods of `IntoBytes`
fn view<B: TryFromBytes>(&self) -> (b: &B)
    needs(@(layout_size<Self>() === layout_size<B>()), @(layout_align<B>() <= layout_align<Self>()),
          @(B::valid(Self::bytes(snap!(self)))));

fn view_mut<B: IntoBytes + FromBytes>(&mut self) -> (b: &mut B)
    where Self: FromBytes
    needs(@(layout_size<Self>() === layout_size<B>()), @(layout_align<B>() <= layout_align<Self>()));
```

Both are accessors (`fn.accessor`): the view borrows the receiver, and nothing
is copied. `view` owes the proof that `transmute` owes. `view_mut` needs all
four promises instead, because what is written through `b` is read back as a
`Self`: bytes that the write leaves as padding would not be data. When the loan
ends, the viewed place holds the value of the bytes left in `b`. `view_slice`
and `view_slice_mut`, methods of a slice `[A]`, do the same and give a `[B]`,
when the size of `B` divides the size of `A`. Any bytes must be a value of `B`
there, so that no proof speaks of every element of a slice.

In the machine model a view is a part of the viewed place, as a field is. A
read through it reads the place at its own type and converts the value, and a
write writes back the value with the new bytes. Memory keeps its record of the
place's own type, so no rule of the model changes. The branch of PR 463 has
the Lean proofs for this (`lean/Proverb/Machine/Reinterpret.lean`).

The alignment is compared between types, because no proof can speak of a
borrow's address (`mem.no-local-ptr`). A buffer that will be viewed as
aligned data says so in its type:

```proverb
#[repr(C, align(8))]
#[derive(FromBytes, IntoBytes)]
struct Page { bytes: [u8; 4096] }

fn rows(p: &Page) -> &[Row; 256] { p.view() }          // Row: 16 bytes, alignment 8
```

A slice from a mapped file has the type `[u8]`, whose alignment is 1, though
its address may well be a multiple of 8. `try_view` tests the address, the
length and the bytes at run time, and gives `None` when one does not fit. A
`None` proves nothing. It is a method of `Ref<k, [u8]>` of `std::lifetime` and
gives a `Ref`, since an `Option` cannot hold a borrow:

```proverb
fn try_view<B: TryFromBytes>(self) -> (r: Option<Ref<k, B>>)
    needs(&Alive<k>);
```

Reusing a heap cell at another type is a `take`, a `transmute` and an
`init` through an empty `Grant` whose size and alignment match. A single
step for it belongs with `Grant`, after the Heap lands.

### Alignment, and no `packed` (`layout.repr.align`)

`repr(align(N))` raises a struct's alignment to `N`, a power of two up to
2^28, and rounds its size up to it. It never lowers one. Rust allows 2^29, which
GCC refuses, so a program would build with some backends and not with C.

`N` is a number, a constant or a const parameter of the struct, so one
struct serves for every alignment:

```proverb
#[repr(align(ALIGN))]
struct Block<const N: usize, const ALIGN: usize> { bytes: [u8; N] }     // Block<4096, 16>
```

A const parameter can be given a number that is no alignment, as in
`Block<4096, 100>`. A layout has to be defined there too, since a proof may name
the type. A proof sees the struct as if it had no `align`, and a program that
has such a type at run time is not built, as with a type over the size limit. So
generic code knows nothing of the alignment of a `Block<N, A>`. It asks its
caller for `layout_align<Block<N, A>>() === A`, which computes once `A` is a
number. The derive of `IntoBytes` refuses a struct with a const parameter in
`align`, since the bytes after the last field depend on it.

`packed` is not provided. A borrow of a packed field would be unaligned, so
every rule about borrowing a field would need an exception. A format with
unaligned numbers is described with bytes, which also states its byte
order:

```proverb
#[repr(C)]
#[derive(Copy, FromBytes, IntoBytes)]
struct Record { flag: u8, count: [u8; 4] }    // 5 bytes, alignment 1
let n = u32::from_be_bytes(r.count);
```

### What is trusted

| Trusted | Checked by |
|---|---|
| The layout rule, now with `repr`, that both proofs and backends use | one definition in Lean, compared with each backend's layout on every target; the C backend asserts the size, alignment and offsets of every type it lays out |
| `bytes`, `valid` and `reads` for the scalars | the round-trip laws in Lean; runs on a little-endian and a big-endian target |
| `transmute` | one Lean theorem: when `valid` holds of the source's bytes, `decode` of `encode` (`mach.value`) is defined and is the value stated |
| `view`, `view_mut`, `try_view` and their slice forms | the same theorem at a borrowed place |

The members of a struct, an array and an enum are definitions built from
those of their parts, and their laws are proved, not assumed.

### Compile time

A derive is one pass over the declaration's fields, done once per type. A
layout is computed once per type and target. `bytes`, `valid` and `reads`
are sealed logic fns, generated only when a proof names them, so a call of
`transmute` to a `FromBytes` type costs one comparison of two numbers and one
lookup of the trait. That is an expectation and has not been measured. A
program that uses none of this pays nothing. No proof unfolds an array byte
by byte unless it asks to.

## Rules

| Rule | Examples |
|---|---|
| `layout.repr` | `litmus/layout-repr/align-by-own-size.reject.prvb`, `litmus/layout-repr/align-no-bytes.reject.prvb`, `litmus/layout-repr/align-not-a-power.reject.prvb`, `litmus/layout-repr/align-too-large.reject.prvb`, `litmus/layout-repr/c-struct.accept.prvb`, `litmus/layout-repr/c-union.accept.prvb`, `litmus/layout-repr/enum-c-alone.reject.prvb`, `litmus/layout-repr/enum-parameter-without-c.reject.prvb`, `litmus/layout-repr/enum-payload-without-c.reject.prvb`, `litmus/layout-repr/enum-without-variants.reject.prvb`, `litmus/layout-repr/offset-without-repr.reject.prvb`, `litmus/layout-repr/on-extern-struct.reject.prvb`, `litmus/layout-repr/packed.reject.prvb`, `litmus/layout-repr/transparent-two-fields.reject.prvb`, `litmus/layout-repr/transparent-two-parameters.reject.prvb`, `litmus/bytes-class/extern-struct.accept.prvb`, `litmus-packages/layout-repr/enum-tag-sizes.accept.json`, `litmus-packages/layout-repr/repr-in-implementation.reject.json`, `litmus-packages/layout-repr/repr-in-spec.accept.json` |
| `layout.repr.c` | `litmus/layout-repr/c-offset-is-padded.reject.prvb`, `litmus/layout-repr/c-struct.accept.prvb`, `litmus/layout-repr/c-union.accept.prvb` |
| `layout.repr.transparent` | `litmus/layout-repr/transparent-generic.accept.prvb`, `litmus/layout-repr/transparent-two-fields.reject.prvb`, `litmus/layout-repr/transparent-two-parameters.reject.prvb` |
| `layout.repr.tag` | `litmus/layout-repr/enum-payload-without-c.reject.prvb`, `litmus/layout-repr/enum-tag-is-stored.accept.prvb`, `litmus-packages/layout-repr/enum-tag-out-of-range.reject.json`, `litmus-packages/layout-repr/enum-tag-repeated.reject.json`, `litmus-packages/layout-repr/enum-tag-sizes.accept.json`, `litmus-packages/layout-repr/enum-tag-without-repr.reject.json`, `litmus-packages/layout-repr/union-tag.reject.json`, `litmus-packages/transmute/enum-signed-tag.accept.json`, `litmus-packages/transmute/enum-tag.accept.json`, `litmus-packages/transmute/enum-tags-to-the-end.accept.json` |
| `layout.repr.align` | `litmus/layout-repr/align-by-own-size.reject.prvb`, `litmus/layout-repr/align-by-parameter.accept.prvb`, `litmus/layout-repr/align-inside-option.accept.prvb`, `litmus/layout-repr/align-no-bytes.reject.prvb`, `litmus/layout-repr/align-not-a-power.reject.prvb`, `litmus/layout-repr/align-parameter-not-a-power.reject.prvb`, `litmus/layout-repr/align-parameter-unknown.reject.prvb`, `litmus/layout-repr/align-raises.accept.prvb`, `litmus/layout-repr/align-too-large.reject.prvb`, `litmus/layout-repr/packed.reject.prvb`, `litmus/bytes-class/align-parameter-padding.reject.prvb`, `litmus/transmute/view-page.accept.prvb`, `litmus-packages/layout-repr/repr-in-spec.accept.json` |
| `layout.offset` | `litmus/layout-repr/c-struct.accept.prvb`, `litmus/layout-repr/offset-of-a-proof.reject.prvb`, `litmus/layout-repr/offset-without-repr.reject.prvb` |
| `bytes.class` | `litmus/bytes-class/bool-field-any-bytes.reject.prvb`, `litmus/bytes-class/bool-field.accept.prvb`, `litmus/bytes-class/plain-struct.accept.prvb`, `litmus/bytes-class/without-derive.reject.prvb`, `litmus/transmute/generic-some-bytes.reject.prvb` |
| `bytes.class.derive` | `litmus/bytes-class/align-parameter-padding.reject.prvb`, `litmus/bytes-class/bool-field-any-bytes.reject.prvb`, `litmus/bytes-class/bool-field.accept.prvb`, `litmus/bytes-class/drop.reject.prvb`, `litmus/bytes-class/enum-payload-into.reject.prvb`, `litmus/bytes-class/extern-struct.accept.prvb`, `litmus/bytes-class/generic-aligned.reject.prvb`, `litmus/bytes-class/generic-one-type.accept.prvb`, `litmus/bytes-class/generic-padding.reject.prvb`, `litmus/bytes-class/generic-without-bound.reject.prvb`, `litmus/bytes-class/padding-from.accept.prvb`, `litmus/bytes-class/padding-into.reject.prvb`, `litmus/bytes-class/payload-proof.reject.prvb`, `litmus/bytes-class/plain-struct.accept.prvb`, `litmus/bytes-class/pointer-field.reject.prvb`, `litmus/bytes-class/proof-field.reject.prvb`, `litmus/bytes-class/without-repr.reject.prvb`, `litmus/bytes-class/written-by-hand.reject.prvb`, `litmus-packages/bytes-class/token-field.reject.json` |
| `bytes.value` | `litmus/bytes-class/byte-order.accept.prvb`, `litmus/bytes-class/padding-from.accept.prvb`, `litmus/bytes-class/round-trip-over-limit.reject.prvb`, `litmus/bytes-class/round-trip.accept.prvb`, `litmus/bytes-class/same-model-same-bytes.reject.prvb`, `litmus/transmute/two-bools-by-hand.accept.prvb`, `litmus-packages/transmute/enum-value.accept.json` |
| `bytes.order` | `litmus/bytes-class/byte-order-other.reject.prvb`, `litmus/bytes-class/byte-order.accept.prvb` |
| `transmute.value` | `litmus/bytes-class/without-derive.reject.prvb`, `litmus/transmute/bool-unknown.reject.prvb`, `litmus/transmute/generic-size-unknown.reject.prvb`, `litmus/transmute/int-to-float.accept.prvb`, `litmus/transmute/packet.accept.prvb`, `litmus/transmute/sizes-differ.reject.prvb`, `litmus/transmute/target-from-context.accept.prvb`, `litmus/transmute/target-not-fixed.reject.prvb`, `litmus-packages/transmute/enum-value.accept.json` |
| `transmute.try` | `litmus/transmute/try-bool.accept.prvb`, `litmus/transmute/try-sizes-differ.reject.prvb` |
| `transmute.proof` | `litmus/transmute/bool-known.accept.prvb`, `litmus/transmute/bool-unknown.reject.prvb`, `litmus/transmute/char-above-surrogates.accept.prvb`, `litmus/transmute/char-known.accept.prvb`, `litmus/transmute/char-surrogate.reject.prvb`, `litmus/transmute/enum-tags-in-a-row.accept.prvb`, `litmus/transmute/generic-any-bytes.accept.prvb`, `litmus/transmute/generic-some-bytes.reject.prvb`, `litmus/transmute/int-to-float.accept.prvb`, `litmus/transmute/packet.accept.prvb`, `litmus/transmute/signed-to-bool.reject.prvb`, `litmus/transmute/two-bools-by-hand.accept.prvb`, `litmus/transmute/two-bools.reject.prvb`, `litmus-packages/transmute/enum-not-a-tag.reject.json`, `litmus-packages/transmute/enum-signed-tag.accept.json`, `litmus-packages/transmute/enum-tag.accept.json`, `litmus-packages/transmute/enum-tags-to-the-end.accept.json` |
| `transmute.view` | `litmus/transmute/view-holds-the-place.reject.prvb`, `litmus/transmute/view-over-limit.reject.prvb`, `litmus/transmute/view-page.accept.prvb`, `litmus/transmute/view-slice.accept.prvb`, `litmus/transmute/view-unaligned.reject.prvb` |
| `transmute.view.mut` | `litmus/transmute/view-mut-bool.reject.prvb`, `litmus/transmute/view-mut-row.accept.prvb` |
| `transmute.view.try` | `litmus/transmute/view-try-none.reject.prvb`, `litmus/transmute/view-try.accept.prvb` |
| `types.struct` | `litmus/layout-repr/c-struct.accept.prvb`, `litmus/layout-repr/offset-without-repr.reject.prvb` |
| `types.array` | `litmus/transmute/view-page.accept.prvb`, `litmus/transmute/two-bools-by-hand.accept.prvb`, `litmus/transmute/view-unaligned.reject.prvb` |
| `syntax.attr` | `litmus/layout-repr/c-struct.accept.prvb`, `litmus/layout-repr/packed.reject.prvb` |
| `syntax.data` | `litmus-packages/layout-repr/enum-tag-sizes.accept.json`, `litmus-packages/layout-repr/enum-tag-without-repr.reject.json` |
| `builtin.syntax` | `litmus/layout-repr/c-struct.accept.prvb`, `litmus/layout-repr/offset-without-repr.reject.prvb` |
| `const.expr` | `litmus/layout-repr/c-struct.accept.prvb`, `litmus/layout-repr/offset-of-a-proof.reject.prvb` |
| `ops.no-reinterpret` | `litmus/transmute/view-page.accept.prvb`, `litmus/bytes-class/without-derive.reject.prvb` |
| `mem.retype` | `litmus/transmute/view-page.accept.prvb`, `litmus/bytes-class/pointer-field.reject.prvb` |
| `trust.base` | `litmus/transmute/packet.accept.prvb`, `litmus/bytes-class/without-derive.reject.prvb` |
| `mod.std.trusted` | `litmus/transmute/packet.accept.prvb`, `litmus/bytes-class/without-derive.reject.prvb` |
| `trust.layout` | `litmus/layout-repr/c-struct.accept.prvb`, `litmus/layout-repr/offset-without-repr.reject.prvb` |
| `mem.layout` | `litmus/layout-repr/c-struct.accept.prvb`, `litmus/layout-repr/c-offset-is-padded.reject.prvb` |
| `mach.value` | `litmus/transmute/packet.accept.prvb`, `litmus/bytes-class/without-derive.reject.prvb` |
| `mach.value.size` | `litmus-packages/layout-repr/enum-tag-sizes.accept.json`, `litmus/layout-repr/align-raises.accept.prvb`, `litmus/layout-repr/align-inside-option.accept.prvb`, `litmus/layout-repr/align-by-parameter.accept.prvb`, `litmus/transmute/sizes-differ.reject.prvb`, `litmus/transmute/view-over-limit.reject.prvb` |
| `types.class.derive.compiler` | `litmus/bytes-class/plain-struct.accept.prvb`, `litmus/bytes-class/padding-into.reject.prvb` |
| `types.target.proofs` | `litmus/bytes-class/byte-order.accept.prvb`, `litmus/bytes-class/byte-order-other.reject.prvb` |
| `logic.unfold.lookup` | `litmus/transmute/two-bools-by-hand.accept.prvb`, `litmus/transmute/two-bools.reject.prvb` |
| `fn.contract.determined` | `litmus/fn-contract/default-after-context.accept.prvb`, `litmus/fn-contract/inferred-from-a-later-use.accept.prvb`, `litmus/fn-contract/needed-permission-from-context.accept.prvb`, `litmus/fn-contract/result-index-from-context.accept.prvb`, `litmus/fn-contract/result-type-from-context.accept.prvb`, `litmus/fn-contract/inferred-from-a-later-block.reject.prvb`, `litmus/fn-contract/result-index-not-from-scope.reject.prvb`, `litmus/transmute/target-from-context.accept.prvb`, `litmus/transmute/target-not-fixed.reject.prvb` |
| `fn.contract.determined.gives` | `litmus/fn-contract/result-index-from-context.accept.prvb`, `litmus/fn-contract/result-type-from-context.accept.prvb`, `litmus/fn-contract/result-index-not-from-scope.reject.prvb` |
| `fn.contract.find` | `litmus/fn-contract/needed-permission-from-context.accept.prvb`, `litmus/fn-contract/result-index-not-from-scope.reject.prvb` |
| `logic.hole.laws` | `litmus/transmute/bool-known.accept.prvb`, `litmus/transmute/two-bools.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `repr` and tag values are new in declarations. The derives are part of a type's public interface: removing one, or changing the fields of a type that has one, breaks clients. |
| Contracts, logic and proofs | For every function, a call may leave out a parameter that its contract names, where the result's expected type or use gives it. Three classes with logical members, and two steps of `logic.hole.laws` that run only on a goal `B::valid(..)`. |
| Ownership and permissions | A transmuted type holds no permission and is never linear, so `transmute` neither makes nor loses one. A view is an ordinary loan. |
| Erasure and runtime behavior | `transmute` is a copy of bytes, usually none. The C backend emits `memcpy`, and must be compiled with `-fno-strict-aliasing` for the views. |
| Modules, compilation and caching | A layout depends on the target, so a cached proof about one does too (`types.target.proofs`). |
| C interoperability | `extern struct` keeps its rules. Which types may cross to C is unchanged: a `repr(u8)` enum still may not be a parameter of a function C calls, since C could pass a tag that is no variant. RFC 0115 proposes `extern enum`, which may cross and has the layout that `layout.repr` gives it. |
| Diagnostics | New errors: a `repr` that does not fit its declaration, a derive a type cannot have, two types of different sizes. Each names the field or the sizes. |
| Trust model and Lean model | The table above. |

## Alternatives

- **Only `extern struct`.** It would have to stop meaning that a type may
  cross to C, or proofs about layout would be limited to `Copy` types with
  no logical fields.
- **Any type whose bytes fit.** Fewer derives, but it lets any module make
  a value of a type whose fields it cannot see. A rule that every field
  must be visible at the call would prevent that, but generic code cannot
  state it, and it would make a type's layout public by accident.
- **A second function without the proof**, for types that any bytes are a
  value of. Such a call would need no proof search. There would be two names
  for one operation, and the owner preferred that every `transmute` owe the
  same proof, usually found by the compiler (T3).
- **Both types at every call**, `transmute<u32, f32>(n)`, with RFC 0003 as it is.
  Changing a declared type elsewhere could not change what a call does. Rust's
  Clippy asks for both types for that reason, where a slip can be undefined
  behavior.
- **A method whose target is always written**, `n.transmute<f32>()`, with RFC 0003
  as it is. It repeats a type that the binding or the signature next to it
  often has.
- **The target as a parameter of the trait**, as in Rust's `Into<T>`. RFC 0003
  allows inferring that today. It would need one implementation for every pair of
  types, which RFC 0044 refuses, and a call could not write the target.
- **The definition of `valid` opened by a hole**, in place of the two steps. A
  hole opens no definition, and for a page of bytes the opened form would be
  as long as the page.
- **Bytes that may be uninitialized or part of a pointer.** The machine
  model has them, and `valid` could be stated over them. It would admit
  copying a padded struct to another of the same shape, or one struct of
  pointers to another. Field-by-field code does both, and proofs about
  `u8` stay simpler. The contracts above do not prevent adding it later.
- **Transmuting a type with proofs, supplying the proof beside it.** The
  runtime part can be transmuted and the struct written with its proof.

## Prior art

Rust fixes layouts with the same attributes, whose meaning is taken from
its [reference](https://doc.rust-lang.org/reference/type-layout.html). Its
`mem::transmute` checks only sizes and leaves the rest to the programmer.
[`TransmuteFrom`](https://doc.rust-lang.org/std/mem/trait.TransmuteFrom.html),
still unstable, has the compiler compare two layouts and lets the
programmer assume what it cannot show.
[`zerocopy`](https://docs.rs/zerocopy) derives per-type traits and is the
closest: this RFC takes its names, replaces its run-time validity check by
a proof where the caller has one, and states which value results.

## Unresolved questions

None. The build, in order:

1. Done: scalar alignments from the target (PR 546, merged into the branch
   of PR 463). `u64` is aligned to 4 on i686 and `u128` to 8 on s390x, for
   proofs and for every backend. It needed none of the choices above.
2. `repr`, tag values and `offset_of!`, in Lean first and then in the
   backends and the proof rule, with the front end. `align(..)` comes first, with
   `const` parameters (PR 600).
3. The C backend's portable `u128` in the target's byte order, then the
   three classes, their derives and their logical members, with the
   round-trip laws proved in Lean.
4. The size of `Self` in a trait's logic fn, which the build of RFC 0112 refuses
   today (P0300), indexing a snapshot of an array, and calling a trait's method on
   an array.
5. The correction to `fn.contract.determined`, then `transmute` in Core and the
   backends, the two steps of a hole on top of RFC 0104's build (PR 518), and
   `try_transmute`. The check of std is timed before and after the steps.
6. The views. The Lean machine model has their proofs on the branch of PR 463.
   `view_slice` can give more elements than its argument has, so it waits for slices
   that store their length at the target's width
   ([target-width-slice-lengths](../../issues/target-width-slice-lengths.md)).

It needs the computed sizes of RFC 0112. The branch that builds them has
`std::mem::representation` (`Encode`, `Decode`, `convert`) and the Heap's
`convert_at`, which build the new value through a representation the caller
chooses. They are removed if `transmute` covers their uses.

Verification: random types laid out by the Lean rule, the C compiler,
Cranelift and LLVM must agree, on 32-bit x86, 32-bit Arm and s390x too;
every accepted example runs on each backend and on the Lean interpreter.
