# 2. Types

## Runtime types

r[types.primitive]
The primitive runtime types are signed and unsigned 8-, 16-, 32-, 64-,
and 128-bit integers (`i8` through `i128` and `u8` through `u128`);
`isize`, `usize`; `bool`; the floats `f32`, `f64`; and
`char` ([text.char](15-text.md)). `str` is a built-in unsized type
([text.str](15-text.md)). A number written with a suffix, `5u8` or
`2.5f32`, has that type. One written without has the type its uses in the
function give it; where nothing in the function fixes it, an integer is an
`i32` and a float an `f64`. `usize` and `isize` have the selected
compilation target's pointer width, never the compiler host's width.
Fixed-width primitive types keep their written widths.

r[types.literal.range]
Once an integer literal's type is resolved, its mathematical value must
fit that type. The source type checker reports a value outside the range;
neither truncation nor wrapping is implicit. For a negated integer literal,
the check uses the signed value, so the minimum signed value is admitted.

r[types.float.opaque]
Floats are opaque in the logic. No proposition can speak of a float's value
beyond equality of snapshots and its bits
([ops.float.bits](06-operations.md)), and no law can be stated for float
arithmetic or comparison.

r[types.struct]
A struct has named fields. An admitted `extern struct` has C layout; an
ordinary struct has implementation-defined layout unless it has a
`repr` (`layout.repr`) ([trust.layout](11-trust-and-c.md)).
Logical fields occupy no space.
A field is visible only in the file that declares the struct unless it is
marked wider ([mod.vis](16-modules.md)).

r[types.struct.literal]
A struct literal explicitly supplies every field exactly once, including
logical values, proofs and permissions. Field shorthand supplies its named
field. An explicit `_` in a proof field is a checked proof obligation;
omission does not insert a hole. Permission fields receive owned
permissions by the ordinary transfer rules. Erasure changes neither
construction nor visibility requirements.

r[types.struct.dependent]
A field's type may mention fields declared before it in the same struct, as
type indices. A runtime field appears there as its model. A field's type may
also read the state of an earlier field that is a permission.
See [values.open](03-values-and-places.md) for what assignment then means.

```
struct VecIn<a: AllocId, T> {
    buf: Ptr<T>,
    len: usize,
    cap: usize,
    block: Block(a, buf.addr, cap * size_of<T>()),
    init:  Range<T>(buf.addr, 0, len, 1),
    spare: UninitRange<T>(buf.addr, len, cap),
}
```

r[types.enum]
An enum has variants with payloads. Its tag is stored at run time. Rust-like
`match` takes it apart.

r[types.decl.finite]
A struct, enum or union holds its runtime fields and payloads inline, so
none may hold a value of its own type except behind a pointer: following,
from a declaration, the types its runtime fields and payloads hold inline
never leads back to it. A struct or enum holds inline the arguments for
the parameters that it holds inline; arrays, slices and tuples hold
their parts inline; a pointer and a function type hold nothing inline;
logical fields and logical types hold nothing. An associated type
`<X as Tr<B..>>::N` holds inline every part of `X` and `B..`, and each
type that an implementation of `Tr` defines `N` to be holds inline, or
the trait's default for an implementation that takes it. The check runs
once over the declarations, with no instantiation, so it rejects a type
that might be finite at every use when some implementation defines an
associated type that the type holds to hold the type itself.

```
enum Chain { End, Link(u32, Chain) }       // error: Chain holds Chain
enum List { Nil, Cons(u32, Ptr<List>) }    // a pointer holds nothing inline

trait Shape { type Out; }
struct Holder<T: Shape> { out: T::Out }    // error: Holder holds Shape::Out,
impl Shape for u8 { type Out = Holder<u8>; } // which holds Holder
```

r[types.union]
A union is an enum whose tag is logical. In the logic it is the enum. At run
time no tag is stored and the value occupies the space of its largest
payload. No operation may depend on the tag at run time, so each operation
that would inspect it carries an obligation
([ops.union](06-operations.md)). A C `union` is imported as a union.

```
union Slot<T> { Empty, Full(T) }
```

r[types.tuple]
Tuples are anonymous structs with positional fields.

r[types.zero-size]
Unit and a runtime struct with no runtime payload have size zero and
alignment one, including a struct whose fields all erase or themselves
have size zero. Their fields and array elements require no payload bytes.
Zero size does not remove linear obligations, permissions or the effects
of construction, destruction and calls. The foreign-interface eligibility
rules still apply.

r[types.array]
`[T; N]` is a fixed-size array. `N` is an integer const parameter or a
literal. It is a value type, and is `Copy` when `T` is. Element `i` is at `i`
times the size of an element. Nothing else about its layout is promised.

r[types.slice]
`[T]` is a slice: a run of `T` of a length known at run time. It exists only
behind a borrow, as `&[T]` or `&mut [T]`, and is never a value. A slice's
length is the same in every version of it, and fits `usize`: a slice has at
most `usize::MAX` elements, and its snapshot says so.
A `#[repr(transparent)]` struct whose last field has type `[T]` can be
used where the slice it holds may be (`layout.repr.transparent`).

r[types.ptr]
`Ptr<T>` is a non-null pointer to a `T`. It is `Copy` and grants nothing: all
access through it needs a permission (chapter 9). `Option<Ptr<T>>` has the
layout of a nullable C pointer. There are no casts between pointers and
integers.
`Ptr::address` gives a pointer's address as a number, and `Tagged` keeps
a number beside a pointer (`ptr.tag`). Nothing makes a pointer from a number.

r[types.never]
`!` is the empty type. A function returning `!` does not return.

## Logical types

r[types.logical]
The logical types are `Int`; `Nat` (an `Int` with a proof that it is not
negative); `Prop`; a proof type `@P` for each proposition `P`; permissions;
logical function types; tuples of logical types; `Seq<A>` and the other
logical library types; snapshot types; and structs and enums declared
`Logical`.

r[types.logical.snapshot]
`Snap<T>` is the snapshot type of the runtime type `T`: the logical image
of a `T` with nothing left out. A struct, tuple or enum snapshots to its
fields' snapshots, keeping variant tags and proof fields; a slice to a
`List` of element snapshots with the proof that its length is below
`2^W` for the target's pointer width `W`, and an array `[T; N]` to that
list with the proof that its length is `N` ([core.check.bound](13-core.md): `List` is the
twin Core's prelude declares and `std::logical` declares in source); a
`char` to its scalar value with proof that it is at most `0x10FFFF`
and outside `0xD800..=0xDFFF` ([text.char](15-text.md)), and a
logical type to itself. The snapshot of
a fixed-width integer is a bounded integer type: `Snap<u16>` is `Nat16`, the
values 0 to 65535.

r[types.logical.snapshot.closed]
Snapshot types belong to the compiler. No implementation is written for a
snapshot type and nothing replaces how a type is snapshotted. A snapshot
keeps its source's field visibility: a client may hold and compare a whole
snapshot without seeing fields that are not visible to it, and code that
sees them may expose logic fns that observe them.

r[types.logical.snapshot.int]
A bounded integer type has no arithmetic or ordering operators. It has
named logic functions:

| Function | Meaning |
|---|---|
| `as_nat`, `as_int` | The mathematical value, with a proof that it is in range |
| construction from a `Nat` or `Int` and a proof of range | The bounded value |
| `cmp` | Comparison of the mathematical values |
| `wrapping_add`, `wrapping_sub`, `wrapping_mul` | Arithmetic modulo the width |
| `checked_add`, `checked_sub`, `checked_mul` | An `Option`: the result if it is representable |

`==` on a bounded integer type is fixed to mean `===`. An aggregate
snapshot has no `==`.

An unsuffixed integer numeral, or the negation of one, may be a value of a
bounded integer type. In logical code such a numeral has a numeric type
that inference fixes from its uses, as an unsuffixed runtime literal has
(`types.primitive`); a use as a bounded integer type gives it that type, in
any position and on either side of `===` or `==`, and a numeral nothing
fixes is a `Nat`, or an `Int` when negated (`types.logical`). Only the
numeral itself qualifies, through parentheses: `1 + 1` is a `Nat`. Its value
must be in the type's range, as `types.literal.range` checks a runtime
literal, at the selected target's width for `Snap<usize>` and `Snap<isize>`
(`types.target.proofs`); the negation of a numeral is not a value of an
unsigned bounded type, as at run time. A numeral is not a value of
`Snap<T>` for a type parameter `T`, nor a pattern for a bounded value. Its
meaning is the bounded value of the numeral with the proof that it is in
range, a comparison of numerals the kernel decides by evaluation. An
equality between a bounded value and a numeral holds exactly when the
value's mathematical value is that numeral, and proof search uses this
fact (`logic.hole`). The numeral gives the type no operator.

r[types.target.proofs]
For target pointer width `W`, the snapshot of `usize` has mathematical
range `0 <= n < 2^W`, and that of `isize` has range
`-2^(W-1) <= n < 2^(W-1)`. Their models are unbounded `Nat` and `Int`.
Literal checks, constants, logical contracts and proofs use that same
selected width and the target's byte order (`bytes.order`). A build checks obligations for its selected target;
a build for several targets validates each. A proof or cached artifact
is reused only when its target assumptions remain valid. Input ranges
alone do not establish that an arithmetic result fits.

r[types.logical.model]
A model is the logical value a type is reasoned about as. Every type has
exactly one. A type declares its own by implementing `Model`:

```
trait Model {
    type M: Logical;
    logic fn model(s: Snap<Self>) -> M;
}
type ModelOf<T> = <T as Model>::M;
```

`model` is total on snapshots. A model may leave representation out:
a vector's model is the sequence of its elements, with no capacity. Its
type and meaning are part of the type's public interface. The model of a
fixed-width integer is `Nat` or `Int`, of `bool` is `Bool`, of `char` is
its scalar value, a `Nat` ([text.char](15-text.md)), of a pointer is
the pointer, and of a
collection is built from its elements' models: `ModelOf<Vec<T>>` is
`Seq<ModelOf<T>>`.

r[types.logical.model.structural]
A type that does not implement `Model` has its *structural model*:

| Type | Structural model |
|---|---|
| A struct, tuple or enum | A logical struct, tuple or enum with the same field and variant names, each field its type's model. Proof fields are left out |
| An array or slice | `List` of the element type's model, of length `N` for `[T; N]` |
| A raw pointer | Its address and erased logical cell identity (`mem.cell.identity`) |
| A permission, a function pointer | `Unit` |
| A float, a union | Its snapshot |

`ModelOf<T>` for a type parameter `T` is an abstract logical type: generic
code may hold it and compare it with `===`, and no more unless a bound says
more.

r[types.logical.model.visibility]
A field of a structural model is visible where the field of the type is. A
client may hold and compare a whole model without seeing private fields.

r[types.logical.model.replace]
Implementing `Model` for a type replaces its structural model. Contracts
written against the type then mean the declared model.

r[types.logical.snapshot.perm]
The snapshot of a permission is a description, not a permission. For
`Share<C>(asset, stake)` it is the unit value, since the type says everything. For
a logical struct or enum that contains permissions, it is the same struct
or enum with each permission replaced by its snapshot; its logical fields
are kept. A snapshot can be duplicated freely and grants nothing.

r[types.logical.held]
`Held<T>` is what a value of the runtime type `T` holds: its permissions
without its data. The compiler derives it from `T`. A permission field is
kept. A primitive or pointer field holds nothing. A struct, tuple, array or
enum is taken part by part. `Held<T>` is linear if `T` is declared
`!Discard` or any part of it is linear. The declaration is an obligation of
its own: the `Held` of a type declared `!Discard` is linear even when it
holds no permission and no memory, and it is ended only where a value of
the type could be, by taking it apart where its fields are visible. A
`Held<T>` in which nothing is linear may be discarded.
`Snap<T>` and `Held<T>` are complementary: one describes the value and
grants nothing, the other grants and describes nothing.

r[types.logical.opaque]
`Lifetime`, `Asset<C>`, `CellId` and `Addr` are opaque logical types: they have equality
and no other operation visible outside the file that defines them. A
logical struct is opaque in the same way wherever none of its fields is
visible.

## Classes of types

r[types.class.default]
A struct, enum or union is *move-only* unless declared otherwise: a value of
it is used at most once by value, and may be dropped.

r[types.class.copy]
A type declared `Copy` may be used by value any number of times. All its
fields must be `Copy` and none may be a permission. A `Copy` type is `Discard` and
does not implement `Drop`: declaring a type `Copy` and `!Discard`, or
`Copy` with a `Drop` implementation, is an error, and so is a parameter
bounded both `Copy` and `?Discard`.

r[types.class.discard]
`Discard` is the class of types whose values may go out of scope without
being consumed. A type has it unless its declaration says `!Discard`. A
type without it is called *linear*: each value of it must be used exactly
once by value, which in the end means being taken apart by a pattern where
its fields are visible, or being passed to something that does so.

r[types.class.discard.fields]
A struct or enum with a field of a linear type must do one of two things:
declare itself `!Discard`, or implement `Drop` and consume those fields
there ([values.drop.discharges](03-values-and-places.md)). Doing neither is
an error at the declaration, and so is doing both. Linearity is never
inferred from fields.

r[types.class.discard.param]
A field whose type is a parameter marked `?Discard`
([types.param.discard](#type-parameters)) does not count as linear for
`types.class.discard.fields`. A type with such a field, not declared
`!Discard`, is `Discard` for exactly the instantiations in which those
parameters are.

```
#[derive(!Discard)]
struct Ticket { id: u32 }
enum Option<T: ?Discard> { Some(T), None }      // Option<Ticket> is linear; Option<u32> is not
```

A tuple or an array is linear when a component is. The standard `Option`
and `Result` mark their parameters `?Discard`.

r[types.class.logical]
A struct or enum declared `Logical` is a logical type. All its fields are
logical.

r[types.class.derive]
A class is declared in a `#[derive(..)]` attribute on the type, alone or
beside derived traits. `!Discard` is written there, and nowhere else: `!`
is not a form of bound. Nothing stands between a type's parameters and
its body, and a declaration has one derive list.

```
#[derive(Copy)]
struct Ref<k: Lifetime, T> { .. }

#[derive(Logical)]
struct GraphId { .. }

#[derive(!Discard)]
struct Lent<k: Lifetime, B> { .. }

#[derive(Copy, Model, Clone)]
struct Point { x: i32, y: i32 }
```

r[types.class.derive.compiler]
`Copy`, `Logical`, `!Discard`, `IntoBytes`, `TryFromBytes`, `FromBytes` and
`Zeroable` are derived by the compiler, which checks
what each class requires of the type's fields (`types.class.copy`,
`types.class.logical`, `types.class.discard`, `bytes.class.derive`). No implementation of a
class is written, and no `derive impl` gives one.

r[types.class.perms]
A permission is move-only or linear, never `Copy`.

## Type parameters

r[types.param.type]
A type parameter ranges over types and may be bounded by traits
(chapter 7).

r[types.param.discard]
A type parameter is `Discard` unless it is marked `T: ?Discard`. A marked
parameter may be instantiated with a linear type, and the code it scopes
over must treat every value of it as linear: it cannot let one go out of
scope, overwrite one, or ignore a result that contains one. An unmarked
parameter cannot be instantiated with a linear type.

```
impl<a: AllocId, T: ?Discard> VecIn<a, T> {
    fn pop(&mut self) -> Option<T>;              // hands the element to the caller
}
impl<a: AllocId, T> VecIn<a, T> {
    fn clear(&mut self);                         // lets elements go: T is Discard here
}
```

r[types.param.const]
A const parameter is an integer. Its arguments are literals, constants
([const.item](03-values-and-places.md)), other const parameters, and
operator expressions over these.

r[types.param.logical]
A runtime struct, enum or union may take a logical parameter only of an
opaque type. A logical struct that is opaque by privacy qualifies. A logical
type argument is always a variable or a named constant, never an
expression, so that deciding whether two types are equal never needs
arithmetic.

```
#[derive(Copy)]
struct Ref<k: Lifetime, T> { .. }
#[derive(Copy)]
struct NodeId<g: GraphId> { v: u32, ok: @(v < g.n) }
```

r[types.param.perm]
A permission type takes value indices in parentheses: `Alive(k)`,
`Share<C>(asset, stake)`, `Range<T>(a, lo, hi, frac)`.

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

## Type identity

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
