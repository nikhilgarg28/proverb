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
ordinary struct has implementation-defined layout ([trust.layout](11-trust-and-c.md)).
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
literal. It is a value type, and is `Copy` when `T` is. Its layout is
implementation-defined unless a supported extern representation is specified.

r[types.slice]
`[T]` is a slice: a run of `T` of a length known at run time. It exists only
behind a borrow, as `&[T]` or `&mut [T]`, and is never a value. A slice's
length is the same in every version of it, and fits `usize`: a slice has at
most `usize::MAX` elements, and its snapshot says so.

r[types.ptr]
`Ptr<T>` is a non-null pointer to a `T`. It is `Copy` and grants nothing: all
access through it needs a permission (chapter 9). `Option<Ptr<T>>` has the
layout of a nullable C pointer. There are no casts between pointers and
integers.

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
selected width. A build checks obligations for its selected target;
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
`Copy`, `Logical` and `!Discard` are derived by the compiler, which checks
what each class requires of the type's fields (`types.class.copy`,
`types.class.logical`, `types.class.discard`). No implementation of a
class is written, and no `derive impl` gives one.

r[types.class.perms]
A permission is move-only or linear, never `Copy`.

## Type parameters

r[types.param.type]
A type parameter ranges over sized types unless its declaration says
`T: ?Sized`. Trait receivers and associated types have the same default.
Write `trait View: ?Sized` to relax it for `Self`, or `type Target: ?Sized`
to relax it for a projection. The choice is independent of `?Discard`.
A bound on a parameter does not relax its default. An argument may use
the opt-out through an explicit or inferred application only when the
corresponding parameter permits it (P0263). This also applies when the
argument occurs only in another bound or a handle.

A parameter that may denote a slice or text can be borrowed and observed
in logic. Moving, copying, replacing, storing or passing the whole value
by value requires evidence that it is sized. A `Copy` bound supplies it.
Apply the same check to abstract projections and default bodies, and to
each implementation's receiver, arguments and associated definitions.
A borrow carries no evidence that the underlying place has a fixed
layout (chapter 7, [core.ctx.unsized](13-core.md)).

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
