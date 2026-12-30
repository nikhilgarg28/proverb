# RFC 0212: Spare values, small tags and the order of fields

- **Status:** proposed
- **Issue:** issues/spare-values.md
- **Supersedes:** none

## Summary

`Option<NonZero<u32>>` takes 8 bytes today and 4 in Rust. This RFC gives types without a `repr` the sizes that Rust
gives them, in two steps:

1. **Enums.** An enum stores no tag where its largest variant has bytes that never hold certain values: those values
   stand for the other variants. Several variants may hold data. Where a tag is needed, it takes 1 byte and not 4.
2. **Fields.** Structs, tuples and variants place their fields in the order that takes least space.

A program can declare spare values of its own types with `#[spare(..)]`, and the compiler proves the declaration. In
Rust that is reserved to the standard library, and trusted.

Accepting the RFC accepts the rules of [chapter 212](../../spec/212-proposed-spare-values.md) and the change to
`mach.value.size`. [The build](../../issues/spare-values-build.md) has a plan of its own. It changes two earlier decisions:

- RFC 0112 lets only a two-variant enum with one bare pointer drop its tag. That case stays, as one of many.
- RFC 0111 says in its table for `PodInOption` and `ZeroableInOption`: "An `Option` itself keeps a tag". That no longer
  holds. Its conclusion does: an `Option<NonZero<u32>>` has no `repr`, so nothing is promised about its bytes, and the
  function that gives an `Option<NonZero>` from bytes stays the way to do it.
- RFC 0111 also gives `Option<Line>` a tag, for `#[repr(align(64))] struct Line { p: Ptr<u32> }`. It now has none and
  takes 64 bytes and not 128, as in Rust. RFC 0111's example `align-inside-option`, which is not on main yet, changes, and
  so do two passages of its chapter: `layout.repr.align`, and its amendment of `mach.value.size`.

None of it is built. A model of the rule in Python was compared with rustc (below).

## Motivation

```proverb
enum Event { Key(char, u32), Click(u32), Quit }
struct Padded { a: u8, b: u32, c: u8 }
```

| Type | Today | Step 1 | Step 2 | Rust |
|---|---|---|---|---|
| `Option<bool>`, an enum of three names | 8, 4 | 1, 1 | | 1, 1 |
| `Option<u8>` | 8 | 2 | | 2 |
| `Option<char>`, `Option<NonZero<u32>>` | 8, 8 | 4, 4 | | 4, 4 |
| `Option<NonZero<u64>>` | 16 | 8 | | 8 |
| `Option<Static<[u8]>>` (a slice in Rust) | 24 | 16 | | 16 |
| `Event` | 12 | 8 | | 8 |
| `Result<u32, Never>`, where `Never` has no variants | 8 | 4 | | 4 |
| `Padded` | 12 | 12 | 8 | 8 |

Tables, trees and queues are full of such types, so the bytes are cache misses. Code ported from Rust also expects them.

## Design

### Which values are spare

`bool` has 254, `char` has those above the last character, and a pointer, a function pointer and the pointer in a slice
have null. A tag has the numbers that name no variant. Integers, floats and unions have none. Padding is never used:
a write through `&mut` to the payload may change it.

What an enum doesn't use stays available to the enum around it, so `Option<Option<bool>>` takes 1 byte.
`Option<Option<Ptr<T>>>` takes 16, since null is used up.

### How an enum is laid out

Two layouts are computed, and the smaller one is used:

- **With a tag** of 1 byte, or 2 or 4 with more than 256 or 65,536 variants. Each variant is placed right after the tag.
- **Without.** The largest variant stays as it is. Its field with the most spare values says which variant it is, and
  the other variants must fit before or after that field.

```proverb
enum Event { Key(char, u32), Click(u32), Quit }   // Click lies beside the char: 8 bytes, no tag
enum Far { A(bool, u8), B(u8, u8) }               // B would lie over the bool: a tag, 3 bytes
```

A variant that can't exist, such as `Err` of `Result<u32, Never>`, takes no space. An enum with a `repr`, and an
`extern enum`, keeps its tag. `None` of an `Option<Ptr<T>>` is still null, so C interoperability doesn't change.

### Declaring spare values

```proverb
#[spare(nanos = 1_000_000_000..)]
struct Nanos { nanos: u32, ok: @(nanos < 1_000_000_000) }   // Option<Nanos> takes 4 bytes

#[spare(n = 2)]
struct Even { n: u32, h: @(n % 2 === 0) }                   // refused: 2 is even
```

The attribute names one integer field and a constant or a range. The compiler proves, from the struct's proof fields,
that the field never has such a value. It isn't inferred: otherwise a reworded proof would change the size of a type,
and with it proofs elsewhere.

`NonZero<T>` declares `#[spare(value = 0)]` on a field of type `T`. The declaration is proved
once for each integer type, where `NonZero` is declared, and counts for those types only. `NonZero` of a program's own type keeps a tag in an `Option`.
Rust does this with a sealed trait that supplies the range for each type. Here the type parameter is enough, and no
new trait is needed.

### Why a broken proof is no danger

A program may break a proof field for a moment, while it changes the fields of a struct. An `n` of an `Even` can then
hold 1. No code can look at the `Option` around it in that time: an enum has no open state (`values.open.enum`), and a place under
`&mut` is whole when the borrow ends (`values.open.borrowed`). So whoever reads the variant finds a whole value.

It does mean that the compiler must not tell LLVM that such a field is always in its range. Rust can.

### Proofs

Proofs compute sizes, so the rule is part of the language and not of a backend. Three things follow.

- The specification has the whole rule. Rust promises only a few of its sizes and may change the rest. If Rust finds a
  better rule later, following it is a new RFC, and proofs that name exact sizes may then need a change.
- A proof sees sizes and alignments. It sees no offset, no tag and no spare value.
- The size of `Option<T>` is unknown for a type parameter `T`, as today. `layout_size<T>() <= layout_size<Option<T>>()` isn't
  proved either.

Existing proofs that name a size of an enum without a `repr`, and in step 2 of a struct, stop checking. The sizes in two
decided examples change with this RFC: `size-computed` and `size-rounded`. The build changes sizes in more
tests, some of them generated from the Lean model. [Its plan](../../issues/spare-values-build.md) lists them.

### Generic code that is shared

Development builds compile a generic function once, and pass it a record of size, alignment and drop function for each
type parameter. The record has a flag "is one pointer" today. It is replaced by the spare values: offset, width, first
value and count. That is data per type, not per value.

Reading the variant is then the same few instructions for every enum:

```
d = (load(offset, width) - first) & mask
variant = if d < count { first_variant + d } else { data_variant }
```

To compute the layout of `Option<T>` from the record of `T` on each call is possible and slower. Instead, the caller
passes a ready layout for each enum type that a shared function derives from its parameters, as Go's dictionaries do for
derived types. Only types known at run time alone, from a trait value, are computed on the spot.

Measured with a C prototype, on a busy machine, for reading a variant: 30 ns for today's scheme without
optimization, 12 to 16 ns if the new layout is computed on each call, and 5.5 ns if it is passed. With `-O1`: 2.0, 1.3
to 1.4, and 1.05 ns. The real compiler has not been measured, and the build has to.

### The order of fields

Step 2 places the fields of types without a fixed layout by decreasing alignment, with refinements that keep spare values near
an edge, where other variants leave them free. `layout.order` has rustc's order. `repr(C)` and `extern struct` keep the
declared order, and so does every type until step 2.

For a struct this never takes more space than the declared order. For an enum it can, rarely: in 47 of 200,000 random
enums, as in rustc.

There is one difference. rustc keeps the last part of a tuple last, for conversions to unsized types that Proverb
doesn't have. Here a tuple is ordered like a struct.

### What was run

[A model of the rule](../../spikes/spare-values/README.md) was compared with rustc 1.101.0 on random structs, tuples,
arrays and enums. For 100,000 types each, step 1 and rustc's own order gave no difference in size or alignment. With tuples
ordered like structs, 90 differ, 64 of them smaller here. The types include structs with a raised alignment and enums of
more than 256 variants. The new examples need the build. Some were tried on today's compiler, which refuses `#[spare]` and the new sizes.

## Rules

| Rule | Examples |
|---|---|
| `layout.spare` | `litmus-packages/spare-values/built-in-types.accept.json`, `litmus-packages/spare-values/function-pointer.accept.json`, `litmus-packages/spare-values/nested.accept.json`, `litmus-packages/spare-values/integer-has-none.reject.json`, `litmus-packages/spare-values/union-has-none.reject.json`, `litmus-packages/spare-values/used-once.reject.json` |
| `layout.spare.declare` | `litmus-packages/spare-values/declared-range.accept.json`, `litmus-packages/spare-values/declared-value.accept.json`, `litmus-packages/spare-values/declared-but-possible.reject.json`, `litmus-packages/spare-values/declared-on-a-float.reject.json`, `litmus-packages/spare-values/declared-by-a-parameter.reject.json`, `litmus-packages/spare-values/spec-mod.accept.json`, `litmus-packages/spare-values/not-declared.reject.json` |
| `layout.spare.param` | `litmus-packages/spare-values/nonzero.accept.json`, `litmus-packages/spare-values/nonzero-of-parameter.reject.json`, `litmus-packages/spare-values/parameter-not-ruled-out.reject.json`, `litmus-packages/spare-values/parameter-by-another.reject.json` |
| `layout.order` | `litmus-packages/spare-values/fields-in-any-order.accept.json`, `litmus-packages/spare-values/spare-value-near-an-edge.accept.json`, `litmus-packages/spare-values/aligned-struct.accept.json`, `litmus-packages/spare-values/fields-as-declared.reject.json`, `litmus/machine/size-computed.accept.prvb` |
| `layout.enum` | `litmus-packages/spare-values/small-tag.accept.json`, `litmus-packages/spare-values/wide-tag.accept.json`, `litmus-packages/spare-values/within-the-limit.accept.json`, `litmus-packages/spare-values/tag-is-stored.reject.json`, `litmus/machine/size-computed.accept.prvb`, `litmus/machine/size-rounded.accept.prvb` |
| `layout.enum.spare` | `litmus-packages/spare-values/several-variants.accept.json`, `litmus-packages/spare-values/built-in-types.accept.json`, `litmus-packages/spare-values/nested.accept.json`, `litmus-packages/spare-values/variant-does-not-fit.reject.json`, `litmus-packages/spare-values/used-once.reject.json` |
| `layout.enum.absent` | `litmus-packages/spare-values/no-such-variant.accept.json`, `litmus-packages/spare-values/proof-does-not-remove-a-variant.reject.json`, `litmus/machine/size-rounded.accept.prvb` |
| `mach.value.size` | `litmus/machine/size-computed.accept.prvb`, `litmus/machine/size-rounded.accept.prvb`, `litmus/machine/size-pointer-or-nothing.accept.prvb`, `litmus/machine/size-of-union.reject.prvb`, `litmus/machine/size-option-of-parameter.reject.prvb` |

## Reworded rules

`types.enum` said that an enum's tag is stored at run time. It now says that the variant can be read at run time.
`syntax.attr` gets a row for `#[spare(..)]`. `mod.spec.fields` says where it stands.

| Rule |
|---|
| `mod.spec.fields` |
| `syntax.attr` |
| `types.enum` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | One attribute, `#[spare(..)]`. In a `spec mod` it is on the struct there, or on the implementation's for a field that the spec doesn't list. |
| Contracts, logic and proofs | Sizes of enums, structs and tuples change. One proof obligation per `#[spare]`. |
| Ownership and permissions | None. A borrow of a payload works as before. |
| Erasure and runtime behavior | Reading and writing a variant goes through a number that may be part of the payload. Spare values are recorded before proof fields are erased. |
| Modules, compilation and caching | The declared range is part of a struct's interface, so changing it rechecks its users. Records of types get larger. |
| C interoperability | None: what C sees has a fixed layout. `Option<Ptr<T>>` and an `Option` of an `extern fn` stay nullable pointers. |
| Diagnostics | `syntax.attr` lists the attribute. A malformed `#[spare]` gets a new code. A range that isn't ruled out is an unproven goal. |
| Trust model and Lean model | No new trusted fact. The layout rule in the kernel, in the Lean model and in the backends changes together, under the existing row `trusted.backend`. |

## Alternatives

**Keep today's rule.** Nothing to build, and `Option<NonZero<u32>>` stays at twice the size.

**Only enums with one variant that holds data.** A smaller rule, which covers `Option`. The owner refused limits that
Rust doesn't have, and rustc's rule for several variants adds one check.

**Infer the spare values from proof fields.** Nothing to declare, but sizes would depend on how a proof is worded and on
how strong the prover is.

**Leave the layout unspecified, as Rust does.** The rule could then improve freely. But proofs could no longer compute the
size of an enum or a struct, which RFC 0112 lets them do.

**Do without step 2.** Sizes would then follow the order in the source, as in C, and some enums would stay larger than in
Rust.

## Prior art

- **Rust** computes a [valid range](https://github.com/rust-lang/rust/blob/1ed841bfe850a21e08e4daeba6f4d1da9d17f9cc/compiler/rustc_abi/src/lib.rs#L2173)
  for each number and [compares the two layouts](https://github.com/rust-lang/rust/blob/1ed841bfe850a21e08e4daeba6f4d1da9d17f9cc/compiler/rustc_abi/src/layout/enum_layout.rs#L587).
  Its library sets ranges with an [internal type](https://github.com/rust-lang/rust/blob/1ed841bfe850a21e08e4daeba6f4d1da9d17f9cc/library/core/src/num/niche_types.rs)
  that stable code can't use.
- **Swift** calls them extra inhabitants. Its record of a type has [their number and functions that read and write a
  variant](https://github.com/swiftlang/swift/blob/6228f6664b2322eb531f7f50b416650618600585/include/swift/ABI/ValueWitness.def#L163), for generic code that isn't specialized.
- **Go** passes [dictionaries](https://github.com/golang/proposal/blob/master/design/generics-implementation-dictionaries-go1.18.md)
  that list the types a function derives from its parameters.

## Unresolved questions

[The issue](../../issues/spare-values.md) asks the owner to accept this text. Nothing else is open.

One adversarial review found ten points, all repaired: `#[spare]` on a type parameter could be unsound if another
parameter chose the `impl`, a tag could grow without limit, and the size limit, raised alignments and some examples were
missing.

A second review looked at the repairs. It confirmed the one for `#[spare]` and found no other unsound case there. It did
find that an enum of more than 65,536 variants got too small a tag, so that two variants could look the same, and seven
smaller points. They are repaired too. For 32-bit targets only single types were compared with rustc: the build does more.

[The build plan](../../issues/spare-values-build.md) has the steps, what verifies each, and the order relative to PR 994,
which changes the same files.
