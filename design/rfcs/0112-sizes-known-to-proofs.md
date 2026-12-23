# RFC 0112: Proofs know the size of every concrete type

- **Status:** draft
- **Issue:** issues/layout-from-a-snapshot-type.md
- **Supersedes:** none

## Summary

`layout_size<T>()` and `layout_align<T>()` are what a proof can say about a
type's size and alignment. RFC 0082 made them opaque, and gave two types
with one snapshot type one layout. That is unsound, and it is too weak for
`transmute`. This RFC makes a layout the type's own, and computed: a proof
knows the size and alignment of every type without type parameters, structs,
enums and unions included. It says nothing about the order or the offsets
of fields.

It changes `mach.value` and adds `mach.value.size`. The rest of RFC 0082
stands. The owner chose this on 2026-12-23
([type-sizes-are-computed-in-proofs](../decisions/type-sizes-are-computed-in-proofs.md)),
which replaces his decision of 2026-12-16 that default layout is opaque
([default-layout-opaque](../decisions/default-layout-opaque.md)). A build
exists on a branch, in the Lean model and in the compiler.

## Motivation

`Snap<u32>` has the snapshot type of `u32`, and it is a logical type, so it
takes no bytes. Under RFC 0082 this is accepted:

```proverb
logic fn same() -> @(layout_size<Snap<u32>>() === layout_size<u32>()) { _ }
```

`size_of` returns 0 for the one and 4 for the other, and its contract says
that both results are that same number. So a program can prove `0 === 4`.
A union and an enum with the same variants have one snapshot type too, and
only the enum stores a tag.

A key that is the type itself, and still opaque, would repair that. It
would also make every two types' sizes unrelated, and the useful programs
need to relate them:

```proverb
fn transmute<A, B>(a: A) -> B
    needs(@(layout_size<A>() === layout_size<B>()), ..)
```

The caller has concrete types, `[u8; 4]` and `u32`, or two structs. The
compiler knows both sizes. The proof should too.

## Design

```proverb
struct Padded { a: u8, b: u32, c: u8 }

layout_size<u32>()       === 4
layout_size<Padded>()    === 12
layout_size<[u8; 4]>()   === layout_size<u32>()
layout_size<Ptr<T>>()    === layout_size<usize>()   // whatever T is
layout_size<Snap<u32>>() === 0
layout_size<T>()                                    // unknown, one for each T
```

A layout is a pair `(k, m)`: the alignment is `2^k` and the size `m * 2^k`,
so RFC 0082's facts hold as before, for a type parameter as well. The
pair is computed by the rule `native_layout` that every backend already
places values with, stated in `mach.value.size`.

**Generic code.** A type parameter `T` has one more logical variable beside
its snapshot type: its layout. `layout_size<T>()` reads that variable, and a
call replaces it by the layout of the argument. A type made of `T` has a
layout computed from it, so `layout_size<Ptr<T>>()` is known and
`layout_size<(T, T)>()` is not. Where generic code needs a fact about it,
it asks its caller with `needs`, and a caller with concrete types proves it
by computing.

**What stays unknown.** The order and the offsets of a type's fields. The
compiler may still reorder them. A type that wants them known will say so
with a `repr`, which is
RFC 0111's subject, as is which bytes are a valid value.

**The size limit.** No value is larger than the target's `isize` allows, so
that every size fits `usize`. A type over it has no meaningful layout, and
the computed one is empty. No program can use that, since the compiler
refuses to build one with such a type.

### What it costs

*A layout becomes visible.* If a client proves that a library's type has
24 bytes and the library adds a field, the client stops checking. It cannot
go wrong at run time, because the proof is checked again. Rust's
`transmute` ties two types' sizes in the same way. The same holds for a
change to the compiler's own rule, such as storing `Option<Ptr<T>>` in a
pointer's 8 bytes, which `trust.layout` promises and no backend does yet.

*A proof can depend on the target.* `layout_size<usize>() === 8` checks for
a 64-bit target and fails for a 32-bit one, as RFC 0082 has it.

*The rule is trusted.* The backends' layout rule was already trusted to
place values without overlap. It is now also trusted to be the one the
proofs use. The compiler and the Lean model compute it separately, and
tests compare the size a proof gives with the one `size_of` returns.

## Rules

| Rule | Examples |
|---|---|
| `mach.value` | `litmus/machine/struct-roundtrip.accept.prvb`, `litmus/machine/size-computed.accept.prvb`, `litmus/machine/size-of-parameter.reject.prvb` |
| `mach.value.size` | `litmus/machine/size-computed.accept.prvb`, `litmus/machine/size-of-snapshot.reject.prvb`, `litmus/machine/size-of-snapshot-part.reject.prvb`, `litmus/machine/size-of-snapshot-generic.reject.prvb`, `litmus/machine/size-of-union.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None in source. A type parameter has a fourth logical variable in Core. |
| Contracts, logic and proofs | Goals about the sizes of concrete types are proved by computing. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | None: `size_of` and `align_of` return what they did. |
| Modules, compilation and caching | A layout known outright is kept as two numbers, so a type's terms do not grow with its fields. |
| C interoperability | None. An `extern` type keeps C's layout (`trust.layout`). |
| Diagnostics | An unprovable size is P0312, as any unprovable goal. |
| Trust model and Lean model | `Layout.of` is gone. `Kernel.layoutTerm` states the rule. |

## Alternatives

**Opaque, at the type itself.** Sound and simple, and the smallest change.
Two types' sizes could never be proved equal, so `transmute` could not be
written. The owner decided against it.

**Computed for scalars, arrays and pointers, opaque for structs.** This
leaves a library free to change its fields unseen. But `transmute` between
structs is a main use, and the compiler does know the size. The owner
decided against it.

**A `const` assertion instead of a logical fact.** Rust has this. It says
nothing to a proof, and generic code could not pass it on.

## Prior art

Rust computes `size_of` in constants for every sized type, `repr` or not,
and leaves field order unspecified. `transmute` compares the two sizes when
it is compiled.

## Unresolved questions

None.
