# 212. Proposed: spare values, small tags and the order of fields (RFC 0212)

**Every rule in this chapter is from
[RFC 0212](../design/rfcs/0212-spare-values.md), which the owner accepted on 2026-12-30, and [RFC 0219](../design/rfcs/0219-niches-from-proofs.md) (proposed)
changes `layout.spare` and has `layout.spare.read` in the place of `layout.spare.declare` and
`layout.spare.param`. None is built.** It
builds on `mach.value.size` in [chapter 82](82-proposed-machine-model.md),
which it revises. The plan for the build is
[spare-values-build](../issues/spare-values-build.md).

The chapter says how large a type without a `repr` is. A program and its
proofs see sizes and alignments (`mach.value.size`). They see no offset, no
tag and no spare value, which are here only because the sizes follow from
them. A type whose layout is fixed (`layout.repr`, an `extern struct`) keeps
that layout, and an enum with a `repr` or an `extern enum` stores the tag
that it names.

*The bytes a field takes* are none for a field without a run-time form,
which counts below as a field of size 0 and alignment 1.

## Spare values

r[layout.spare]
A type may have *spare values*: patterns of the bytes of one number in it
that no value of the type has there. Each type has at most one such number,
at one offset, with a count of spare values:

| Type | Number | Spare values |
|---|---|---|
| `bool` | itself | 254 |
| `char` | itself | the 2^32 - 0x110000 above the last character. The surrogates do not count |
| `Ptr<T>`, a function pointer, `Static<T>` | the address | 1, null |
| `Static<[T]>`, `Static<str>`, a reference to a slice or a text | the address in it | 1, null |
| an integer, a float | | none, but a field of a struct may have some (`layout.spare.read`) |
| an array with elements | that of element 0 | those of the element type |
| a struct, a tuple | that of one field, by `layout.order` | those of the field |
| an enum | `layout.enum`, `layout.enum.spare` | what the enum leaves |
| a union, a trait value, a `StaticMut<T>`, a type without bytes | | none |

While a value is lent with `&`, no thread changes its bytes
(`types.borrow.still`), so reading the variant of an enum never meets a write.
A rule that exempts a type from this, such as an atomic number stored in place,
has to give that type no spare values, whatever it holds. A type around it then
uses its other fields only.

r[layout.spare.read]
*(proposed, RFC 0219)* A field `f` of a struct gets spare values from the
struct's proof fields, also where the struct has a `repr`. A component of a
tuple or of a variant gets none this way. The declared type of `f` is an
integer type, or a type parameter whose argument is one. A proof field whose
type is written `@(P)` is read as it is written, and nothing is unfolded or
searched for. Parentheses never matter, an alias, or an associated
type that is known where the struct is declared, is the type that it stands for, and a member is meant however its path is written.

- `A && B` is read as `A` and as `B`, and a chain of comparisons
  (`ops.compare.chain`) as its comparisons.
- A comparison of `f` with a bound, on either side, by `<`, `<=`, `>`, `>=`,
  `==`, `===`, `!=` or `!==`, rules out the values of `f`'s type for which it
  is false. `!C`, for one such comparison `C`, rules out those for which
  `C` is true.
- Anything else rules out nothing.

A *bound* is one of these, and nothing else is one:

- an integer literal, or a byte character such as `b'0'`;
- a constant (`const.item`) whose declared type is an integer type, if its path
  neither names nor leaves out a type parameter or a logical parameter of the
  struct, also not by `Self`;
- a const parameter of the struct whose type is an integer type;
- `-` before a bound, and `+`, `-`, `*`, `/`, `%` or `<<` between two bounds;
- `T::zero_value()` of `std::num::Zeroable`, where `T` is the declared type of `f`. It is 0.

Each operator in a bound means what it means in the proposition. There nothing
overflows, `a / 0` is 0 (`logic.ops.total`), and on `Nat`, the model of the
unsigned types, `5 - 10` is 0. Only the results are compared as integers. A bound may lie outside the type
of `f`. If its absolute value, or that of a part of it, is over 2^128, the
comparison is not read. Neither is it if a shift in the bound is by more than
128, whatever is shifted, so no such shift is computed. While a const parameter
named in a comparison that is read, or the argument for the type of `f`, is
not known, the spare values of `f` aren't either. The record that shared code
gets of a type says which integer type it is, if any.

No logical argument and no hidden type of a trait value has a part in this,
so `gen.any.layout` stays as it is. A struct needs the constants that stand in
its bounds (`const.eval.order`), also in one that is over the limit.

The spare values of `f` are the longest run of consecutive values that are
ruled out by some comparison, where the type's smallest value follows its
largest. Of runs of equal length it is the one that starts with the smallest
number. If every value is ruled out, `f` has none.

```
struct Nanos { nanos: u32, ok: @(nanos < 1_000_000_000) }   // Option<Nanos> has 4 bytes
struct Digit { d: u8, ok: @(48 <= d <= 57) }                // 246 spare values: 58 to 255, and 0 to 47
struct Even { n: u32, even: @(n % 2 === 0), odd: @(n != 1) }    // one, by `odd`
struct Below<k: Nat> { n: u32, ok: @(n < k) }               // none: `k` is logical
```

r[core.check.spare]
*(proposed, RFC 0219)* A struct declaration in the core lists *conditions* for
its fields of an integer type. A condition is one of `<`, `<=`, `>`, `>=`, `=`
and `!=`, and a bound. The elaborator lists one for each comparison that
`layout.spare.read` reads, with the opposite sign for `!C`. The bound is the
expression as it was written. A constant without parameters stands in it as its
value. Any other constant, also one that a trait has for a known type, stands
in it by name with its arguments (`core.syntax.const.item`).

With each condition comes a proof that the field meets it in every value of the
struct, where both sides are compared as integers. The kernel checks these
proofs with the declaration. For a field whose type is a type parameter, there
is a list for each integer type that meets the parameter's bounds, and the one
for the argument counts. With any other argument there is none.

The kernel works out the spare values itself, from the same term that the proof
is about. A value of the field's type is
ruled out if it fails a condition, and the run is chosen as in
`layout.spare.read`. At arguments for which a bound is over the limit
of that rule, its condition is ignored. A field of an integer type without conditions
has no spare values, and a field of any other type has those of its type.

So a wrong list can give a type another size than `layout.spare.read` says, but
no value of the struct is ever a spare one. A layout that depends on a constant
that stands by name is not known until the table of `core.check.const.value`
has its value.

## The order of fields

r[layout.order]
The fields of a struct or a tuple without a fixed layout, and those of a
variant of such an enum or union, stand in an order that their types decide,
each at the next multiple of its alignment. The *grain* of a field is the
largest power of two that divides its size, or its alignment if it has no
bytes. `A` is the largest alignment of the fields and `S` the largest count
of spare values. Two orders are tried, each a sort in which fields that
compare equal stay in the order of their declaration.

1. **First.** By decreasing grain, where a grain over `A` counts as `A` if
   `S` is not 0. Then by decreasing count. Then by increasing offset of the
   field's number in the field.
2. **Last.** By decreasing grain, where a field with `S` spare values counts
   with its alignment if `S` is not 0. Then by increasing count. Then by
   decreasing number of bytes in the field after its number.

After a stored tag the order is by increasing grain and then by increasing
count, with the same two grains.

The spare values are those of the field with the largest count. Of several
such fields it is the first in memory in order 1, and the last in memory in
order 2. Order 1 is used, unless there are at least two fields and order 1
leaves bytes both before and after the number, and order 2 leaves more bytes
before it than order 1 leaves on either side.

```
struct Padded { a: u8, b: u32, c: u8 }      // b, a, c: 8 bytes
```

The size is the end of the last field, rounded up to the alignment of the
whole: `A`, or that of `#[repr(align(N))]` if that is larger. `N` plays no
other part in the order, but the bytes that it adds at the end count as bytes
after the number. The size is the same in both orders and never more than in
the order of declaration.

## Enums

r[layout.enum.absent]
Some types have no values: `!`, an enum all of whose variants hold a value
of such a type, which includes an enum without variants, and a struct, a
tuple and an array with elements that hold one. A variant is *absent* if it
holds a value of such a type and its fields have size 0 and alignment 1. An
absent variant takes no part in the layout. An enum with no other variant has
size 0 and alignment 1, and one with a single other variant is laid out as a
struct of its fields. Only fields with a run-time form count here: a variant
with a proof field that is false, or with a `Snap<!>`, is present.

r[layout.enum]
Any other enum is laid out in the smaller of two ways, `layout.enum.spare`
where that is possible and with a tag. If both have one size, it is the way
that leaves more spare values, and with equally many the tag. The limit of
`mach.value.size` applies twice. First, a present variant that is over it as a
struct of its own counts in both ways as one without bytes; it stays present.
Then one of the two ways is chosen by their sizes, and only then does the
limit apply to the enum. So an enum that fits in one of the two ways is laid
out in that way.

With a tag, the tag is a number at offset 0. It has 1 byte, or 2 bytes if a
variant that can have values comes after the first 256, or 4 bytes if one
comes after the first 65,536. Each variant is
placed as a struct of the tag and then its fields (`layout.order`). The enum
is aligned to the largest alignment and its size is rounded up to it. The
tag then grows to the smallest alignment that the first field in memory has
in any variant, where that is larger than the tag and the target has an
integer type with that size and that alignment. The
first field is the first that has bytes or an alignment over 1. The enum has
the spare values of its tag: all but those from the first variant that can
have values to the last, and all but one if no variant can.

r[layout.enum.spare]
Without a tag, every variant is first placed as a struct of its own. The
largest keeps its place, the last of them if there are several. Its spare
values stand for the other variants: from the first other variant that is
present to the last, one for each variant declared in that range. It must
have that many. The enum's alignment is the largest of all variants, and its
size is that of the largest variant, rounded up to it. Each other variant
must fit beside the number: it ends at or before the number, or it is moved
as a whole to the first multiple of its alignment after the number and ends
within the enum. The enum has the spare values that are left.

```
enum Event { Key(char, u32), Click(u32), Quit }   // 8 bytes: Click lies after the `char`
enum Far { A(bool, u8), B(u8, u8) }               // 3 bytes: B would lie over the `bool`
```

`None` of an `Option<Ptr<T>>` is null (`trust.layout`). Which spare value
stands for which variant is otherwise not specified.
