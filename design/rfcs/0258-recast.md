# RFC 0258: Conversions as values (`Recast`)

- **Status:** draft
- **Issue:** issues/recast.md
- **Supersedes:** none

## Summary

Changing a value's type without changing its bytes becomes one idea: a `Recast<A, B>`, a logical value that holds a map from
`A` to `B` and the proof that the map agrees with the bytes. Library functions make such values for numbers, arrays,
slices and references, and combine them. Six functions use them: by value, for `&`, for `&mut`, for both kinds of slice
borrow, and for values stored in a `Corp`'s memory. There are no conversions that check at run time: a program checks with
an ordinary condition or a function that returns a `bool`, and then converts with the proof that this gives.

Under it, the relation `reinterprets`, which only the core checker can prove, is replaced by `bytes`, which says what
the bytes of a value are. The library can then prove what the checker proves today, and more.

**State.** Draft for review. [Chapter 258](../../spec/258-proposed-recast.md) gives proposed
rules for parts 1–7. No change to the language, trust base or compiler
is in force. The signatures below abbreviate bounds, proof arguments and
lifetime arguments. The chapter states the obligations in full.

The design discussion settled on a library value with `when`, `map` and
`same`, separate operations for values, loans and slice loans, the name
`Vec::transmute_by`, operations on whole storage runs, and a separate
check with a fact. This is the working direction, pending acceptance.
The precise protection and alignment evidence, mutable restoration laws,
the fallible vector method, the word *slot*, part 8 and individual build gates
remain proposals. The [decision issue](../../issues/recast.md) separates them.

**Decisions affected.** Part 7 would replace the split between
[`coerce` and `transmute`](../decisions/coerce-apart-from-transmute.md)
in [0111](../decisions/rfc-0111-accepted.md) and the public entry points
of [0187](../decisions/rfc-0187-accepted.md). A directional prefix view
does not satisfy the [reversible structural contract](../decisions/coerce-ref-stays-reversible.md).
The proposal changes [method selection](../decisions/transmute-target-is-written-or-inferred.md)
and [derive-based authorization](../decisions/transmute-needs-a-derive.md)
for the replacement API. Field authority, element counts, nominal barriers,
loan lifetimes and [cell rights](../decisions/rfc-0217-accepted.md) still
apply. Neither the old rules nor decided examples are removed here.
The storage operation would also change the proposed contract of RFC 0247.

## Motivation

```proverb
#[repr(C)] struct A { a: u8, b: u8, c: u8, d: u32 }   // one byte of padding after `c`
#[repr(C)] struct B { x: u16, y: u8, z: u32 }         // one byte of padding after `y`
```

The bytes of an `A` are those of a `B`. Main has two ways to say so, and neither works:

- `reinterpret` compares the layouts field by field. `x` has no single field of `A` at its offset, so it is refused.
  So is `[u8; 2]` in place of `a` and `b`.
- `transmute` goes by bytes and needs a type without padding. With a named `u8` in place of the padding it is accepted,
  and then `_` proves neither `x === a + 256 * b` nor `y === c` afterwards.

The cause is that `reinterprets<A, B>(x, y)` is opaque. Only the core checker makes evidence of it, by one fixed walk
over two layouts. The library can't add a case, and can't even prove that two conversions follow one another.

A trait with one `impl` per pair of types, tried next, has a different fault. Going from `[[T; M]; N]` to `[T; K]` is a
conversion like any other, but as an `impl` it overlaps with the one that converts arrays by element. A chain from `A`
to `C` would have to guess the type between. That bytes agree is a fact that can have many proofs, and a trait allows one.

## Design

### 1. What the compiler says

```proverb
logic fn layout_size<T>() -> Nat;                       // as today
logic fn layout_align<T>() -> Nat;                      // as today
logic fn bytes<T: ?Sized>(x: Snap<T>) -> List<Byte>;    // new
logic fn lends<A, B>(x: Snap<A>, y: Snap<B>) -> Prop;   // new: `y` has no protected part that `x` lacks
logic fn keeps<A, B>(x: Snap<A>, y: Snap<B>) -> Prop;   // new: `y` has exactly the protected parts of `x`
logic fn aligned<A: ?Sized>(a: &A, n: Nat) -> Prop;     // new: the address of `a` is a multiple of `n`
```

The length of `bytes(x)` is the size of `x`, padding included. The bytes of an array or slice are those of its elements
in a row, and the bytes of a struct with a fixed layout are those of its fields at their offsets with padding between.
Protected parts include permissions, borrows, thread markers, and values that are `!Discard` or have a `Drop`.

```proverb
enum Byte {
    Data(Snap<u8>),
    Pad,
    Ptr(Loc, Nat),      // byte `i` of a pointer
    Ref(..),            // byte `i` of a `&T`, and the bytes of what it leads to
    Cell(CellId, ..),   // byte `i` of a cell, and what may be stored in it
}
```

`covers(xs, ys)` is a definition of the library: each byte of `ys` may lie over the byte of `xs` at its place, and `ys` is
no longer than `xs`.

| A byte of the target | may lie over |
|---|---|
| `Data` | the same data byte |
| `Pad` | any byte |
| `Ptr` | the same byte of the same pointer, at any type |
| `Ref` | the same byte of a reference, if what it leads to converts and the alignment fits |
| `Cell` | the same byte of the same cell, if the contents convert both ways for every value |

Using a pointer takes a permission that names the type. Changing its
pointee type preserves its full location and confers no such permission. A cell may be written from either
side, so it needs both ways even behind `&`. The `Ref` entry describes a
loan symbolically. Under `refs.value`, the referent snapshot alone cannot
supply that loan. The stored occurrence and the proof of its projection
must work for every actual location that realizes it.

### 2. `Recast`

```proverb
struct Recast<A: ?Sized, B: ?Sized> {
    when: Snap<A> -> Prop,
    map:  |x: Snap<A>, h: @(when(x))| -> Snap<B>,
    same: @(forall |x, h| covers(bytes(x), bytes(map(x, h)))),
    lent: @(forall |x, h| lends(x, map(x, h))),
}

// For this `x` nothing is lost: same size, same protected parts.
logic fn exact<A: ?Sized, B: ?Sized>(c: Recast<A, B>, x: Snap<A>) -> Prop;
// Both apply to every value, and are `exact` for it.
logic fn two_way<A, B>(c: Recast<A, B>, back: Recast<B, A>) -> Prop;
```

`Recast` is logical and has no run-time form. It is not unique: two of them for one pair of types are no conflict.

`when` is for conversions that depend on the value, such as `u8` to a struct that holds one below 2. By value one can
build that struct first. From `&u8` to a `&` of it without a copy, some step has to take the fact about the value, and
`when` is that step.

### 3. The functions that use it

```proverb
fn transmute_by<A, B>(a: A, c: Recast<A, B>) -> (b: B)
    needs(ok: @(c.when(snap!(a))), @(exact(c, snap!(a))))
    gives(@(snap!(b) === c.map(snap!(a), ok)));

fn transmute_ref_by<A: ?Sized, B>(a: &A, c: Recast<A, B>) -> (b: &B)
    needs(ok: @(c.when(snap!(a))), @(aligned(a, layout_align<B>())))
    gives(@(snap!(b) === c.map(snap!(a), ok)));

fn transmute_mut_by<A: ?Sized, B>(a: &mut A, c: Recast<A, B>, back: Recast<B, A>) -> (b: &mut B)
    needs(
        ok: @(c.when(snap!(a))),
        @(aligned(a, layout_align<B>())),
        @(exact(c, snap!(a))),
        all: @(forall |z: Snap<B>| returns(back, z, snap!(a))),
    )
    gives(
        @(snap!(b) === c.map(snap!(a), ok)),
        @(snap!(final!(a)) === back.map(snap!(final!(b)), _)),
    );

fn transmute_slice_by<A: ?Sized, U>(a: &A, n: usize, c: Recast<A, [U]>) -> (b: &[U])
    needs(
        ok: @(c.when(snap!(a))),
        @(aligned(a, layout_align<U>())),
        @(len(c.map(snap!(a), ok)) === n.as_nat()),
    )
    gives(@(snap!(b) === c.map(snap!(a), ok)));
fn transmute_slice_mut_by<A: ?Sized, U>(
    a: &mut A, n: usize, c: Recast<A, [U]>, back: Recast<[U], A>,
) -> (b: &mut [U])
    needs(
        ok: @(c.when(snap!(a))),
        @(aligned(a, layout_align<U>())),
        @(len(c.map(snap!(a), ok)) === n.as_nat()),
        @(exact(c, snap!(a))),
        @(forall |z: Snap<[U]>| len(z) === n.as_nat() ==> returns(back, z, snap!(a))),
    )
    gives(
        @(snap!(b) === c.map(snap!(a), ok)),
        @(snap!(final!(a)) === back.map(snap!(final!(b)), _)),
    );

fn transmute_slots_by<S: Charter, K: Corp<Stake = S>, A, B, x: S, y: S>(
    h: Holding<S, K, x>, at: Loc, n: Nat, m: Nat, full: Option<Snap<[A]>>, c: Recast<[A], [B]>,
) -> Holding<S, K, y>
    needs(
        @(0 < layout_size<A>() && 0 < layout_size<B>()),
        @(n * layout_size<A>() === m * layout_size<B>()),
        @(layout_align<A>() === layout_align<B>()),
        @(match full {
            None => run_change<K, A, B>(x, y, at, n, m, None, None),
            Some(xs) => len(xs) === n && (ok: c.when(xs)) && exact(c, xs)
                && len(c.map(xs, ok)) === m
                && run_change<K, A, B>(x, y, at, n, m, full, Some(c.map(xs, ok))),
        }),
    );
```

`returns(back, z, x)` says that `back` applies to `z` and is `exact` for it, and that for a slice it gives as many
elements as `x` has. That last part matters for elements of size zero.
For a slice target the quantifier ranges over replacements of the
entry count. For both mutable forms the separate question of lens
equations is open. The proof below distinguishes restoration of a
representation from restoration of the original logical value.

**Why slices take `n`.** A `&[U]` is an address and a length. `map` exists only in proofs, so the program can't ask it for
the length. The caller passes it, with the proof that it is the length of `c.map(..)`. Only the target matters: `&[T]` to
`&[T; 4]` needs no length. `str` is the one other unsized target and gets a function of its own in std.

**What each form adds.** By value, alignment doesn't matter and nothing may be lost. Behind `&` the target may be smaller
and the lender retains the whole value. Behind `&mut` every value that may be written has to convert back.

**Stored values.** A `Vec<A>` doesn't contain its elements. It holds a pointer and a permission that says that there are
`A`s. `transmute_slots_by` changes that statement for a run of slots: `n` slots of `A` become `m` slots of `B` in the same
bytes. The run is full, with the elements `full`, or empty. It needs:

- equal size of the two runs, elements of size above zero, and equal alignment
- for a full run, that `c` applies and is `exact`, and that `c.map(full)` has `m` elements
- that `K`'s books accept the change

It generalizes `convert_at` of draft RFC 0247, whose relation `post` and function `after` a `Recast` replaces. That function changes one slot
into one slot of the same size. Here that is `n = m = 1`, and a run is needed for `Vec<[u8; 4]>` to `Vec<u8>`, which
`Vec::recast` does today.

Only authors of containers call it. The first method preserves the partition. The second changes it. Its name and failure result remain open.

```proverb
impl<T, A: Allocator> Vec<T, A> {
    fn transmute_by<U>(self, c: Recast<T, U>) -> Vec<U, A>;
    fn transmute_slice_by<U>(self, n: usize, c: Recast<[T], [U]>) -> Result<Vec<U, A>, Self>;
}
```

The second returns the vector unchanged if its capacity isn't a whole number of `U`s. The caller can't prove that first,
because a `Vec`'s contracts don't speak of its capacity.

**Alignment.** When the types alone settle it, `_` proves `aligned`. Otherwise a program checks it, see part 6.

### 4. What the library makes

```proverb
logic fn same<T>() -> Recast<T, T>;
logic fn then<A, B, C>(c: Recast<A, B>, d: Recast<B, C>) -> Recast<A, C>;

logic fn u32_to_bytes() -> Recast<u32, [u8; 4]>;         // and the other widths, and back
logic fn f32_to_u32() -> Recast<f32, u32>;
logic fn bool_to_u8() -> Recast<bool, u8>;
logic fn u8_to_bool() -> Recast<u8, bool>;               // when: 0 or 1
logic fn u32_from_bytes() -> Recast<[u8; 4], u32>;
logic fn u16_of(a: Snap<u8>, b: Snap<u8>) -> Snap<u16>; // first byte, then second
logic fn utf8() -> Recast<[u8], str>;                    // when: valid UTF-8

logic fn each<A, B, const N: usize>(c: Recast<A, B>) -> Recast<[A; N], [B; N]>      needs(equal element size);
logic fn flatten<T, const M: usize, const N: usize, const K: usize>() -> Recast<[[T; M]; N], [T; K]>   needs(K == M * N);
logic fn unflatten<T, const M: usize, const N: usize, const K: usize>() -> Recast<[T; K], [[T; M]; N]> needs(K == M * N);
logic fn prefix<T, const N: usize, const K: usize>() -> Recast<[T; N], [T; K]>      needs(K <= N);

logic fn each_slice<A, B>(c: Recast<A, B>) -> Recast<[A], [B]>                      needs(equal element size);
logic fn flatten_slice<T, const M: usize>() -> Recast<[[T; M]], [T]>;
logic fn chunks<T, const M: usize>() -> Recast<[T], [[T; M]]>;                      // when: M divides the length
logic fn whole<T, const N: usize>() -> Recast<[T], [T; N]>;                         // when: the length is N

logic fn ptr<A, B>() -> Recast<Ptr<A>, Ptr<B>>;
logic fn by_ref<A, B>(c: Recast<A, B>) -> Recast<&A, &B>                            needs(alignment of B fits);
logic fn cell<A, B>(c: Recast<A, B>, back: Recast<B, A>) -> Recast<PrimitiveCell<A>, PrimitiveCell<B>> needs(two_way(c, back));
```

Regrouping arrays is ordinary here. Today the checker does it for `coerce`.

A field conversion of `Cell` or `Atomic` would also need to preserve
every use of its right and protocol under RFC 0217. The two-way byte
proof below alone cannot establish that. A
bare `PrimitiveCell` keeps its `Right<i, A>` outside, so a method converts both at once:

```proverb
impl<A> PrimitiveCell<A> {
    fn transmute_ref_by<i, B>(&self, r: Right<i, A>, c: Recast<A, B>, back: Recast<B, A>) -> (b: &PrimitiveCell<B>, s: Right<i, B>)
        needs(@(self.id() === i), @(two_way(c, back)))
        gives(@(b.id() === i), @(s.value === c.map(r.value, _)));
}
```

### 5. The default of a pair

```proverb
trait Transmute<B> { logic fn recast() -> Recast<Self, B>; }

fn transmute<A: Transmute<B>, B>(a: A) -> B;
fn transmute_ref<A: Transmute<B>, B>(a: &A) -> &B;
fn transmute_mut<A: Transmute<B>, B: Transmute<A>>(a: &mut A) -> &mut B;
```

Each is its `_by` function with `A::recast()`. A macro writes the `impl` where fields match one to one.

```proverb
impl Transmute<B> for A {
    logic fn recast() -> Recast<A, B> {
        Recast {
            when: |_| true,
            map: |a, _| snap!(B { x: u16_of(a.a, a.b), y: a.c, z: a.d }),
            same: |a, _| { let h = u16_of_bytes(a.a, a.b); _ },
            lent: _,
        }
    }
}

let b: B = transmute(a);
let r = transmute_ref_by(&grid, then(flatten(), each(A::recast())));
```

`u16_of(a, b)` follows the byte order of the target.

### 6. Checks at run time

No function converts and checks at once. A check returns a `bool` and a fact, and the functions above do the rest. So one
check serves every form, the program picks its own error, and nothing is lost when a check fails, since it only borrows.

Most checks are ordinary conditions, such as `if b < 2` or `if xs.len() % 4 == 0`. The library names those that need a loop or an
address:

```proverb
fn is_utf8(b: &[u8]) -> (ok: bool) gives(@(ok <==> utf8().when(snap!(b))));
fn is_aligned_to<B, A: ?Sized>(a: &A) -> (ok: bool) gives(@(ok ==> aligned(a, layout_align<B>())));
```

Generic code and macros need one name for the check of a pair:

```proverb
trait Check<B>: Transmute<B> {
    fn check(&self) -> (ok: bool) gives(@(ok <==> Self::recast().when(snap!(self))));
}

fn header(b: &[u8]) -> Option<&Header> {
    if !<[u8] as Check<Header>>::check(b) { return None; }
    if !is_aligned_to<Header, [u8]>(b) { return None; }
    Some(transmute_ref_by(b, <[u8] as Transmute<Header>>::recast()))
}
```

A macro writes `impl Check<Header> for [u8]`, which covers the length, tags, `bool`s and the rest. Alignment is apart, because it
belongs to the place and not to the value.

**How long a check holds.** The fact is about the value that was checked.

| Value | What a program does |
|---|---|
| behind `&` | Nothing. It can't change while the borrow lasts |
| owned, or behind `&mut` | Convert right after the check and write through the result. Whatever is written there is a `B`, so no second check is needed |
| a cell, held with its `Right` | `get` and `get_mut` give a `&` or `&mut` to the content, and the rows above apply |
| a shared `Cell` or `Atomic` | Load the value, then check and convert the copy. Others may write between two loads, so each load needs its check |
| the same, when every writer can agree on `B` | `into_inner`, one check, and a new `Cell<B>` or `Atomic<B>`. From then on only `B`s can be stored |

A `&Cell<u8>` never becomes a `&Cell<bool>`, checked or not: whoever still has the first could store a 7.

### 7. What this replaces

| Today | Here |
|---|---|
| `coerce`, `coerce_ref`, `coerce_mut`, their `_with` and `_via` forms, `reinterpret`, `view_as`, `view_mut_from` and the other views by fields | the five functions |
| `transmute`, `view`, `view_mut` by bytes | the five functions |
| `try_transmute`, `TryFromBytes` | a check, then the five functions. `Check` |
| `coerce_inner`, `recast` of `Vec` and `Box` | `transmute_by`, `transmute_slice_by` |
| `convert_at`, `recast` and `recast_cell` of `Heap` | `transmute_slots_by` |
| `reinterprets`, `coerces`, `takes`, `returns` | `covers` over `bytes` |

`size_of`, `align_of`, `zeroed`, `Ptr::cast` and `addr` stay, as they don't convert a value. `common`, which reads a part of a union,
stays until it is clear whether `transmute_ref_by` with a smaller target can do its work. An old function goes in the step that
replaces it.

### 8. Rust's types, `repr(Rust)` and seeing the bytes

**None of this part is agreed.** It was proposed last and not answered. Rust's side belongs to the interop work, which has its own RFC
to come.

**Rust's owners.** No module sees the fields of both `Vec`s, so what relates them is trusted. The trusted fact is itself a
`Recast`, and so it combines with the rest:

```proverb
trusted logic fn vec_to_rust<T>() -> Recast<Vec<T, Malloc>, rust::Vec<T>>;
trusted logic fn vec_from_rust<T>() -> Recast<rust::Vec<T>, Vec<T, Malloc>>;
// and the same two for `Box`

let r = transmute_by(v, vec_to_rust());      // Vec<T>
let r = transmute_ref_by(&v, vec_to_rust()); // &Vec<T>
let r = v.transmute_by(vec_to_rust());       // Vec<Vec<T>> to Vec<rust::Vec<T>>
```

Each speaks of one `T`. `v.transmute_by(c)` changes the elements first. It claims that both types have the same bytes and own
the same memory, so `rust::Vec<T>` counts as holding the permissions that ours holds.

| Type | Same bytes | Needs |
|---|---|---|
| numbers, `bool`, `char`, arrays | yes | nothing |
| `Option`, `Result` | yes, by RFC 0212 | a comparison with rustc for each type used |
| `Box<T, Malloc>` | yes | one trusted pair |
| `Vec<T, Malloc>` | no: rustc 1.101.0 has capacity, pointer, length, and ours is pointer, length, capacity | one trusted pair, and Rust's order in our `Vec` |
| `HashMap`, `Rc`, `Arc` | no | Rust's own type is used |

Until `Vec` has Rust's order, a trusted function moves the three words by value, and the elements stay where they are
(#1330). Conditions, not worked out here: Rust's allocator frees as `Malloc` does, so a program with a `#[global_allocator]` is
refused; elements of size zero; the largest capacity; and a pointer that isn't null for an empty vector.

`Recast<A, B>` does not give one from `Option<A>` to `Option<B>`. A `u8` known to be below 2 has spare values and its `Option` takes 1
byte, while `Option<u8>` takes 2. Concrete types go by their bytes. Generic code needs a condition that both have the same spare values.

**`repr`.** `bytes` of a struct is known to proofs only if its layout is fixed. A conversion needs both layouts to be known and the bytes
to agree, not the same `repr`: `C` to `transparent` works. Without a `repr` the compiler may reorder fields and proofs learn
nothing. `#[repr(Rust)]` would be new: laid out as the release's pinned rustc does, and known to proofs. It is for
structs that are shared with Rust. Between two Proverb types `repr(C)` is better, since it never changes.

**Seeing the bytes.** A command prints layouts without running a program, one type or two side by side:

```text
$ proverb layout A B
      A (repr C, 8 bytes)     B (repr C, 8 bytes)
 0    a: u8                   x: u16, byte 0
 1    b: u8                   x: u16, byte 1
 2    c: u8                   y: u8
 3    padding                 padding
 4    d: u32                  z: u32
```

A refused conversion prints the first row that differs. A type without a `repr` shows its real layout, marked as not promised.

### Who proves what

| Fact | Who |
|---|---|
| size, alignment, `bytes` of structs, arrays and numbers | the compiler |
| `lends` and `keeps` for known types | the compiler |
| `covers`, `then`, arrays, slices, number lemmas | the library, proved |
| `map` | the author, or a macro |
| `same` | `_` where fields line up, else the author with lemmas |
| `exact` and alignment in generic code | the author, as a condition passed on |

### Names

What a `Corp` keeps track of is called a *cell* today, and RFC 0217 gave that word to values that change behind `&`. Here it
is provisionally a *slot*, whose state is the `Slot<T>` that `Heap` already has. The rename of `cell_of`, `move_cells` and the rest is
mechanical and would be a PR of its own.

### What stays out

- **`&mut` inside a struct.** Take the struct apart, convert the field and build it again. `[&mut A; N]` has no way.
- **A pointer as an integer.** `addr()` stays, since a pointer is more than its number.
- **`&mut u64` to `&Atomic<u64>`.** That makes a new cell, so it is a function of std.
- **Function pointers, `dyn`, `void*` of C, lifetimes.** Other rules cover them.

## What has been tried

Small programs on main (with the branch of PR 1355), 2027-01-02. They are in `spikes/recast`, with a script that runs them.

**The API over today's `reinterprets`:**

| Program | Result |
|---|---|
| A struct `{ when, map }`, and `then` over logical parameters | accepted |
| `transmute_by` for any `A`, `B` with that struct, the proof passed beside it | accepted |
| The same from a struct of two `u32` to another, run | right result. The caller has to pass the map itself once, see below |
| The same with the two fields swapped in the map | refused, P0312 |
| `same` as a field of the struct | refused, P0300: no logical struct can hold a proof yet, not even `{ n: Nat, ok: @(n < 2) }` |
| A call that takes a whole `Recast` and leaves the proof to `_` | refused, P0312: the proof is found only from the map written as a literal, not from a field of a struct |

**The proofs over bytes**, with `bytes` written by hand for each type, since the compiler doesn't have it:

| Proof | Result |
|---|---|
| `covers` is transitive, for `then` | accepted |
| The bytes of `[[T; M]; N]` are those of the flat array, for any `T` whose bytes are given, for `flatten` | accepted |
| `same` of the first example, `u8, u8, u8, u32` with padding to `u16, u8, u32` | accepted, with one lemma per byte of a field |
| The same with the two bytes of the `u16` swapped | refused, P0312 |
| `(a + 256 * b) % 256 === a` and `(a + 256 * b) / 256 === b` with `a < 256` | `_` proves both |

**Checks:**

| Program | Result |
|---|---|
| The trait `Check`, and generic code that checks and then calls a function that needs `c.when(x)` | accepted |
| `if x < 2 { .. }` on a `u8`, then a struct `{ n: u8, ok: @(n < 2) }` from it, also with the check in a function | accepted |
| `if x == 0 { .. }`, then a call that needs `c.when(x)`, where `when` is `v === snap!(0u8)` | refused, P0312: the condition gives a fact about the number, and `when` is about the snapshot |
| `v < 2` for a snapshot `v` of a `u8`, as `when` | refused, P0300 |

**`repr`:** the same conversion between two structs is proved when both are `repr(C)`, and refused (P0312) when one or both have no
`repr`. From `repr(C)` to `repr(transparent)`, with one field, it is proved.

The last two checks are gaps in proofs about integers and have to be closed first. The longer forms of `transmute_slots_by`,
`is_utf8` and the table on cells were not tried.

`Ref`, `Cell`, `lends`, `keeps` and `aligned` were not tried in those Proverb programs. The first example needs compiler-issued `bytes` for an end-to-end run.

## How common this is

From a survey of Rust code, sorted by hand and by kind, so these are estimates. In a sample of 172 pointer casts that
change a value's type, from 84 crates, this design covers about 106, and 6 more with `aligned`. 52 belong to other tools
and 8 are unclear. Of 140 `transmute`-like calls in Rust's own libraries it covers about 79, and 10 more with `aligned`.
Both counts assume that SIMD types and `Slot` get conversions of their own.

## Rules

These are [proposed rules](../../spec/258-proposed-recast.md). The
examples specify outcomes for this RFC, pending a build.

| Rule | Examples |
|---|---|
| `recast.aligned` | `litmus/recast/place.accept.prvb`, `litmus/recast/place.reject.prvb` |
| `recast.bytes` | `litmus/recast/mixed-width.accept.prvb`, `litmus/recast/mixed-width.reject.prvb` |
| `recast.cell` | `litmus/recast/all-writers.accept.prvb`, `litmus/recast/all-writers.reject.prvb` |
| `recast.check` | `litmus/recast/condition.accept.prvb`, `litmus/recast/condition.reject.prvb` |
| `recast.compose` | `litmus/recast/chain.accept.prvb`, `litmus/recast/chain.reject.prvb` |
| `recast.covers` | `litmus/recast/padding.accept.prvb`, `litmus/recast/padding.reject.prvb`, `litmus/recast/fragment.accept.prvb`, `litmus/recast/fragment.reject.prvb` |
| `recast.exact` | `litmus/recast/keep.accept.prvb`, `litmus/recast/keep.reject.prvb` |
| `recast.lends` | `litmus/recast/ticket.accept.prvb`, `litmus/recast/ticket.reject.prvb` |
| `recast.mutable` | `litmus/recast/write.accept.prvb`, `litmus/recast/write.reject.prvb` |
| `recast.restore` | `litmus/recast/zero-size.accept.prvb`, `litmus/recast/zero-size.reject.prvb` |
| `recast.shared` | `litmus/recast/shorter.accept.prvb`, `litmus/recast/shorter.reject.prvb` |
| `recast.slice` | `litmus/recast/length.accept.prvb`, `litmus/recast/length.reject.prvb` |
| `recast.slots` | `litmus/recast/empty.accept.prvb`, `litmus/recast/empty.reject.prvb`, `litmus/recast/full.accept.prvb`, `litmus/recast/full.reject.prvb` |
| `recast.value` | `litmus/recast/extent.accept.prvb`, `litmus/recast/extent.reject.prvb` |

## What the proofs establish

The [Lean experiment](../../spikes/recast/Recast.lean) uses the sequential
machine's bytes, decoder, places and Corp invariant. Its
[scope and reproduction steps](../../spikes/recast/README.md#proofs-for-the-draft)
are separate from the Proverb trials. The rules do not depend on a spike.

| Question | Argument |
|---|---|
| May an actual image be reused? | `Covers.sound` projects every matching image to the target prefix by induction. Exactness removes the cut. Each endpoint must independently certify its size, decoder and accounting. |
| What makes a chain valid? | Byte coverage and the ordered subsequence relation compose. Juxtaposing two conversions requires the first to consume its entire extent. |
| Does a move preserve resources? | `Keeps` equates complete ordered occurrences. Summing their contributions permits the move under an arbitrary frame, even when logical fields change. |
| Does a view read in bounds? | Projection shortens the read and uses alignment at that location. Loan fragments quantify over possible locations. The source record remains in place. A slice count fixes bounds and stride at every index. |
| What about a write? | Every whole closing value decodes back, retaining its duties. The original place setter can account for incoming and outgoing resources. This requires an actual authorized setter. |
| What changes in storage? | Exactness preserves the image and the sum of record holdings. A frame-preserving proof for the affected Corp then suffices for the global invariant. Empty runs have no live records. |
| Can another writer invalidate a cell? | Total exact maps both ways preserve the set of admissible whole images. A partial map on the current value cannot do that. Protocol and concurrency obligations remain separate. |

**A limit on the claim.** Let a record hold a pure logical flag and
no bytes. Map both flags to unit and map unit back to false. Both
directions are total and exact. Closing an untouched view of true
returns false. `history` proves this distinction. If the equations of
`reprchange.write` are retained, reject this map pair. If final-only
restoration is desired, the contract must announce the changed history
and the interaction with callers must be decided before building it.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `Recast` is an ordinary logical struct. Types that hide their fields give conversions from inside their module |
| Contracts, logic and proofs | Logical structs need proof fields, also ones about earlier fields |
| Ownership and permissions | `keeps` and `lends` replace the list of protected parts inside `reinterprets` |
| Erasure and runtime behavior | No change. Bytes are copied or an address is used again, as today |
| Modules, compilation and caching | The walk over known layouts stays as the fast proof of `covers`, so that `[T; 4096]` is never written out |
| C interoperability | The same conversions, for `extern struct` too |
| Diagnostics | A refused conversion names the first offset where the bytes differ |
| Trust model and Lean model | The checker's own relation goes. New to trust are `bytes`, `lends`, `keeps`, `aligned` and six functions. All need Lean proofs |

## Alternatives

- **Keep RFC 0187.** No new trust. Conversions don't compose, and mixed widths stay refused.
- **One trait per pair with `when` and `becomes`.** Shorter for one pair. Arrays and chains overlap, and compiler rules
  would have to choose between `impl`s.
- **The target and a proof as arguments, without `Recast`.** One concept less. Every use repeats both, and
  nothing combines.

## Prior art

Rust's `bytemuck` and `zerocopy` mark single types as plain bytes. Rust's unstable `TransmuteFrom` asks the compiler about a
pair of types and trusts it. Neither says what the new value is. Here that is the map, and the author proves it.

## Unresolved questions

[The decision issue](../../issues/recast.md) lists the alternatives,
recommendations and what each blocks. Part 8 is excluded from the rules,
examples and proof claims. A smaller projection supplies no proof about
all possible active union arms, so `common` stays. No generic lifting
through a type with spare representations follows from the element map.
For containers with holes, first try a library proof by induction over
uniform runs. If a Corp cannot admit the intermediate states, the
single-run operation does not authorize that change.

## Build order

[API first](../decisions/recast-api-first.md). Make the library interface
usable with current compiler primitives so callers can exercise it before
changing representation evidence. Keep the existing restrictions visible.
For example, the first version can express a conversion between two
records with matching fields. It cannot promise the mixed-width example
until it can prove the required byte relation. Do not silently strengthen
what the current primitives authorize.

The individual gates below remain proposals. The two general proof gaps
in the first gate require separate approval.

1. Proof fields and facts about integer snapshots. Check a logical
   record with a dependent proof and a conversion guarded by a branch
   on a parameter. Measure the affected stages against the baseline.
2. Library entry points over current evidence. Check proof use through
   fields and helpers, including a reversed-field rejection.
3. Data and padding in the model, then in the checker. Exercise the
   mixed-width example by value and both loans. Check that a repeated
   element proof for 4096 elements does not expand into 4096 proofs.
4. Pointers, references and cells, with identity, alignment, every-write
   and protocol obligations. Require a working conversion under a
   reference and continued rejection of the byte-to-bool cell view.

At each stage replace an older entry point only when its users and
guarantees are accounted for. No stage is authorized by this draft.
