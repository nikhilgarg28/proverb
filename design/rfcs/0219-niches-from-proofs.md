# RFC 0219: Enums use the bounds in proof fields

- **Status:** accepted
- **Issue:** issues/niches-from-proofs.md
- **Supersedes:** none

## Summary

RFC 0212 lets an enum use values that a field never has in the place of a tag, Rust's *niche*. For a program's own type,
someone has to write `#[spare(..)]`. With this RFC the compiler reads the bound from the proof field instead:

```proverb
struct Nanos { nanos: u32, ok: @(nanos < 1_000_000_000) }   // Option<Nanos> takes 4 bytes
```

It reads comparisons with constants, and proves nothing for it. The attribute goes, before it was ever built.

This changes RFC 0212 in one point, how a program's own type gets spare values. `layout.spare.read` takes the place of
`layout.spare.declare` and `layout.spare.param`. Everything else there stays. Nothing of either RFC is built.

## Motivation

An attribute for this would be so rare that few people would know it, and fewer would write it. Their types would stay larger
than needed, although the program already says which values can't occur. In Rust, a program can't say so at all.

RFC 0212 gave two reasons against reading proof fields. The first was that sizes would depend on how strong the prover
is. They don't if the forms that are read are fixed. The second was that rewording a proof would change a size. That
remains, and is accepted: an edit to a struct can change its size today too, and RFC 0212 lets the compiler order the fields itself.

## Design

### What is read

```proverb
struct Digit { d: u8, ok: @(48 <= d <= 57)      }          // 246 spare values
struct Port  { n: u16, ok: @(n != 0) }                     // one
struct Page  { n: u32, ok: @(n < 1 << 20) }                // all from 2^20 on
struct Below<const N: u8> { n: u8, ok: @(n < N) }          // 246 for Below<10>
```

A bound is a number, a constant, a const parameter, or arithmetic on these. It has the value that it has in the
proposition, so nothing overflows, and a subtraction of unsigned numbers stops at 0. A bound over 2^128, or with a shift by more than 128, isn't read, so that nobody has to compute `1 << 4_000_000_000`. These are not read:

| Proof field | Why |
|---|---|
| `@(small(n))`, for a logic fn `small` | One would have to follow calls, and a change to `small` would change sizes far away |
| `@(from < to)`, two fields | The bound is not a constant |
| `@(n % 2 === 0)` | It rules out no run of values |
| `@(n < 10 \|\| n > 20)` | Rare |
| `@(n < C::MOST)`, for a type parameter `C` | A trait value can hide `C`, and code that gets one doesn't know the number (`gen.any.layout`) |
| `@(n < k)`, for a logical `k` | `k` has no value at run time, so running code could not know the layout |

A program can say such a fact in a form that is read, as a second proof field that follows from the first:

```proverb
struct Even { n: u32, even: @(n % 2 === 0), odd: @(n != 1) }    // Option<Even> takes 4 bytes
```

It has to be given wherever an `Even` is built, with `odd: _`.

Several proof fields count together. An enum uses one run of values, the longest, because reading the variant is then one
subtraction and one comparison.

### `NonZero`

```proverb
pub struct NonZero<T: Copy + Zeroable> { value: T, nonzero: @(!(value === T::zero_value())) }
```

For a parameter `T` nobody can write `value != 0`. So `T::zero_value()` of `std`'s trait `Zeroable` counts as a bound, 0, where `T`
is the type of the field itself and its argument is an integer type. Only `std` implements the trait for those types. A
trait of the program's own is not read: its value could come from a hidden type or from a logical argument, which running
code doesn't know.

RFC 0212 had a separate rule for a parameter, because a value declared once had to be proved for every choice of the other
parameters. Here `T` alone decides.

### Constants that depend on sizes

```proverb
struct S { n: u32, ok: @(n >= M) }
const M: u32 = if size_of<Option<S>>() == 4 { 0 } else { 1 };       // refused
```

If the `Option` took 4 bytes, `M` would be 0 and nothing would be ruled out, so it would take 8. If it took 8, it would take
4. So a struct needs the constants that are read in its proof fields, and `const.eval.order` refuses a circle. RFC 0213
foresaw this.

The core checks this again for constants that it knows by name, which are those with parameters, such as `G<u8>::M`. It takes their values from
a table, and only after its walk has found no circle. Of `M` above it only gets the value, 0 or 1, and refuses
`M`'s own function, which gives the other one.

### Keeping a size

To make sure that a type doesn't grow when a proof field is reworded, a program states the size:

```proverb
logic fn small() -> @(layout_size<Option<Nanos>>() === 4) { _ }
```

That works for any type without parameters, and says what matters. It is checked like any other proof.

### Several variants

RFC 0212 already uses the values for more than one variant, and for enums around the enum:

```proverb
enum Due { At(Nanos), Soon, Never }     // 4 bytes, and so is Option<Due>
```

### Why a field isn't stored in fewer bytes

A `u32` that is never over 253 fits in one byte. It still takes four, since `&s.n` is a `&u32`, and a function that gets it
reads four bytes there. Storing it in one would need a copy for each borrow, and a copy back for `&mut`. While a proof field is broken
the value may also be too large for the byte. A program that wants the smaller field can write `n: u8`.

### Why this is safe

A field can have a value that its proof field excludes, while a function is changing the struct:

```proverb
fn set(o: &mut Option<Nanos>) {
    match &mut o {
        Some(s) => {
            s.nanos = 4_000_000_000;    // for now, `ok` is stale
            s.nanos = 5;
            s.ok = _;                   // without this line: an error (P0313)
        }
        None => {}
    }
}
```

The specification allows this (`values.open.dependent`). Today's compiler doesn't yet: it refuses each write to a field that a
proof field mentions (P0313), and `s.ok = _` with "not supported yet". There, one replaces the whole struct,
`s = Nanos { nanos: 5, ok: _ }`. The table is about the specification, which the compiler will follow.

What matters is that nobody reads the variant of the `Option` in that time.

| Case | What prevents it |
|---|---|
| The function reads `o`, or passes it on, while `s` is broken | `o` is lent to `s` until the arm ends, and `s` must be whole then (`values.open.borrowed`) |
| It returns, breaks or uses `?` in between | The same: the borrow ends there |
| It passes `s` on, or lends `&mut s.nanos` | `s` must be whole to be passed (`values.open.close`). Lending the field opens `s`, which must be whole again before `o` can be used (`values.open.dependent`) |
| It aborts | Nothing runs after that (`values.open.sound`) |
| Another thread reads `o` | `&mut` is exclusive, and nothing changes the bytes behind a `&` (`types.borrow.still`). A type that is ever exempt from that, such as an atomic number stored in place, has to have no spare values (`layout.spare`) |
| The payload is moved out | An enum has no open state, so the whole `Option` is gone (`values.open.enum`) |
| The value is built in parts, as a `Slot` or a partial value (RFC 0216) | A union has no spare values, so an `Option` around it keeps a tag |
| Assembly writes the field | It writes through a borrow of the place, under the same rules (`asm.mem.right`) |
| C writes the field | Such a struct doesn't cross to C by value (`foreign.value`). Behind a pointer, C is trusted to keep what the declaration says |
| `&mut Nanos` is turned into `&mut u32` (RFC 0187, a draft) | A writable view has to give back a valid source for every value that could be written |

The compiler has to follow three things. It must not tell LLVM that the field is always in its range. It must read the
variant before a destructor of the payload runs, since a destructor may leave its fields as it likes. And a view of an
`Option<Nanos>` as an `Option<u32>` has to compare the layouts, which differ.

### Cost

Reading a proof field is one walk over its proposition, for each struct and each choice of its arguments. It has not been measured. Running
code does what RFC 0212 describes.

### How the kernel learns it

The kernel need not trust the reader (`core.check.spare`). The declaration in the core lists the comparisons that were read,
each with a proof that every value of the struct meets it. The proof is the proof field itself and a step of arithmetic. The
kernel checks the proofs and works out the spare values itself. For a const parameter the proof is generic, and for
`T::zero_value()` there is one for each integer type that `T` may be. A mistake in the reader can then give a type another
size than the chapter says, but can't make an enum confuse two variants.

### Types that aren't known

`Option<NonZero<T>>` takes 4 bytes for `u32`. It takes 8 for a program's own struct of one `u32` that implements `Zeroable`, although that
struct has the same size and alignment. The same holds for an enum with a variant `[Never; N]`, which vanishes unless `N` is 0. So the layout of such an enum is not a function of `T`'s size and alignment, and proofs can't treat it as one
(`mach.value`). Shared code learns from the record of `T` which integer type it is.

### Review

Two reviewers who didn't write this text read it, one after the other. The first found 15 points. Three were unsound: a
trait's constant was read for any type parameter, so a hidden type or a logical argument could decide a layout, and the circle above was not refused. The
bounds are now a closed list without either, and the order rule covers the circle.

The second read the repaired text and tried about 30 ways to a circular size or a hidden type. It found no program that is
unsound. It did find that no rule said what the core checks, that `mach.value` contradicted `NonZero<T>`, that a bound could be too large to compute, and
spellings that the rule left open. All are repaired.

The second reviewer then checked those repairs. Two of them could still have led to an unsound kernel: the core's list held
ranges without saying what a range is, and `mach.value` forgot variants that may have no values. The core now lists the
comparisons themselves, and `mach.value` covers both cases. Six smaller points are repaired too. A last check
found two sentences that could be read in two ways, about a subtraction below 0 and about associated types. Both now say which.

## Rules

| Rule | Examples |
|---|---|
| `layout.spare` | `litmus-packages/spare-values/read-bound.accept.json`, `litmus-packages/spare-values/read-nothing-ruled-out.reject.json` |
| `layout.spare.read` | `litmus-packages/spare-values/nonzero-of-parameter.reject.json`, `litmus-packages/spare-values/nonzero.accept.json`, `litmus-packages/spare-values/read-arithmetic.reject.json`, `litmus-packages/spare-values/read-around-the-end.accept.json`, `litmus-packages/spare-values/read-associated-type.reject.json`, `litmus-packages/spare-values/read-bound.accept.json`, `litmus-packages/spare-values/read-chain.accept.json`, `litmus-packages/spare-values/read-circle-by-limit.reject.json`, `litmus-packages/spare-values/read-circle.reject.json`, `litmus-packages/spare-values/read-const-parameter-in-path.accept.json`, `litmus-packages/spare-values/read-const-parameter.accept.json`, `litmus-packages/spare-values/read-constant-with-parameters.accept.json`, `litmus-packages/spare-values/read-equal-layouts.reject.json`, `litmus-packages/spare-values/read-forms.accept.json`, `litmus-packages/spare-values/read-hidden-field.accept.json`, `litmus-packages/spare-values/read-huge.reject.json`, `litmus-packages/spare-values/read-known-trait-constant.accept.json`, `litmus-packages/spare-values/read-large.accept.json`, `litmus-packages/spare-values/read-logic-fn.reject.json`, `litmus-packages/spare-values/read-logical-parameter.reject.json`, `litmus-packages/spare-values/read-longest-run.reject.json`, `litmus-packages/spare-values/read-no-circle.accept.json`, `litmus-packages/spare-values/read-nothing-left.reject.json`, `litmus-packages/spare-values/read-nothing-ruled-out.reject.json`, `litmus-packages/spare-values/read-or.reject.json`, `litmus-packages/spare-values/read-other-spellings.accept.json`, `litmus-packages/spare-values/read-own-trait.reject.json`, `litmus-packages/spare-values/read-second-proof.accept.json`, `litmus-packages/spare-values/read-subtraction.accept.json`, `litmus-packages/spare-values/read-trait-constant.reject.json`, `litmus-packages/spare-values/read-tuple.reject.json`, `litmus-packages/spare-values/read-two-fields.reject.json`, `litmus-packages/spare-values/read-unknown-parameter.reject.json` |
| `core.check.spare` | `litmus-packages/spare-values/read-circle-with-parameters.reject.json`, `litmus-packages/spare-values/read-constant-with-parameters.accept.json`, `litmus-packages/spare-values/read-huge.reject.json`, `litmus-packages/spare-values/read-known-trait-constant.accept.json`, `litmus-packages/spare-values/read-large.accept.json`, `litmus-packages/spare-values/read-subtraction.accept.json` |
| `const.eval.order` | `litmus-packages/spare-values/read-circle-by-limit.reject.json`, `litmus-packages/spare-values/read-circle-with-parameters.reject.json`, `litmus-packages/spare-values/read-circle.reject.json`, `litmus-packages/spare-values/read-no-circle.accept.json` |
| `core.check.const.order` | `litmus-packages/spare-values/read-circle-with-parameters.reject.json`, `litmus-packages/spare-values/read-constant-with-parameters.accept.json` |
| `core.check.const.value` | `litmus-packages/spare-values/read-circle-with-parameters.reject.json`, `litmus-packages/spare-values/read-constant-with-parameters.accept.json` |
| `mach.value` | `litmus-packages/spare-values/maybe-empty-array.reject.json`, `litmus-packages/spare-values/read-const-parameter.accept.json`, `litmus-packages/spare-values/read-equal-layouts.reject.json` |

## Reworded rules

Both lose what RFC 0212 added about `#[spare(..)]`.

| Rule |
|---|
| `mod.spec.fields` |
| `syntax.attr` |

## Removed rules

`layout.spare.declare` and `layout.spare.param`, with their nine examples about the attribute. `nonzero` and
`nonzero-of-parameter` stay, and now cite `layout.spare.read`. `spec-mod` and `not-declared` live on as `read-hidden-field` and
`read-arithmetic`.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | An enum around a struct with a bound gets smaller. There is no attribute. |
| Contracts, logic and proofs | The size of such an enum is computed from the proof field. A proof that names the size can stop checking when the proof field is reworded. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | The values are recorded before proof fields are erased. |
| Modules, compilation and caching | The values that are read are part of a type's interface, for a private field and for a hidden field of a `spec mod` too. A change of them rechecks the users. |
| C interoperability | None. Types with a fixed layout keep it, and an enum with a `repr` keeps its tag. |
| Diagnostics | A circle through a bound is the error of RFC 0213. Nothing is reported when a proof field isn't read. |
| Trust model and Lean model | No new trusted fact: the kernel checks a proof. A struct's declaration in the core gets a list of comparisons with proofs, in the kernel and in the Lean model. The core's walk over constants gets one more edge. |

## Alternatives

**Keep the attribute (RFC 0212).** A size changes only when somebody means it. But hardly anybody would write it.

**Read proof fields and keep the attribute as optional.** It could state a fact that isn't read, and fix the values that are
used. A second proof field and a proof of the size do the same without anything new to learn. The attribute can still be added later, without
breaking a program.

**Ask the prover which values can't occur.** It finds more, but sizes would change with each improvement of the prover, and two
versions of the compiler would disagree.

**Look into logic fns.** `@(small(n))` would then work where the body is open. The rule would have to say how far to follow
calls, and a change to such a body would change the size of types in other packages.

## Prior art

Rust calls the unused values a [niche](https://rust-lang.github.io/unsafe-code-guidelines/glossary.html#niche). Its library sets
ranges with an [internal type](https://github.com/rust-lang/rust/blob/1ed841bfe850a21e08e4daeba6f4d1da9d17f9cc/library/core/src/num/niche_types.rs)
that stable code can't use, and the compiler trusts them. Other prior art is in RFC 0212.

## Unresolved questions

[The issue](../../issues/niches-from-proofs.md) asks the owner to accept this text. Nothing else is open.

[The build plan](../../issues/spare-values-build.md) has this as part of milestone 3.
