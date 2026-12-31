# RFC 0219: Enums use the bounds in proof fields

- **Status:** draft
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
remains, and is accepted: the compiler already orders fields itself, so an edit to a struct can change its size today.

## Design

### What is read

```proverb
struct Digit { d: u8, ok: @(d >= 48 && d <= 57) }          // 246 spare values
struct Port  { n: u16, ok: @(n != 0) }                     // one
struct Below<const N: u8> { n: u8, ok: @(n < N) }          // 246 for Below<10>
```

These are not read:

| Proof field | Why |
|---|---|
| `@(small(n))`, for a logic fn `small` | Its body may be private, and changing it would change sizes far away |
| `@(from < to)`, two fields | Neither field alone has a value that can't occur, or only its largest or smallest |
| `@(n % 2 === 0)` | It rules out no run of values |
| `@(n < 10 \|\| n > 20)` | Rare |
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

For a parameter `T` nobody can write `value != 0`. So the struct is read once `T` is known, and `T::zero_value()` then counts as
a constant, since its body is `0`. That holds for a logic fn of a trait that takes no arguments and is `open`: callers may
rely on the body of an open one (`logic.fn.open`). `zero_value` becomes `open` in `std`. Other calls are not looked into.

RFC 0212 had a separate rule for a parameter, because a value declared once had to be proved for every choice of the other
parameters. Here each type is read by itself, with the implementation that it uses.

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

What matters is that nobody reads the variant of the `Option` in that time.

| Case | What prevents it |
|---|---|
| The function reads `o`, or passes it on, while `s` is broken | `o` is lent to `s` until the arm ends, and `s` must be whole then (`values.open.borrowed`) |
| It returns, breaks or uses `?` in between | The same: the borrow ends there |
| It passes `s` on, or lends `&mut s.nanos` | `s` must be whole to be passed (`values.open.close`). A field that a proof field mentions can't be lent exclusively by itself (P0313) |
| It aborts | Nothing runs after that (`values.open.sound`) |
| Another thread reads `o` | `&mut` is exclusive. The rule reads fields of integer type only, never an `Atomic` |
| The payload is moved out | An enum has no open state, so the whole `Option` is gone (`values.open.enum`) |
| The value is built in parts, as a `Slot` or a partial value (RFC 0216) | A union has no spare values, so an `Option` around it keeps a tag |
| Assembly writes the field | It writes through a borrow of the place, under the same rules (`asm.mem.right`) |
| C writes the field | C is trusted to keep what the declaration says, proof fields included |
| `&mut Nanos` is turned into `&mut u32` (RFC 0187, a draft) | A writable view has to give back a valid source for every value that could be written |

The compiler has to follow three things. It must not tell LLVM that the field is always in its range. It must read the
variant before a destructor of the payload runs, since a destructor may leave its fields as it likes. And a view of an
`Option<Nanos>` as an `Option<u32>` has to compare the layouts, which differ.

### Cost

Reading a proof field is one walk over its proposition, for each struct and each choice of its arguments. It has not been measured. Running
code does what RFC 0212 describes.

### How the kernel learns it

The kernel need not trust the reader. The declaration in the core lists the runs of values with a proof that the struct's facts exclude them,
and the kernel checks it. The proof is the proof field itself and a step of arithmetic. Where a run depends on a parameter, the proof
is generic, and the kernel computes the run once the parameter is known. A mistake in the reader can then give a type
another size than the chapter says, but can't make an enum confuse two variants.

## Rules

| Rule | Examples |
|---|---|
| `layout.spare` | `litmus-packages/spare-values/read-bound.accept.json`, `litmus-packages/spare-values/read-nothing-ruled-out.reject.json` |
| `layout.spare.read` | `litmus-packages/spare-values/nonzero-of-parameter.reject.json`, `litmus-packages/spare-values/nonzero.accept.json`, `litmus-packages/spare-values/read-arithmetic.reject.json`, `litmus-packages/spare-values/read-around-the-end.accept.json`, `litmus-packages/spare-values/read-bound.accept.json`, `litmus-packages/spare-values/read-closed-logic-fn.reject.json`, `litmus-packages/spare-values/read-const-parameter.accept.json`, `litmus-packages/spare-values/read-forms.accept.json`, `litmus-packages/spare-values/read-hidden-field.accept.json`, `litmus-packages/spare-values/read-logic-fn.reject.json`, `litmus-packages/spare-values/read-logical-parameter.reject.json`, `litmus-packages/spare-values/read-longest-run.reject.json`, `litmus-packages/spare-values/read-nothing-ruled-out.reject.json`, `litmus-packages/spare-values/read-or.reject.json`, `litmus-packages/spare-values/read-second-proof.accept.json`, `litmus-packages/spare-values/read-two-fields.reject.json`, `litmus-packages/spare-values/read-type-parameter.accept.json` |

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
| Diagnostics | None. Nothing is reported when a proof field isn't read. |
| Trust model and Lean model | No new trusted fact: the kernel checks a proof. The Lean model gets the reader, so that it computes the same sizes. |

## Alternatives

**Keep the attribute (RFC 0212).** A size changes only when somebody means it. But hardly anybody would write it.

**Read proof fields and keep the attribute as optional.** It could state a fact that isn't read, and fix the values that are
used. A second proof field and a proof of the size do the same without anything new to learn. The attribute can still be added later, without
breaking a program.

**Ask the prover which values can't occur.** It finds more, but sizes would change with each improvement of the prover, and two
versions of the compiler would disagree.

**Look into logic fns.** `@(small(n))` would then work where the body is visible. A change to such a body would change the
size of types in other packages.

## Prior art

Rust calls the unused values a [niche](https://rust-lang.github.io/unsafe-code-guidelines/glossary.html#niche). Its library sets
ranges with an [internal type](https://github.com/rust-lang/rust/blob/1ed841bfe850a21e08e4daeba6f4d1da9d17f9cc/library/core/src/num/niche_types.rs)
that stable code can't use, and the compiler trusts them. Other prior art is in RFC 0212.

## Unresolved questions

[The issue](../../issues/niches-from-proofs.md) asks the owner to accept this text. Nothing else is open.

[The build plan](../../issues/spare-values-build.md) has this as part of milestone 3.
