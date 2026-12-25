# RFC 0138: Constants

- **Status:** proposed
- **Issue:** issues/constants.md
- **Supersedes:** none

## Summary

A `const` follows one set of rules in a module, a function, an `impl` and a
trait, and its type decides whether it exists at run time or only in
proofs. A contract, a type and a pattern may name it. Every generic
declaration may take const parameters, and a constant may be text.

```proverb-loose
trait Cipher {
    const BLOCK: usize;
    fn encrypt(&self, block: &mut [u8; Self::BLOCK]);
}

const LIMIT: u32 = 1 << 20;
const NAME: Static<str> = "north";

fn set(x: u32) needs(@(x < LIMIT)) { .. }
```

No function of a program runs in the compiler. An initializer is a formula
over literals, other constants and the compiler's own operations.

This takes the place of RFC 0058, which is
[proposed in PR #181](https://github.com/nikhilgarg28/proverb/pull/181) and
was never accepted. Its decisions are [listed below](#what-rfc-0058-decided).
The draft RFC 0094
([PR #349](https://github.com/nikhilgarg28/proverb/pull/349)) stays as it
is: it says what a logical constant is, and this RFC says where one may be
declared. Several accepted rules get wider or change in one point; they are
[listed too](#accepted-rules-that-change).

The owner approved the design on 2026-12-25 and asked for text to be added.
Nothing of this RFC is built. No example has run: the cases are checked for
syntax only.

## Motivation

The compiler takes simple global constants and little else. Each line below
is refused today, by `main` and by the branch of PR #463:

```proverb-loose
fn set(x: u32) needs(@(x < LIMIT)) { .. }       // a constant in a contract
const MASK: usize = BLOCK - 1;                  // an operator
fn mix(x: u32) -> u32 { const POLY: u32 = 0xEDB8_8320; x ^ POLY }
trait Cipher { const BLOCK: usize; }
const NAME: Static<str> = "north";
```

The first two are already allowed by [chapter 3](../../spec/03-values-and-places.md)
and were never built. The others have no rule, or one that says no.

RFC 0058 answered part of this, with an evaluator that runs functions at
compile time. The owner has since said that he would rather not run
functions there for now. Without them most of RFC 0058's text is not
needed: no step limits, no order between bodies, no signature that waits
for a body.

## Design

The rules are in [chapter 138](../../spec/138-proposed-constants.md). This
section gives the reasons.

### Places

| Where | Named | What its initializer may use besides other constants |
|---|---|---|
| Module | `BLOCK` | Nothing |
| Block of a function | `BLOCK` | Nothing: not a local, a parameter or a generic parameter |
| `impl` | `Page::SIZE`, `Self::SIZE` | The parameters of the `impl` |
| Trait | `Aes::BLOCK`, `C::BLOCK` | `Self` and the parameters of the trait |

A local constant cannot use what differs between calls, because it has one
value. A `let` does that job, and proofs know the value of a `let`.

A type has one constant of each name, as it has one method of each name, so
`impl W<u32>` and `impl W<u64>` cannot both declare `K`. A trait gives each
type its own value.

No constant is defined by itself. This matters for proofs: a constant that is
one more than itself, or that holds a proof taken from itself, proves anything.
The rule follows everything that a constant names: other constants, sizes,
logic fns and the proofs in its initializer. If the way leads back to the same
constant with the same type arguments, that is an error.

What counts is what the constant uses, and not which declarations mention each other.
So these are accepted:

```proverb-loose
trait Int { const BITS: u32; type Unsigned: Int; }
impl Int for u32 { const BITS: u32 = 32; type Unsigned = u32; }

impl Cipher for Aes {
    const BLOCK: usize = 16;
    const FRAME: usize = Pad<Aes>::SIZE;    // needs only Aes::BLOCK
}
```

The arguments that a program gives matter. `T::Next::Next::N` is harmless for one
`T` and needs itself for another, though each implementation is fine alone. So a
declaration is judged again at the arguments a program gives it, as
[RFC 0124](0124-growing-generic-calls.md) does for functions. An error can
therefore show up in the program that brings two packages together. The compiler
looks again only at declarations that can lead to a constant or to the size of a
type, so a program without them pays nothing. A [small Lean model](../../spikes/constant-values/README.md) shows
that this is enough, and that looking at each implementation alone is not.

What holds a proof, a logical constant too, is also a definition for the proof
kernel. It follows the rules that logic fns have today
([RFC 0127](0127-types-that-contain-each-other.md),
[RFC 0099](0099-projected-bounds.md)), so that the kernel can take one definition
after another. One consequence is that adding a law to `Int` above, such as
`logic fn bits_ok() -> @(Self::BITS <= 128)`, makes `type Unsigned = u32` an
error, as RFC 0099 has it for every trait with laws. The law can stand in a trait
`SmallInt: Int` instead.

In generic code nothing is known of `C::BLOCK` but its type. A default
says nothing, since an `impl` may give another value. A trait that wants to
promise a limit declares a law, which is an existing feature.

### Initializers

The compiler computes a constant expression in one pass over what is
written: literals, names, operators, `size_of`, values, fields, elements,
`len()` and `if`. `match`, loops, `let` and calls are left out. `if` is
there because the larger of two sizes is a common need and no `max` can be
called. The compiler's own float operations are there too, as
[RFC 0060](0060-floats.md) and the owner's decision F12 say.

A constant may have another value in another configuration, through
`if cfg!(..)` as through two constants with `#[cfg]`, which
[RFC 0121](0121-asm-code.md) already allows. A type that names it then differs too. What RFC 0050
rules out stays an error: a `cfg!` in the text of a signature, as in
`fn f(x: [u8; if cfg!(debug_assertions) { 4 } else { 8 }])`. So a signature reads the same in
every configuration, and only what names the constant is checked again.

A constant in a generic `impl` is checked once, for every value of the
parameters, as a function is:

```proverb-loose
impl<const N: usize> Ring<N> {
    pub const HALF: usize = N / 2;          // accepted
    pub const BITS: usize = N * 8;          // rejected here: overflows for a large N
}
```

Rust reports this in the program that uses a bad `N`. Here the author of the
library sees it, and no use checks anything again. Where a limit on `N` is
needed, a function says so: `fn bits() -> usize needs(@(N <= 1000)) { N * 8 }`.

### Uses

A proof knows the value of a constant and nothing about how it was made.
The core holds each constant once, as a declaration with a name, so a table
of a thousand numbers is not repeated in each proof that mentions it. In
the compiled program a table is read where it lies and is not copied.

A constant may be a proof, which makes a check that costs nothing at run
time, or hold one:

```proverb-loose
const HEADER_IS_16: @(size_of<Header>() == 16) = _;
```

### Text

A text constant is a handle, an address with a length, to text in the program.
That is the accepted `Static<str>` of [RFC 0052](0052-static-data.md):

```proverb-loose
const NAME: Static<str> = "north";
struct Command { name: Static<str>, args: u32 }
const GO: Command = Command { name: NAME, args: 1 };

greet(&NAME);
greet(&GO.name);
s == *NAME
NAME.len()
match s { NAME => 1, _ => 0 }
```

A handle leads to its text as a `Box` or a `Ref` leads to its value, and is followed as
they are: by `*`, by a dot, and by an argument written with `&`. [RFC 0148](0148-deref.md)
says so for every such type, and this RFC adds nothing for `Static` alone. A literal is still the one thing
that is passed to a `&str` without a mark. The name of a constant in a pattern matches the text, since a
pattern has no `*`.

`const NAME: str` is an error, since a value of type `str` has no fixed size, and
so is `const NAME: &str`, since `&` is a mode and no part of a type. Both messages
suggest `Static<str>`. A table is a `[u32; 4]`, or a `Static<[u32]>` if its
type should not say the length.

### Const parameters

Every generic declaration takes them: functions, methods, types, traits,
`impl`s, logic fns and aliases. The type of one is any type whose values the
compiler can compare by content (`Literal` and `Structural`), text
included.

No expression in a type computes with a generic parameter. `[u8; N + 1]` is
refused, and `concat` takes a third length with `needs(@(K == N + M))`. The
one new form is the name of a constant, alone, as in `[u8; C::BLOCK]` or
`[u8; Self::HALF]`. While `C` is unknown it is equal only to itself, as an
associated type is, so type equality needs no arithmetic and no proof.

That form has two limits. The first is about types that only the running
program knows. Code that takes a trait value apart can read `C::BLOCK`, but
cannot have a `[u8; C::BLOCK]`, since its size is not known when the program
is compiled. So a method such as `encrypt` in the summary cannot be called
through a trait value. A trait for that use takes a slice and states its
length in `needs`.

The second is that a function could call itself with one constant after
another, without end. RFC 0124 refuses types that nest more than 128 deep,
and relied on there being no numbers computed from a parameter. A number that a
constant gives now nests deeper than the types and numbers it comes from, so the
same limit ends such a chain. How many different numbers a program uses does
not matter.

A function is checked once and compiled once for each value. In it `N` is a
number, which is faster than an argument, and some refusals of RFC 0128
depend on it.

## Rules

| Rule | Examples |
|---|---|
| `const.item` | `litmus-packages/constants/module-table.accept.json`, `litmus-packages/constants/box.reject.json`, `litmus-packages/constants/text-places.accept.json`, `litmus-packages/constants/text-reference.reject.json`, `litmus-packages/constants/text-unsized.reject.json`, `litmus-packages/constants/text-stored.accept.json` |
| `const.local` | `litmus-packages/constants/local.accept.json`, `litmus-packages/constants/local-static.accept.json`, `litmus-packages/constants/local-names-parameter.reject.json`, `litmus-packages/constants/local-names-generic.reject.json`, `litmus-packages/constants/text-in-trait.accept.json` |
| `const.impl` | `litmus-packages/constants/impl-value.accept.json`, `litmus-packages/constants/impl-parameter.accept.json`, `litmus-packages/constants/impl-overflow.reject.json`, `litmus-packages/constants/impl-guarded.accept.json`, `litmus-packages/constants/impl-twice.reject.json`, `litmus-packages/constants/impl-variant.reject.json`, `litmus-packages/constants/text-in-trait.accept.json` |
| `const.trait` | `litmus-packages/constants/trait-law.accept.json`, `litmus-packages/constants/trait-known.accept.json`, `litmus-packages/constants/trait-zero.accept.json`, `litmus-packages/constants/trait-no-limit.reject.json`, `litmus-packages/constants/trait-default-assumed.reject.json`, `litmus-packages/constants/trait-missing.reject.json`, `litmus-packages/constants/trait-own-first.accept.json`, `litmus-packages/constants/hidden-type-value.accept.json`, `litmus-packages/constants/default-size.accept.json`, `litmus-packages/constants/law-in-initializer.accept.json`, `litmus-packages/constants/text-in-trait.accept.json`, `litmus-packages/constants/hidden-type-label.accept.json`, `litmus-packages/constants/default-needs-its-trait.reject.json`, `litmus-packages/constants/constant-of-self.accept.json` |
| `gen.trait` | `litmus-packages/constants/trait-known.accept.json`, `litmus-packages/constants/trait-missing.reject.json` |
| `syntax.item` | `litmus-packages/constants/trait-known.accept.json`, `litmus-packages/constants/no-value.reject.json` |
| `const.logical.place` | `litmus-packages/constants/logical-places.accept.json`, `litmus-packages/constants/logical-in-code.reject.json` |
| `const.expr` | `litmus-packages/constants/module-table.accept.json`, `litmus-packages/constants/forms.accept.json`, `litmus-packages/constants/calls.reject.json`, `litmus-packages/constants/match.reject.json`, `litmus-packages/constants/cfg-value.accept.json`, `litmus-packages/constants/law-in-initializer.accept.json` |
| `const.eval.supplied` | `litmus-packages/constants/forms.accept.json`, `litmus-packages/constants/float-exact.accept.json`, `litmus-packages/constants/float-nan.reject.json`, `litmus-packages/constants/text-length.accept.json`, `litmus-packages/constants/user-operator.reject.json` |
| `const.eval` | `litmus-packages/constants/impl-guarded.accept.json`, `litmus-packages/constants/overflow.reject.json`, `litmus-packages/constants/branch-not-taken.accept.json`, `litmus-packages/constants/value-too-large.reject.json`, `litmus-packages/constants/float-nan-parameter.reject.json` |
| `const.eval.order` | `litmus-packages/constants/any-order.accept.json`, `litmus-packages/constants/cycle.reject.json`, `litmus-packages/constants/cycle-through-size.reject.json`, `litmus-packages/constants/cycle-through-logic.reject.json`, `litmus-packages/constants/cycle-through-static.reject.json`, `litmus-packages/constants/cycle-through-instance.reject.json`, `litmus-packages/constants/cycle-through-default.reject.json`, `litmus-packages/constants/members-any-order.accept.json`, `litmus-packages/constants/cycle-through-supertrait.reject.json`, `litmus-packages/constants/cycle-through-law.reject.json`, `litmus-packages/constants/cycle-through-associated-type.reject.json`, `litmus-packages/constants/default-size.accept.json`, `litmus-packages/constants/cycle-through-where.reject.json`, `litmus-packages/constants/cycle-through-bound.reject.json`, `litmus-packages/constants/implementations-in-a-circle.accept.json`, `litmus-packages/constants/size-behind-pointer.accept.json`, `litmus-packages/constants/own-wrapper.accept.json`, `litmus-packages/constants/cycle-through-own-wrapper.reject.json`, `litmus-packages/constants/cycle-through-type.reject.json`, `litmus-packages/constants/cycle-through-field.reject.json`, `litmus-packages/constants/cycle-through-range.reject.json`, `litmus-packages/constants/cycle-far-away.reject.json`, `litmus-packages/constants/default-needs-its-trait.reject.json`, `litmus-packages/constants/cycle-size-of-itself.reject.json`, `litmus-packages/constants/cycle-through-static-proof.reject.json`, `litmus-packages/constants/cycle-through-equal-type.reject.json`, `litmus-packages/constants/cycle-through-subtrait-proof.reject.json`, `litmus-packages/constants/types-without-end.accept.json`, `litmus-packages/constants/size-behind-handle.accept.json`, `litmus-packages/constants/cycle-through-member-tables.reject.json`, `litmus-packages/constants/cycle-through-hidden-call.reject.json`, `litmus-packages/constants/bound-names-no-constant.accept.json`, `litmus-packages/constants/sized-by-own-constants.accept.json`, `litmus-packages/constants/logic-grows-without-constants.accept.json`, `litmus-packages/constants/constant-of-self.accept.json` |
| `const.target` | `litmus-packages/constants/usize-max.accept.json`, `litmus-packages/constants/usize-max-past.reject.json` |
| `ops.float.exact` | `litmus-packages/constants/float-exact.accept.json`, `litmus-packages/constants/float-nan.reject.json` |
| `const.use` | `litmus-packages/constants/impl-value.accept.json`, `litmus-packages/constants/usize-max.accept.json`, `litmus-packages/constants/contract.accept.json`, `litmus-packages/constants/contract-fails.reject.json`, `litmus-packages/constants/private-fields-whole.accept.json`, `litmus-packages/constants/private-fields-inside.reject.json`, `litmus-packages/constants/borrowed.accept.json` |
| `const.compile` | `litmus-packages/constants/module-table.accept.json`, `litmus-packages/constants/compile-written.reject.json`, `litmus-packages/constants/borrowed.accept.json`, `litmus-packages/constants/aligned-borrow.reject.json`, `litmus-packages/constants/hidden-type-table.accept.json` |
| `const.proof` | `litmus-packages/constants/proof.accept.json`, `litmus-packages/constants/proof-false.reject.json` |
| `types.class.literal` | `litmus-packages/constants/proof.accept.json` |
| `types.static.form` | `litmus-packages/constants/handle-of-expression.reject.json`, `litmus-packages/constants/text-stored.accept.json`, `litmus-packages/constants/handle-of-parameter.accept.json` |
| `text.lit.bare` | `litmus-packages/constants/text-compared.accept.json`, `litmus-packages/constants/text-result.accept.json`, `litmus-packages/constants/text-unmarked.reject.json`, `litmus-packages/constants/text-compared-handle.reject.json`, `litmus-packages/constants/byte-literal-number.reject.json` |
| `ops.pat.const` | `litmus-packages/constants/text-pattern.accept.json`, `litmus-packages/constants/pattern-of-parameter.reject.json` |
| `types.param.const` | `litmus-packages/constants/proof-as-parameter.reject.json`, `litmus-packages/constants/parameter-places.accept.json`, `litmus-packages/constants/parameter-types.accept.json`, `litmus-packages/constants/parameter-float.reject.json` |
| `types.param.const.value` | `litmus-packages/constants/parameter-places.accept.json`, `litmus-packages/constants/parameter-assigned.reject.json` |
| `gen.trait.logical` | `litmus-packages/constants/parameter-places.accept.json` |
| `types.arg.const` | `litmus-packages/constants/arguments.accept.json`, `litmus-packages/constants/argument-arithmetic.reject.json`, `litmus-packages/constants/argument-type.reject.json`, `litmus-packages/constants/trait-constant-length.accept.json`, `litmus-packages/constants/numbers-that-end.accept.json`, `litmus-packages/constants/cfg-in-length.reject.json` |
| `types.arg.const.hidden` | `litmus-packages/constants/hidden-type-value.accept.json`, `litmus-packages/constants/hidden-type-length.reject.json`, `litmus-packages/constants/hidden-type-argument.reject.json`, `litmus-packages/constants/hidden-type-wrapped.reject.json`, `litmus-packages/constants/hidden-method-parameter.reject.json`, `litmus-packages/constants/hidden-type-borrow.reject.json`, `litmus-packages/constants/hidden-type-label.accept.json`, `litmus-packages/constants/hidden-type-table.accept.json`, `litmus-packages/constants/hidden-method-text.accept.json`, `litmus-packages/constants/hidden-type-in-contract.accept.json` |
| `gen.any.layout` | `litmus-packages/constants/hidden-type-layout.reject.json`, `litmus-packages/constants/hidden-type-in-field.reject.json`, `litmus-packages/constants/hidden-type-behind-pointer.reject.json` |
| `types.arg.const.same` | `litmus-packages/constants/argument-same.accept.json`, `litmus-packages/constants/argument-proved-equal.reject.json`, `litmus-packages/constants/trait-constant-length.accept.json`, `litmus-packages/constants/trait-constant-length-fixed.reject.json` |
| `types.arg.const.infer` | `litmus-packages/constants/infer-from-result.accept.json`, `litmus-packages/constants/infer-nothing.reject.json` |
| `types.array` | `litmus-packages/constants/length-constant.accept.json`, `litmus-packages/constants/length-not-usize.reject.json`, `litmus-packages/constants/sized-by-own-constants.accept.json` |
| `gen.const.once` | `litmus-packages/constants/checked-once-needs.accept.json`, `litmus-packages/constants/checked-once-unstated.reject.json` |
| `gen.compile.const` | `litmus-packages/constants/compiled-per-value.accept.json`, `litmus-packages/constants/hidden-type-argument.reject.json` |
| `gen.compile` | `litmus-packages/constants/compiled-per-value.accept.json` |
| `elab.dictionary` | `litmus-packages/constants/compiled-per-value.accept.json` |
| `gen.any.compile` | `litmus-packages/constants/hidden-type-length.reject.json` |
| `gen.recursion` | `litmus-packages/constants/numbers-without-end.reject.json`, `litmus-packages/constants/numbers-that-end.accept.json`, `litmus-packages/constants/type-without-end.reject.json`, `litmus-packages/constants/numbers-by-trait-argument.reject.json` |
| `gen.impl.const` | `litmus-packages/constants/impl-every-value.accept.json`, `litmus-packages/constants/impl-one-value.reject.json` |
| `gen.impl.coherence` | `litmus-packages/constants/impl-overlap.reject.json` |
| `core.syntax.const.item` | `litmus-packages/constants/core-order.accept.json` |
| `core.check.const.item` | `litmus-packages/constants/core-order.accept.json`, `litmus-packages/constants/core-value-type.reject.json`, `litmus-packages/constants/cycle-through-logic.reject.json`, `litmus-packages/constants/members-any-order.accept.json`, `litmus-packages/constants/cycle-through-supertrait.reject.json`, `litmus-packages/constants/cycle-through-where.reject.json`, `litmus-packages/constants/implementations-in-a-circle.accept.json`, `litmus-packages/constants/own-wrapper.accept.json` |

`const.compile` and `gen.compile.const` say where data lies and how often
code is compiled, which no program can see. Their examples show that the
values are right; the build tests the rest on the compiled code.
`gen.impl.coherence` has a rejected example only, since `gen.impl.const` has
the accepted one, two implementations that differ in the element type. The
other rules without a rejected or an accepted example share a case with the
rule beside them in the table.

## Accepted rules that change

| Rule | From | Change |
|---|---|---|
| `const.item`, `types.class.literal`, `types.static.form`, `text.lit.bare` | RFC 0052, chapter 15 | A proof is `Literal`; a const argument and a constant of a type parameter form handles; a bare literal also as a result and in a comparison |
| `const.expr`, `const.eval`, `const.use` | Chapter 3, RFC 0121 | `if`, `size_of`, fields, elements, `len()`. RFC 0121 says that a constant's value has no control flow, and its decided case `litmus-packages/asm-code/cfg-if-in-a-constant.reject.json` expects that error. K1 decides otherwise, and the owner agreed that the case becomes an accepted one. The build that adds `if` changes it |
| `core.check.trait.acyclic` | RFC 0099 | A trait carries laws if it has a logical constant or one with a proof in it. One with only run-time constants does not |
| `gen.recursion` | RFC 0124 | A const argument may be a constant of a parameter, whose value nests one deeper than the types in its path |
| `static.align` | RFC 0128 | A constant that is borrowed counts too, not only one behind a `Static<T>` |
| `gen.any.layout` | RFC 0012 | The body of a trait value type has no length that is a constant of a hidden type, also inside the types it names |
| `gen.any.compile` | RFC 0012 | A parameter whose constant is a length is compiled once for each type, as one bounded `Closed` is; a method with a const parameter has no entry in a member table |
| `gen.compile`, `elab.dictionary` | Chapters 7 and 17 | A development build also compiles a function once for each const argument |
| `gen.trait`, `gen.trait.logical` | Chapter 7 | Constants are members; a logical parameter may have any logical type |
| `ops.pat.const`, `gen.impl.coherence`, `types.param.const`, `types.array`, `syntax.item` | Chapters 2, 7, 30 and 31 | As chapter 138 says |

## What RFC 0058 decided

| Decision | Here |
|---|---|
| C1: no `const fn`; a constant may call any function | Changed: it calls none. There is still no `const fn` |
| C2: no arithmetic with a const parameter in a type | Kept |
| C3: a proof knows only the value | Kept |
| C4: a const parameter's type is `Literal` and `Structural` | Kept |
| C5, C8, C13: what may be evaluated, and its limits | Gone with the calls. A value still takes at most 256 MiB |
| C6: one compiled body for all values of a parameter | Changed: one for each value |
| C7: a type that is too large is an error at the use that gives the value | Kept, and no longer a rule of its own: `mach.value.size` of the accepted RFC 0112 says it. It is found when a program is built, since only then are all uses known |
| C9: how macros use it | Left to the macros RFC |
| C10, widened by F12: exact float operations in constants | Kept |
| C11: no constants in traits | Changed: traits declare them |
| C12: a value never chooses an implementation | Kept |

## Interactions

| Area | Effect |
|---|---|
| Trait values | They carry the constants of their trait, which code reads as values. A length or const argument cannot be a constant of a hidden type |
| Types and interfaces | Trait and `impl` constants, const and logical parameters on every declaration, `C::BLOCK` as a length. No type equality needs a proof |
| Contracts, logic and proofs | A contract may name a run-time constant, and sees its value. The proof search gets a number for a number, so it does no more work. A larger value is looked up by name when a proof asks for a part of it |
| Ownership and permissions | A constant is `Literal`, so it holds no permission and no linear value. |
| Erasure and runtime behavior | Scalars are written in the code; other values lie in read-only data once. Proof constants and logical constants are erased |
| Modules, compilation and caching | A constant's value depends on declarations only, so a signature still needs no body. A change to a value checks again what names the constant. A module spec shows the initializer of a constant (RFC 0051), and nothing changes there. A function is compiled again for each new value of a const parameter |
| C interoperability | A text constant gives C an address through `Static<str>::as_ptr`, as RFC 0052 says. `c"..."` is unchanged |
| Diagnostics | Codes in use: P0200, P0203 (no such constant), P0219 (a second one), P0237 (numbers without end), P0262 (not `Literal`), P0312, P0901 (a program that is not built). Codes that builds under way have taken, and that are not on `main` yet: P0294 and P0295 (a computed argument, an `impl` for one value), P0330 (not a constant expression). New codes, numbered by the build: a constant that needs its own value; an operation in a constant that fails; a local constant that names a parameter. A failed proof names the constant and its value |
| Trust model and Lean model | No new trust. The core checks a constant's value against its type, as it checks a literal, so the compiler's arithmetic is not believed for proofs. The Lean model gains constant declarations first |

## Alternatives

- **Run functions at compile time** (RFC 0058). It would widen what an
  initializer may contain and change nothing else here, so it can still
  come, as its own RFC.
- **Check a constant of a generic `impl` at each use**, as Rust does. More
  constants are accepted, but an error shows up in the user's program, and
  every use is checked again.
- **`trait Cipher<const BLOCK: usize>` in place of trait constants.** Every
  generic function would have to repeat the parameter.
- **`const NAME: str`**, a name for the text itself. It is shorter to write. It
  would be a second way to say the same, and the one place where a declared
  type has no fixed size. Comparing and matching need rules for handles
  anyway, for text in a field.
- **`greet(NAME)`**, a handle passed to a `&T` with no mark. It looks like the
  literal it stands for. `Static` would be the only type that is followed
  without a mark, and the call would not show that it lends.
- **`const NAME: &str`**, as in Rust. `&` would be a type in this one place.
- **A built-in that joins texts**, `concat!(ROOT, "/north")`. It can be added
  later. Nothing else in an initializer makes new text.

- **One graph of declarations for every constant**, whatever its arguments, as
  RFC 0099 has for laws. It is simpler, and it refuses
  `impl Int for u32 { type Unsigned = u32; }` and a constant that uses a wrapper of
  its own type, which numeric code has everywhere.
- **A check of each implementation where it is declared**, and none at the arguments
  that a program gives. Errors would never move to another package. It misses
  constants without a value, as the Lean model shows, unless it also follows every
  associated type to the end, bounded or not.

## Prior art

Rust has the same four places. It evaluates `const fn`s, checks a constant
of a generic `impl` when it is used, and does not allow `[u8; Self::SIZE]`
in generic code on stable. Its text constant is a `&'static str`. Swift's
integer generic parameters allow no arithmetic in types either. Verus reads
a constant in a proof as a function without parameters, as the core does
here.

## Unresolved questions

None. K1 to K9 of the [issue](../../issues/constants.md) are decided. Until
[RFC 0148](0148-deref.md) is built, `greet(&NAME)` is written `greet(&NAME.get())`.

The build goes in these steps, each with the Lean model first:

1. A constant in contracts and logic, as a declaration of the core. Then
   operators, conversions, `size_of`, fields, elements and `if`.
2. Constants of an `impl` in contracts, lengths and arguments, and `MIN` and
   `MAX` for each target.
3. Constants and statics in functions.
4. Const and logical parameters on every declaration, and inference from
   the result.
5. Constants in traits, and constants that hold proofs.
6. `[u8; C::BLOCK]`.
7. Text: `Static<str>` in constants, fields and arrays, and
   `b".."` with its type `[u8; N]`.
8. `==` and patterns on text, and `c".."`.

Each step runs its cases as tests on every backend, and compares the
compiler with the Lean model on the exported programs. The benchmarks of the
stages it touches are recorded before and after.
