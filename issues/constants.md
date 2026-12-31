# How do constants behave?

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0138; constants in contracts, functions, traits and text; const parameters on traits
- **Rules:** `const.item`, `const.expr`, `const.eval`, `const.use`, `const.local`, `const.impl`, `const.trait`, `const.proof`, `text.lit.bare`, `types.param.const`, `types.arg.const`, `types.arg.const.hidden`, `gen.recursion`, `gen.compile.const`

## Scope

The owner asked on 2026-12-25 for a proposal on how constants should behave
in modules, functions, traits and generic parameters, both run-time and
logical, with the gaps of the compiler and a plan.
[RFC 0138](../design/rfcs/0138-constants.md) is that proposal.

## Decision

| # | Question | Options | Answer |
|---|---|---|---|
| K1 | May an initializer use `if`? | (a) yes, but no `match`, loops or calls; (b) no | (a) |
| K2 | When is a constant of a generic `impl` checked? | (a) once, for every value; (b) at each use | (a) |
| K3 | May a type name a constant of a type parameter, `[u8; C::BLOCK]`? | (a) yes, alone, and built last; (b) no | (a) |
| K4 | How is a function with a const parameter compiled? | (a) once for each value; (b) one body for all | (a) |
| K5 | May a constant be a proof or hold one? | (a) yes; (b) no | (a) |
| K6 | May a `Static<T>` be passed as it is where a `&T` is expected? | (a) yes; (b) no, it is followed as every such type is | (b), and it is followed by `.*`, RFC 0148 |
| K7 | May an initializer use `len()` of a text, array or slice? | (a) yes; (b) no | (a) |
| K8 | Can a constant join texts, `concat!(ROOT, "/north")`? | (a) not now; (b) yes | (a) |
| K9 | May the type of a constant be `str` or `[T]`? | (a) yes, `const NAME: str = "north"`; (b) no, it is `Static<str>` | (b), see 10:45 |

## Log

### 2026-12-25, proposal

The proposal put K1 to K5 to the owner, with (a) recommended for each. He
answered "RFC is good, thanks. Let's also extend it with whatever we need to
support const strs?" (09:09 UTC, thread "Design how consts should behave").
That is read as (a) for all five. He was told so, and may still object.

### 2026-12-25, text

K6, K7 and K8 were put to him at once. He then asked why strings are special
among constants. They are not, except that their type has no fixed size, and a
constant's size is known from its value. That gave K9.

### 2026-12-25, K9 decided

Asked "Do you want `const NAME: str = "north"`?", the owner answered "If we
can make it work, hell yeah!" (09:24 UTC). He was told that K6 to K8 go with
(a) unless he objects.

### 2026-12-25, first review

A fresh review of the RFC found four serious holes, and the text was changed. A
constant could hold a proof taken from itself through a logic fn. A trait value
type could have a part whose size only the running program knows, and a
function called with such a type could not be compiled. And a function could
call itself with one number after another, without end. The review also found
that K1 reverses a decided example of RFC 0121,
`litmus-packages/asm-code/cfg-if-in-a-constant.reject.json`. That example needs
the owner's word before a build changes it.

### 2026-12-25, second review

A second fresh review looked at those changes. A constant could still take its
proof from itself, through a supertrait, an inherited law or the bound on an
associated type. The rule now treats a constant as a logic fn without
parameters, and says what a declaration uses. `main` refuses the first two when
they are written with logic fns, and has no such bounds yet. The review also
found lengths that hide behind a wrapper or a field, methods with a const
parameter in a trait value, and borrows of constants aligned to more than 4096.

### 2026-12-25, third review

A third fresh review found one more way, a `where` clause on a trait, and that
the rule refused implementations that name each other through an associated type,
which is common in numeric code. `const.eval.order` listed what counts, and the
list was wrong both times. It is now a definition: meeting a bound with an
implementation uses each definition that can be reached from that
implementation, and only a definition that uses itself is an error. For hidden
types the rule now says the one thing that a constant can be used for, its
value, in place of what it can not. Chains of numbers are limited by how many
different ones there are, 1,000 for one const parameter.

### 2026-12-25, fourth review

A fourth fresh review broke both definitions again. A constant could need itself
through a type, by an associated type or a field, since only definitions counted
and types did not. The exception for `Aes::BLOCK`, "that one member", was
wrong for a generic implementation. For hidden types, a method's own type
parameter counted as carried by a trait value when it may be a wrapper.

### 2026-12-25, fifth review

`const.eval.order` was split into values and definitions, with a check at each
implementation that followed its associated types to the end. A Lean model of that
check was proved sound for constants. A fifth fresh review found what the
model did not say: sizes of types, associated types without a bound, equality
bounds and statics escaped the check, with a false proof as the result. It also
found that the limit of 1,000 values refuses a large program with many message
types, and that a check to the end refuses harmless types that grow.

The rule now has no list of places. It judges what
RFC 0124 already judges, each declaration at the arguments that the program gives
it, and follows everything that is named there. The [model](../spikes/constant-values/README.md)
is about this rule. The limit is the 128 levels of RFC 0124 for numbers too.

### 2026-12-25, K9 again

After an explanation of what `str`, `[T]` and `&` mean, the owner asked "maybe const
for str should still be Static<str>?" (10:32 UTC) and "What do we gain by having
str as const when we already plan to have static<str>" (10:45 UTC). Little: the
rules that let a handle be compared, matched and passed are needed for text in a
field anyway. So K9 is (b), and `const.unsized` is gone. He was told so.

### 2026-12-25, `cfg!` in a constant

The owner asked whether `if cfg!(..)` in a constant lets configuration change a
type (10:19 UTC). It does, as two constants with `#[cfg]` do today. The proposal
is to allow it, and to keep `cfg!` out of the text of a signature, as RFC 0050
decided. Whether RFC 0121's example
`litmus-packages/asm-code/cfg-if-in-a-constant.reject.json` becomes an accepted one waits for his
answer.

### 2026-12-25, sixth review

A sixth fresh review looked only at the rewritten `const.eval.order`, the revision of
`gen.recursion` and `types.arg.const.hidden`. It found no way to prove something false,
and eight smaller problems. Two were programs that got through although a constant has no
value or a chain has no end: a constant that only a member table leads to, and
numbers that grow through a const argument of a trait. The others were ordinary programs that the text
refused or left open: a struct whose lengths are its own constants, a contract that
names a hidden type's constant, a type that only meets a bound, logic fns that grow
without any constant, and a trait with a constant of type `Self`. Each has a sentence and an
example now. The eighth, that `numbers-that-end.accept` is refused, was a
misreading of a sentence that is now more explicit. These changes have been checked by their
author only.

### 2026-12-25, K6 to K8 and `cfg!`

Asked to take the recommendations for K6, K7, K8 and `cfg!`, the owner answered
"Rest of it sounds good - though tell me about greet(name) without & - what's the
rationale and what is the equivalent of this for other types that aren't const
or static?" (21:57 UTC). So K7 and K8 are (a), a constant may use
`if cfg!(..)`, and RFC 0121's example becomes an accepted one in the build that
adds `if`.

For K6 there is no equivalent. An argument carries the mark of its parameter for
every other type, and `ops.deref.dot` says that it is written `*r`. So (b) was
recommended (21:59 UTC). The owner asked what it takes to allow `&NAME` (22:00 UTC). That is
not a rule about constants: it is the trait `Deref`, which std does not declare yet, and
one rule for every type that implements it. The owner agreed that it becomes an RFC of its own,
[RFC 0148](../design/rfcs/0148-deref.md) (22:04 UTC), and then decided that it is explicit
and follows Zig: `greet(&NAME.*)` (22:37 UTC).

### 2026-12-25, accepted

The owner accepted RFC 0138 and RFC 0148 together (23:31 UTC, [decision](../design/decisions/rfc-0138-accepted.md)).
`x.*` is built first, and the rest of the constants after it. The issue stays open until it is built.

### 2026-12-30, constants in the core

While constants in traits were built, the declaration that RFC 0138 adds to the core turned out not to
be needed: a logic fn and a function say the same. Nikhil chose that on a card (15:46 UTC,
[decision](../design/decisions/trait-constants-from-functions.md)).
[RFC 0210](../design/rfcs/0210-constants-in-the-core.md) records it.

A fresh review of the first draft found that the plan to carry a const parameter of another type than
`usize` as a hidden type can't express `Flag<C::WIDE>`. That part is out, and is designed together with
`[u8; C::BLOCK]`. The reviews also found that
a constant could follow an implementation that is built from itself. So an initializer in generic code may no longer name
`C::Unsigned::FLAG`, which RFC 0138 allowed. Nikhil accepted the RFC with that
change (16:18 UTC, [decision](../design/decisions/rfc-0210-accepted.md)).
A Lean model of it showed one more circle, through a supertrait. Nikhil agreed to refuse that too (16:34 UTC).

### 2026-12-30, const arguments in the core

[RFC 0211](../design/rfcs/0211-const-values-in-the-core.md) lets the core hold const arguments of other types than `usize`. Nikhil accepted it (18:08 UTC,
[decision](../design/decisions/rfc-0211-accepted.md)).

`[u8; C::BLOCK]` was in its first draft. A size may need a constant that needs that size, and two reviews broke every
rule that judges one declaration at a time. It gets RFC 0213. Nikhil chose that the core follows the arguments of a whole program
itself, as `const.eval.order` does (17:51 UTC).

### 2026-12-30, a constant of a type parameter as a length

[RFC 0213](../design/rfcs/0213-lengths-from-constants.md) lets the core hold `[u8; C::BLOCK]`. Nikhil accepted it (19:47 UTC,
[decision](../design/decisions/rfc-0213-accepted.md)). A review found a circle that `const.eval.order` misses, through an associated type of a type that a trait value
hides. The RFC revises that rule.

### 2026-12-31, laws that name a model or a const parameter

`Structural` (RFC 0052) and traits with a const parameter (RFC 0138) both stop at the same place: a trait's interface in the core depends on model types only.
[RFC 0220](../design/rfcs/0220-what-a-law-may-name.md) lets it also take a model function and the value of a const parameter. It was accepted on 2026-12-31.

Its review found that two bounds on one trait with different arguments (`T: Paged<4> + Paged<8>`) are refused when the trait has a supertrait: the core looks up a
supertrait's laws by the trait's name alone (`slotOrder` in the model). The build of RFC 0220 has to look them up by the arguments too, since such bounds are the
normal case for const parameters.

### 2026-12-31, RFC 0220 is built

The core, its model and the elaborator let a law name a value's model and a const parameter. Supertraits' laws are looked up by the arguments too, so
`T: Paged<4> + Paged<8>` works. std has `Structural` for the integers, `char`, `bool` and `()`, and its derive works for structs and enums. A type with a
model written by hand gets P0261. `Structural` for tuples waits until logic can read a tuple's snapshot, and for arrays, slices and `str` until they have `Eq`.

### 2026-12-31, tuples, arrays and slices

`==`, `Eq` and `Structural` cover arrays and slices, and `Structural` covers tuples of up to 12 components. `str` still has none of them, since a text's
bytes can't be read yet (`text.bytes`).
