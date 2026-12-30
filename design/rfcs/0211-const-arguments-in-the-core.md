# RFC 0211: const arguments in the core

- **Status:** draft
- **Issue:** issues/constants.md
- **Supersedes:** none

## Summary

[RFC 0138](0138-constants.md) already says which const parameters and lengths a program may write. The core can only hold two of them today: a
number, and a const parameter of type `usize`. This RFC says how it holds the rest:

```proverb-loose
struct Flag<const ON: bool, const C: char> {}          // a parameter of another type
struct Named<const NAME: Static<str>> {}
fn pad<C: Cipher>(b: [u8; C::BLOCK]) -> [u8; C::BLOCK] { b }     // the constant of a type parameter as a length
fn mark<C: Cipher>(c: &C) -> Flag<C::WIDE, 'x'> { .. }           // or as an argument
```

No program means anything new, and none is refused that RFC 0138 accepts. One thing gets weaker: in generic code, a proof doesn't learn the value of a
constant that is made from the size of a type parameter, see [below](#sizes).
Accepting this RFC authorizes the build of steps 4 and 6 of RFC 0138 on it.

## Motivation

[RFC 0210](0210-constants-in-the-core.md) left this open, since both need a value inside a type. Two ways around that were tried on paper:

- **A hidden empty type for each value**, `Flag<true>` as `Flag<True>`. Then `Flag<C::WIDE>` with `WIDE = C::BLOCK > 16` has no hidden type to
  name that is also `True` once `C` is known.
- **A hidden const parameter for each constant**, `pad<C, const B: usize>(b: [u8; B])`. An implementation that
  gives `type Buf = [u8; C::BLOCK]` has nowhere to put `B`: its head doesn't mention it.

## Design

A const argument in the core is one of three things. An array length is a const argument of type `usize`.

```proverb-loose
enum ConstArg {
    Value(Data),                   // 16, true, 'x', "north", (1, 2), Unit::Meter
    Param(Name),                   // N
    Constant(Path, Vec<Arg>),      // C::BLOCK, or Self::HALF of a generic impl: which constant, at which arguments
}
```

`Value` and `Param` are what lengths have today, with more kinds of values. `Constant` is written as an associated type is, and also covers a constant
of an `impl` without a trait.

**In a proof** a value is its snapshot, a parameter is a variable of type `Snap<T>`, and a constant is the logic fn that RFC 0210 gives it.
So `b.len() === C::BLOCK` holds for a `b: [u8; C::BLOCK]`.

**When two are the same.** Two values are the same when they are written the same, part by part. A handle to static data counts as what it points to.
A parameter is the same only as itself. A constant is the same as the same constant at the same arguments. Which bound or implementation
gives it makes no difference, as for associated types. Nothing is proved to find any of this out, so type checking doesn't search.

**When a constant becomes a value.** As soon as its arguments have no type parameter and no const parameter left, it is replaced by its value. The compiler
hands the core a table with the value of each constant that a program uses in this way. The kernel checks each one once, in the order of the table, and
one may only use those before it. After that it's a lookup. A constant that isn't in the table stays unknown, and
no function that needs it is compiled. So `pad<Aes>(b)` takes a `[u8; 16]`. `Pad<C>::SIZE` stays as it is, even where `Pad` says `SIZE = C::BLOCK`,
as `types.arg.const.same` asks.

**In a compiled function** every const argument that isn't erased is a value: `gen.compile.const` compiles a function once for each. The core refuses an instance
that would need the constant of a hidden type, `types.arg.const.hidden`.

### Sizes

With `[u8; C::BLOCK]` the size of a type can depend on a constant, and `size_of<T>()` lets a constant depend on a size. Together they can make a circle that
no declaration shows:

```proverb-loose
trait Int { const LEN: usize; type Unsigned: Int; }
struct Buf<D: Int> { b: [u8; D::Unsigned::LEN] }
impl<C> Int for Pad<C> { const LEN: usize = if size_of<C>() == 0 { 1 } else { 0 }; type Unsigned = Pad<C>; }
impl Int for K { const LEN: usize = 1; type Unsigned = Pad<Buf<K>>; }
```

`Pad<Buf<K>>::LEN` asks for the size of `Buf<K>`, which is `K::Unsigned::LEN`, and that is `Pad<Buf<K>>::LEN` again. It would be 1 if it is 0, and 0 if it isn't.
The type checker refuses a program that uses it, since it follows the arguments (`const.eval.order`). The core doesn't, and a proof in
generic code could still put the two equations together:

- `size_of<Buf<D>>() === D::Unsigned::LEN` for every `D`
- `Pad<C>::LEN === if size_of<C>() == 0 { 1 } else { 0 }` for every `C`

The rule `core.check.const.size` takes away the second one. A constant whose initializer asks for the size or alignment of a type that names a type parameter, or
names a constant that does, has no known value in generic code. A proof there knows its type and nothing more. Once
the arguments are known the value comes from the table, where a circle can't stand.

```proverb-loose
impl<C> Pad<C> { const SIZE: usize = size_of<C>(); const TWICE: usize = 2 * 8; }
fn f<C>() { prove!(Pad<C>::TWICE === 16); }                  // accept
fn g<C>() { prove!(Pad<C>::SIZE === size_of<C>()); }         // reject: core.check.const.size
fn h() { prove!(Pad<u32>::SIZE === 4); }                     // accept
```

Code that needs `g` can write `size_of<C>()` itself instead of naming the constant. Constants in generic code aren't on main yet, so no program loses a
proof. The initializer is checked as before: that a product in it fits is still proved where it is written.
Its function can't prove that it returns something unknown, so the core takes it without a body, and a compiled one returns the value from the table.

**Why this is enough.** Take any program's constants in this order. The ones made from sizes get the value in the table, or any value if they
aren't there. No equation says more about them. Every other constant then has a value by RFC 0210, whose
[Lean model](../../spikes/constant-values/README.md) has nothing about sizes. With all constants fixed, a size depends only on the parts of its type
([types.decl.finite](../../spec/02-types.md)). And each value in the table was worked out from equations that hold for this choice. So all equations hold at once, and
nothing false follows from them. This is an argument on paper. The Lean model of it comes first in the build.

## Rules

The proposed text is in [chapter 138](../../spec/138-proposed-constants.md).

| Rule | Examples |
|---|---|
| `core.syntax.const.arg` | `litmus-packages/constants/trait-constant-argument.accept.json`, `litmus-packages/constants/trait-constant-argument-fixed.reject.json` |
| `core.check.const.arg` | `litmus-packages/constants/trait-constant-argument.accept.json`, `litmus-packages/constants/trait-constant-argument-fixed.reject.json` |
| `core.check.const.size` | `litmus-packages/constants/size-known-later.accept.json`, `litmus-packages/constants/size-in-generic-proof.reject.json`, `litmus-packages/constants/size-circle.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None in what a program may write. |
| Contracts, logic and proofs | The length of a `[u8; C::BLOCK]` is known to be `C::BLOCK`. A fact `C::BLOCK === 16` still makes no two types the same. A constant made from the size of a type parameter is unknown in generic code. |
| Ownership and permissions | None. A const argument holds no permission. |
| Erasure and runtime behavior | None. A compiled function sees only values. |
| Modules, compilation and caching | An instance is told apart by its values as well, so a cache key contains them. The key that `typeid` compares contains them too, and a type with an unknown constant has none, as one with `N` has none today. Each value is worked out and checked once in a program. |
| C interoperability | None. |
| Diagnostics | A type shows `C::BLOCK` as it is written, and a value once it is known. |
| Trust model and Lean model | The core's comparison of types gets the third case and more kinds of values. The kernel checks each value in the table against the constant's initializer, and a function that returns a constant made from a size is trusted to return that value. So the compiler's arithmetic is not trusted. The Lean model comes first. |

## Alternatives

- **Hidden types or hidden parameters** instead of values: see the motivation. Both fail on programs that RFC 0138 accepts.
- **Refuse the circle where it is declared.** A draft of this RFC had a rule on which lengths and sizes may name an associated type of a type
  parameter. A review broke it in two ways, and closing those would have refused ordinary code such as `struct Session<S: Suite> { key: [u8; S::Cipher::KEY] }`.
- **Follow every constant at the arguments that a program uses**, as `const.eval.order` does in the type checker. Then the core would
  have to check a generic function again for each use.
- **Leave it out.** Then `[u8; C::BLOCK]` stays unsupported, and a hash or a cipher that is generic over its block size needs a `Vec` or a length
  passed by hand.

## Prior art

Rust's stable const generics accept a number or a parameter as an argument, and refuse `[u8; C::BLOCK]` for a type parameter `C`. Its unstable
`generic_const_exprs` and `min_generic_const_args` work on that; the second also treats such a constant like an associated type.

## Unresolved questions

None for Nikhil beyond accepting it. The build goes in this order: the Lean model of the third case and of values, the kernel, the type checker,
then the refusals. The examples here are written by hand and have not been run.
