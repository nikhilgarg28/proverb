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

No program means anything new, with one exception. An implementation in generic code may no longer give an associated type whose size needs a
constant like `C::Unsigned::LEN`, see [below](#sizes). RFC 0138 allowed that, but the compiler has never built it.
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
    Value(Data),                      // 16, true, 'x', "north", (1, 2), Unit::Meter
    Param(Name),                      // N
    Constant { of: Evidence, name },  // C::BLOCK: a constant of a trait, with the evidence that says which implementation
}
```

`Value` and `Param` are what lengths have today, with more kinds of values. `Constant` is written as an associated type is.

**In a proof** a value is its snapshot, a parameter is a variable of type `Snap<T>`, and a constant is the logic fn that RFC 0210 gives it.
So `b.len() === C::BLOCK` holds for a `b: [u8; C::BLOCK]`.

**When two are the same.** Two values are the same when they are written the same, field by field, and a parameter only as itself.
A constant is compared by its trait, its name, its arguments and its evidence. Nothing is proved to find that out, so type checking
doesn't search.

**When a constant becomes a value.** As soon as its arguments have no type parameter and no const parameter left, it is replaced by its value. The compiler
hands the core the value of each constant that a program uses in a type, once, and the kernel checks it against the constant's logic fn. After that it's a
lookup. So `pad<Aes>(b)` takes a `[u8; 16]`. `Pad<C>::SIZE` stays as it is, even where `Pad` says `SIZE = C::BLOCK`,
as `types.arg.const.same` asks.

**In a compiled function** every const argument is a value: `gen.compile.const` compiles a function once for each. The core refuses an instance
that would need the constant of a hidden type, `types.arg.const.hidden`.

### Sizes

With `[u8; C::BLOCK]` the size of a type can depend on a constant, and `size_of<T>()` lets a constant depend on a size. RFC 0210 refuses an initializer that names
`C::Unsigned::LEN`, since an implementation may refer to itself through `Unsigned`. The same circle is possible through a size:

```proverb-loose
trait Int { const LEN: usize; type Unsigned: Int; type Out; }
impl<C: Int> Int for A<C> { const LEN: usize = 1; type Unsigned = A<C>; type Out = [u8; C::Unsigned::LEN]; }
impl<C: Int> Int for B<C> { const LEN: usize = if size_of<C::Out>() == 0 { 1 } else { 0 }; type Unsigned = B<C>; type Out = u8; }
impl Int for K { const LEN: usize = 1; type Unsigned = B<A<K>>; type Out = u8; }
```

`B<A<K>>::LEN` asks for the size of `A<K>::Out`, which is `K::Unsigned::LEN`, and that is `B<A<K>>::LEN` again. It would be 1 if it is 0, and 0 if it isn't. No
implementation names itself, and each is fine where it is declared.

So the rule gets a second half, `const.impl.projected.size`:

- An initializer that asks for the size of a type counts as naming the constants that the size needs. `size_of<Buf<C::Unsigned>>()` is an error if
  `Buf<T>` holds a `[u8; T::LEN]`.
- An implementation with type parameters may not give an associated type whose size needs a constant by a path with an associated type of a type parameter. So
  `type Out = [u8; C::Unsigned::LEN]` is an error, and `[u8; C::LEN]` and `Ptr<[u8; C::Unsigned::LEN]>` are fine: a pointer's
  size needs no length.

`size_of<C::Out>()` in an initializer builds today and stays allowed. The first line of the example is the one that is refused.

The small [Lean model](../../spikes/constant-values/README.md) of RFC 0210 covers this without a new proof. The size of an associated type is one more
thing that evidence gives, beside the constants. With the rule, what it reads has the same form as what a constant reads, and then
`all_work` says that all of them can be worked out. The model doesn't contain the program above: evidence there never leads through an associated type, which is what
the rule makes true.

## Rules

The proposed text is in [chapter 138](../../spec/138-proposed-constants.md).

| Rule | Examples |
|---|---|
| `core.syntax.const.arg` | `litmus-packages/constants/trait-constant-argument.accept.json`, `litmus-packages/constants/trait-constant-argument-fixed.reject.json` |
| `core.check.const.arg` | `litmus-packages/constants/trait-constant-argument.accept.json`, `litmus-packages/constants/trait-constant-argument-fixed.reject.json` |
| `const.impl.projected.size` | `litmus-packages/constants/size-of-associated.accept.json`, `litmus-packages/constants/size-through-associated.reject.json`, `litmus-packages/constants/size-in-initializer.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None in what a program may write, but for `const.impl.projected.size`. |
| Contracts, logic and proofs | The length of a `[u8; C::BLOCK]` is known to be `C::BLOCK`. A fact `C::BLOCK === 16` still makes no two types the same. |
| Ownership and permissions | None. A const argument holds no permission. |
| Erasure and runtime behavior | None. A compiled function sees only values. |
| Modules, compilation and caching | An instance is told apart by its values as well, so a cache key contains them. Each value is worked out and checked once in a program. |
| C interoperability | None. |
| Diagnostics | A type shows `C::BLOCK` as it is written, and a value once it is known. |
| Trust model and Lean model | The core's comparison of types gets the third case and more kinds of values. The kernel checks each value against its logic fn, so the compiler's arithmetic is not trusted. The Lean model comes first. |

## Alternatives

- **Hidden types or hidden parameters** instead of values: see the motivation. Both fail on programs that RFC 0138 accepts.
- **Refuse `size_of<C::Out>()` in an initializer** instead of the length in the associated type. That would break programs that build today,
  and the other half breaks none.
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
