# 60. Proposed: floating-point numbers (RFC 0060)

**Every rule in this chapter is proposed by
[RFC 0060](../design/rfcs/0060-floats.md), which is a draft. None is
accepted and none is implemented.** If the RFC is accepted, the `types.`
rules join chapter 2, the `ops.` rules join chapter 6, `gen.std.float`
joins chapter 7, and the `core.` rules join chapter 13. Revised rules are
marked "revised" and replace their namesakes. The chapter also extends
two rules of RFC 0058 (proposed), `ops.float.exact` and
`const.eval.supplied`; the extensions are stated in prose below, since
those rules are not yet on the main branch.

The decisions behind each rule are F1 to F13 of
[issues/floats.md](../issues/floats.md). The floats are `f32` and `f64`;
other widths are left to
[float-extra-widths](../issues/float-extra-widths.md), and elementary
functions to [float-elementary-functions](../issues/float-elementary-functions.md).

## Types and literals

`types.primitive`, revised: unchanged, except that its sentence on
literals defers to `types.float.literal` for floats.

r[types.float.literal]
A float literal has type `f32` or `f64`, by suffix or by its uses
(`types.primitive`). A decimal literal denotes the value of that type
nearest its exact decimal value, ties to even. It is an error if the
nearest value is an infinity, or if the literal is not zero and the
nearest value is a zero. A hexadecimal float literal (`0x1.8p3`) must be
exactly representable. No literal denotes an infinity or a NaN; std's
constants `INFINITY`, `NEG_INFINITY` and `NAN` give them, `NAN` being the
bits `0x7FC00000` for `f32` and `0x7FF8000000000000` for `f64`.

```
let a = 0.1f32;          // accept: the binary32 nearest 1/10
let b = 1e39f32;         // reject: types.float.literal (rounds to infinity)
let c = 1e-50f32;        // reject: types.float.literal (a nonzero literal rounds to zero)
let d = 0x1.8p3f64;      // accept: 12.0 exactly
```

`types.float.opaque`, revised: A float has a snapshot and a model
(`types.float.model`). No law beyond those that follow from its model's
definitions holds for float arithmetic; in particular none of real
arithmetic.

r[types.float.model]
The snapshot of a float of width `W` is its bit pattern, a `Nat` below
`2^W`; `a === b` holds exactly when the bits are equal, so `0.0 !== -0.0`
and NaNs with different bits are different snapshots. The model is a
value of std's logical type `Ieee<EXP, PREC>` (`Ieee32 = Ieee<8, 24>` for
`f32`, `Ieee64 = Ieee<11, 53>` for `f64`): `Nan`, an infinity of either
sign, or a finite value with its sign, zeros included. Every NaN has the
model `Nan`. std implements `Model` for each float type by decoding the
bits. In contracts, `x == y` on floats is the model's relation, IEEE
equality, under which `Nan` equals nothing and the two zeros are equal;
`x < y` is IEEE less-than, false when either side is `Nan`.

```
fn clamp01(x: f32) -> (r: f32)
    gives(@(0.0 <= r && r <= 1.0))
{
    if x < 0.0 { 0.0 } else if x > 1.0 { 1.0 } else { x }
}                        // reject: types.float.model (when x is NaN, r is x and 0.0 <= r is false)
```

## Operations

`ops.float.exact`, as RFC 0058 states it, extended: the rule covers every
primitive of `ops.float.prims`, not only `+`, `-`, `*`, `/`, negation and
the comparisons. Each gives the result IEEE 754 defines for binary32 and
binary64 with rounding to nearest, ties to even, whenever that result is
not a NaN, on every target and backend and in the compiler's evaluator.

r[ops.float.prims]
The operations on floats that the language provides as primitives are:
`+`, `-`, `*`, `/`; `%`, the remainder with the sign of the dividend,
which is exact; negation, which changes the sign bit only; `sqrt`;
`mul_add(a, b, c)`, `a * b + c` rounded once; `floor`, `ceil`, `trunc`,
`round` (ties away from zero) and `round_ties_even`; the comparisons
`==`, `!=`, `<`, `<=`, `>`, `>=`, by IEEE 754 (a NaN is unordered and
the two zeros are equal); the conversions of `ops.float.convert`; and
`to_bits` and `from_bits` (`ops.float.bits`). None aborts or needs a
proof: a division by zero gives an infinity or a NaN. Each is reached
through a std method or operator whose body is the primitive. Every
other float method of std (`abs`, `copysign`, `min`, `max`, `clamp`,
`total_cmp`, `is_nan`, ...) is std code with a checked body.

```
fn half_sum(a: f64, b: f64) -> f64 { (a + b) / 2.0 }      // accept
fn hyp(a: f64, b: f64) -> f64 { (a * a + b * b).sqrt() }  // accept
```

r[ops.float.nan]
When an operation of `ops.float.prims` other than negation, `to_bits`
and `from_bits` gives a NaN, which NaN it gives is chosen when it runs,
and may differ between two runs of the same operation; a proof knows only
that it is a NaN. Moves, copies, negation, `to_bits` and `from_bits`
keep or change exactly the bits they say.

```
fn nan_bits() -> (r: u32) gives(@(r === 0x7FC0_0000)) {
    let n = 0.0f32 / 0.0;
    n.to_bits()
}                        // reject: ops.float.nan (only that r is the bits of some NaN is known)

fn boxed(tag: u64) -> (r: f64)
    needs(@(tag < pow2(51)))
    gives(@(r.to_bits() === 0x7FF8_0000_0000_0000 + tag))
{ f64::from_bits(0x7FF8_0000_0000_0000 + tag) }           // accept
```

r[ops.float.env]
Every float operation rounds to nearest, ties to even. Subnormal inputs
and results are kept. The floating-point environment (rounding mode,
exception flags, traps) cannot be read or changed by a program, and no
operation's result depends on it. A backend compiles with these
semantics or rejects the program for its target.

`ops.float.bits`, revised: `f32` converts to and from `u32`, and `f64` to
and from `u64`, keeping every bit. The snapshot of a float is its bits
(`types.float.model`), so `to_bits` and `from_bits` are the identity on
snapshot content, and both round trips hold.

`ops.int.convert` and `ops.as.value`, revised: `x as T` is also defined
between floats and integers and between the two float types, by
`ops.float.convert`.

r[ops.float.convert]
`as` keeps the value. An integer converts to a float with `as` when every
value of the integer type is exactly a value of the float type (`i32`,
`u32` and narrower to `f64`; `i16`, `u16` and narrower to `f32`); `f32`
converts to `f64` with `as`. A float converts to an integer with `as`
when it is not a NaN and its value rounded toward zero is a value of the
integer type, an obligation at the use. No other `as` between floats or
from or to a float is defined. std provides the rest by name:
`F::round_from(x)` rounds an integer or an `f64` to the nearest float of
`F`, ties to even; `T::try_from(x)` gives `Some` exactly when `x as T`
would be defined; `T::saturating_from(x)` clamps to `T`'s range and gives
`0` for a NaN.

```
fn widen(x: i32) -> f64 { x as f64 }                       // accept
fn wide(x: u64) -> f64 { x as f64 }                        // reject: ops.float.convert (not every u64 is an f64)
fn narrow(x: f64) -> f32 { x as f32 }                      // reject: ops.float.convert
fn count(x: f64) -> i32 { x as i32 }                       // reject: ops.float.convert (nothing says x fits)
fn count2(x: f64) -> i32 needs(@(0.0 <= x && x < 100.0)) { x as i32 }   // accept
```

r[ops.float.pattern]
A float literal is not a pattern. A comparison with `==` takes its place.

```
fn is_zero(x: f64) -> bool { match x { 0.0 => true, _ => false } }   // reject: ops.float.pattern
fn is_zero2(x: f64) -> bool { x == 0.0 }                              // accept
```

## Library

r[gen.std.float]
`f32` and `f64` implement `PartialEq` and `PartialOrd` by IEEE 754
comparison, `Copy`, `Clone`, the operator traits `Add`, `Sub`, `Mul`,
`Div`, `Rem` and `Neg` with no bound, and none of `Eq`, `Ord`, `Hash` or
`Structural`. `x.total_cmp(&y)` is IEEE 754 `totalOrder`, under which two
floats are equal exactly when their bits are. std's `Total<F>` holds an
`F`, with `F`'s layout; its model is the bits; it implements `Eq`, `Ord`,
`Hash`, `Literal` and `Structural` by `totalOrder`. The same order is a
logic fn on `Ieee` (`Ieee::total_le`), where `Nan` is above every other
value.

```
fn sort_keys<T: Ord>(v: &mut [T]) { .. }
fn a(v: &mut [f64]) { sort_keys(v) }                       // reject: gen.std.float (f64 is not Ord)
fn b(v: &mut [Total<f64>]) { sort_keys(v) }                // accept
```

## Constant evaluation

`const.eval.supplied`, as RFC 0058 states it, extended: on `f32` and
`f64` the compiler evaluates every primitive of `ops.float.prims`, with
the results `ops.float.exact` gives. A NaN result of any of them other
than negation and `from_bits` is a compile error at the constant
expression, as RFC 0058 says for `+ - * /`.

```
const SQRT2: f64 = 2.0f64.sqrt();                          // accept
const BAD: f64 = (-1.0f64).sqrt();                         // reject: const.eval.supplied (a NaN)
```

## Core

r[core.syntax.float]
The core's float type `float(w)` takes `w` in 32 and 64. A float constant
carries its width and its bits. The primitives of `ops.float.prims` are
core primitives, declared in `D` like the others (`core.check.prim`),
each on one width.

r[core.check.float]
The core states each float primitive's result with the prelude's
bit-level definitions (`Float.add_bits`, `Float.lt_bits`,
`Float.is_nan_bits` and the others), which take the exponent and
precision widths as arguments and give the IEEE 754 result's bits, with
one fixed NaN pattern when the result is a NaN. A comparison's result is
the prelude's decider applied to the operands' contents, so that each arm
of a `case` on it knows the outcome. The result of any other primitive
that can give a NaN is `if is_nan_bits(v) { n } else { v }`, where `v` is
the definition applied to the operands' contents and `n` is a fresh
variable of that operation alone with the fact `is_nan_bits(n)`. A float
constant's bits must be below `2^w`. The core names no std definition.
