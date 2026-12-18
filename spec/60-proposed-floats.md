# 60. Proposed: floating-point numbers (RFC 0060)

**Every rule in this chapter is proposed by
[RFC 0060](../design/rfcs/0060-floats.md), which is proposed. None is
accepted and none is implemented.** If the RFC is accepted, the `types.`
rules join chapter 2, the `ops.` rules join chapter 6, the `gen.` rules
join chapter 7, `logic.eq.equiv` replaces its namesake in chapter 5, and
the `core.` rules join chapter 13. Revised rules are marked "revised" and
replace their namesakes. RFC 0058 (proposed) already states
`ops.float.exact` and `const.eval.supplied` for every primitive of
`ops.float.prims`; this chapter relies on them and does not restate them.

The decisions behind each rule are F1 to F15 of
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
(`types.float.model`). No law holds for float arithmetic beyond those
that follow from the definitions its model is stated with; in particular
no law of real arithmetic.

r[types.float.model]
The snapshot of a float of width `W` is its bit pattern, of the bounded
integer type `Nat32` or `Nat64` (`types.logical.snapshot.int`), as for
`u32` and `u64`; `snap!(a) === snap!(b)` holds exactly when the bits are
equal, so NaNs with different bits are different snapshots, and logical
code reads the bits as `as_nat(snap!(x))`. The model is a
value of std's logical type `Ieee<EXP, PREC>` (`Ieee32 = Ieee<8, 24>` for
`f32`, `Ieee64 = Ieee<11, 53>` for `f64`): `Nan`, an infinity of either
sign, or a finite value with its sign, zeros included. Every NaN has the
model `Nan`. std implements `Model` for each float type by decoding the
bits. Every relation and operation on `Ieee` is defined through the
prelude's bit-level definitions after encoding its operands, so it is
total on every `Ieee` value, normalized or not. A float named in logical
code is its model (`logic.capture`), so `a === b` there compares models:
it holds for any two NaNs, and not for `0.0` and `-0.0`. In contracts, `x == y` on
floats is the model's relation, IEEE equality, under which `Nan` equals
nothing and the two zeros are equal; `x < y` and `x <= y` are IEEE's
order, false when either side is `Nan` (`logic.eq.equiv`).

```
fn same(a: f32, b: f32) needs(@(!(a == a) && !(b == b))) gives(@(a === b)) {}   // accept: both models are Nan

fn clamp01(x: f32) -> (r: f32)
    gives(@(0.0 <= r && r <= 1.0))
{
    if x < 0.0 { 0.0 } else if x > 1.0 { 1.0 } else { x }
}                        // reject: types.float.model (when x is NaN, r is x and 0.0 <= r is false)
```

## Logic

`logic.eq.equiv`, revised: as before, except its last sentence: the
comparisons `<`, `<=`, `>`, `>=` on a logical type are its order, from
`PartialOrder` (`gen.std.logical`); on `Int` and `Nat` they are built in.

`gen.std.logical`, revised: the table gains a trait between
`PartialEquiv` and `TotalOrder`.

| Trait | Members and laws |
|---|---|
| `PartialOrder: PartialEquiv` | `le(a, b) -> Prop`; transitive; `le(a, b) && le(b, a)` exactly when `equiv(a, b)`. `a < b` is `le(a, b) && !equiv(a, b)` |
| `TotalOrder: Equiv + PartialOrder` | `le` is total |

`Ieee` implements `PartialEquiv` and `PartialOrder` by IEEE equality and
order, and neither `Equiv` nor `TotalOrder`.

## Operations

r[ops.float.prims]
The operations on floats that the language provides as primitives are:
`+`, `-`, `*`, `/`; `%`, whose result is `a - n * b` computed exactly,
where `n` is the exact quotient of `a` by `b` rounded toward zero (not the
rounded `a / b`), always representable, with `a`'s sign when it is zero
(`-4.0 % 2.0` is `-0.0`), NaN when `b` is a zero or `a` an infinity, and
`a` when `b` is an infinity and `a` is finite (C's `fmod`); negation, which changes
the sign bit only; `sqrt` (`sqrt(-0.0)` is `-0.0`); `mul_add(a, b, c)`,
`a * b + c` rounded once; `floor`, `ceil`, `trunc`, `round` (ties away
from zero) and `round_ties_even`; the comparisons `==`, `!=`, `<`, `<=`,
`>`, `>=`, by IEEE 754 (a NaN is unordered and the two zeros are equal);
the conversions of `ops.float.convert`; and `to_bits` and `from_bits`
(`ops.float.bits`). None aborts. Only `as` from a float to an integer, and
std's `trunc_from` built on it, have an obligation; no other needs a proof, and a division by zero gives an
infinity or a NaN. Each is reached through a std method or operator whose
body is the primitive. Every other float method of std (`abs`,
`copysign`, `min`, `max`, `clamp`, `total_cmp`, `is_nan`, ...) is std
code with a checked body. `min` and `max` are IEEE 754-2019
`minimumNumber` and `maximumNumber` (a NaN operand is ignored; `-0.0` is
below `0.0`), `minimum` and `maximum` its `minimum` and `maximum` (a NaN
operand gives a NaN).

```
fn half_sum(a: f64, b: f64) -> f64 { (a + b) / 2.0 }      // accept
fn hyp(a: f64, b: f64) -> f64 { a.mul_add(a, b * b).sqrt() }  // accept
```

r[ops.float.nan]
When `+`, `-`, `*`, `/`, `%`, `sqrt`, `mul_add`, a rounding to an
integral value, or a conversion between the float types gives a NaN,
which NaN it gives is chosen when it runs, and may differ between two runs
of the same operation; a proof knows only that it is a NaN. Moves,
copies, negation, `to_bits` and `from_bits` keep or change exactly the
bits they say.

```
fn nan_bits() -> (r: u32) gives(@(r === 0x7FC0_0000)) {
    let n = 0.0f32 / 0.0;
    n.to_bits()
}                        // reject: ops.float.nan (only that r is the bits of some NaN is known)

use std::logical::pow2;
fn boxed(tag: u64) -> (r: f64)
    needs(@(tag < pow2(51)))
    gives(@(as_nat(snap!(r)) === 0x7FF8_0000_0000_0000 + tag))
{ f64::from_bits(0x7FF8_0000_0000_0000 + tag) }           // accept
```

r[ops.float.env]
The default rounding mode is nearest, ties to even. Operations with
an explicit rounding rule in `ops.float.prims` use that rule. Subnormal inputs
and results are kept. The floating-point environment (rounding mode,
exception flags, traps) cannot be read or changed by a program, and no
operation's result depends on it. Every place where foreign code can
enter Proverb (an exported function, or a Proverb function passed to
foreign code as a callback) sets the default control settings (round to
nearest, ties to even; no flush of subnormals to zero; exceptions masked)
on entry when they differ, and puts the caller's control settings back on
return. The sticky exception flags are not control settings: no Proverb
operation reads them, and after a call into Proverb they are unspecified
(an operation may have raised one). A function called through `extern`
must return with the control settings it was called with, an obligation
trusted like its contract; it may change the flags. Every backend compiles every float
operation with these semantics on every target: where a target lacks an
instruction that gives the exact result, or carries floats in registers
that change them (x87), the operation is carried out by a routine
(`ops.float.routines`). Proverb's own calling convention never passes a
float through x87 registers. On a target whose C convention returns
floats in x87 registers (32-bit x86), a float crossing that return in
either direction keeps its value but may have a signalling NaN quieted
(its quiet bit set, every other bit kept): a trusted contract of an
`extern fn` cannot state the bits of a NaN it returns, and the proved
postcondition of an exported function or a callback holds of the value
it returns, which its C caller receives with the same quieting. Floats
passed as arguments there go through memory and keep every bit.

r[ops.float.routines]
A backend may use a native operation or compiler builtin only when the
selected compiler, target and options give the specified result on every
input without calling a foreign math or soft-float routine. Otherwise it
uses a routine written in Proverb in std, proved against the prelude's
bit-level definition. This rule covers calls introduced by compilation
and linking, including exceptional paths.

`ops.float.bits`, revised: `f32` converts to and from `u32`, and `f64` to
and from `u64`, keeping every bit. The snapshot of a float is its bits
(`types.float.model`), so `to_bits` and `from_bits` are the identity on
snapshot content; the lemmas `bits_round_trip` and `float_round_trip`
keep their names and statements.

`ops.int.convert` and `ops.as.value` (RFC 0003, accepted), revised:
`x as T` is also defined between floats and integers and between the two
float types, by `ops.float.convert`. `ops.split`, revised: a float to
integer `as` is a proved operation, like a narrowing integer `as` under
`ops.as.value`.

r[ops.float.convert]
`as` keeps the value. An integer converts to a float with `as` when every
value of the integer type is exactly a value of the float type (`i32`,
`u32` and narrower to `f64`; `i16`, `u16` and narrower to `f32`); `usize`
and `isize` never do, since their width depends on the target. `f32`
converts to `f64` with `as`. A float converts to an integer with `as`
when its value is an integer that is a value of the integer type, an
obligation at the use. No other `as` between floats or from or to a float
is defined. std provides the rest by name: `F::round_from(x)` converts an
integer or an `f64` to `F` by IEEE 754 `convertFromInt` or
`convertFormat`, ties to even, giving an infinity only when the rounded
value overflows `F` (the `f64` just above `f32::MAX` rounds to
`f32::MAX`), and a NaN for a NaN; its body is the same primitive as `as`.
`T::trunc_from(x)` drops the fractional part, with the obligation that
`x` is not a NaN and its value rounded toward zero is a value of `T`.
`T::try_from(x)` gives `Some` exactly when `x as T` would be defined;
`T::saturating_from(x)` truncates, clamps to `T`'s range and gives `0`
for a NaN.

```
fn widen(x: i32) -> f64 { x as f64 }                       // accept
fn wide(x: u64) -> f64 { x as f64 }                        // reject: ops.float.convert (not every u64 is an f64)
fn narrow(x: f64) -> f32 { x as f32 }                      // reject: ops.float.convert
fn count(x: f64) -> i32 { x as i32 }                       // reject: ops.float.convert (nothing says x fits)
fn count2(x: f64) -> i32 needs(@(0.0 <= x && x < 100.0)) { x as i32 }   // reject: ops.float.convert (x may have a fraction)
fn count3(x: f64) -> i32 needs(@(0.0 <= x && x < 100.0)) { i32::trunc_from(x) }   // accept
```

r[ops.float.pattern]
No pattern matches a float value: neither a literal, nor a named
constant, nor a range. A comparison takes its place.

```
fn is_zero(x: f64) -> bool { match x { 0.0 => true, _ => false } }   // reject: ops.float.pattern
fn is_zero2(x: f64) -> bool { x == 0.0 }                              // accept
```

## Library

`gen.std`, revised: replace the sentence on floats with the following.
Floats implement `PartialEq` and `PartialOrd` and neither `Eq` nor `Ord`.
Their model is the `Ieee` value of `types.float.model`.

r[gen.std.float]
`f32` and `f64` implement `PartialEq` and `PartialOrd` by IEEE 754
comparison, `Copy`, `Clone`, the operator traits `Add`, `Sub`, `Mul`,
`Div`, `Rem` and `Neg` with no bound, the class `Literal` (RFC 0052),
and none of `Eq`, `Ord`, `Hash` or
`Structural`. `x.total_cmp(&y)` is IEEE 754 `totalOrder`, under which two
floats are equal exactly when their bits are. std's
`#[derive(Copy, Literal)] pub struct Total<F>(pub F)` has `F`'s layout. `Total<f32>` and
`Total<f64>` are `Copy`, and their `Clone` is a copy (`*self`), which
keeps every bit: a field-wise `Clone` could not be proved, since a
float's `Clone` contract keeps only its model, under which NaN payloads
may differ, while `Total`'s model is the bits. Its model is the logical
type `TotalBits<W>`, the bits, whose `Equiv` is `===` and whose
`TotalOrder` is the prelude's `Float.total_le_bits`; it implements
`PartialEq`, `Eq`, `PartialOrd`, `Ord`, `Hash` and
`Structural` by `totalOrder`. `Ieee` has a different total order,
`Ieee::total_le`, with `Nan` above every other value; the two agree on
non-NaN operands.

```
fn largest<T: Ord + Copy>(a: T, b: T) -> T { match a.cmp(&b) { Ordering::Less => b, _ => a } }
fn a(x: f64, y: f64) -> f64 { largest(x, y) }                          // reject: gen.std.float (f64 is not Ord)
fn b(x: f64, y: f64) -> Total<f64> { largest(Total(x), Total(y)) }     // accept
```

## Core

r[core.syntax.float]
The core's float type `float(w)` takes `w` in 32 and 64. A float constant
carries its width and its bits, below `2^w`. The primitives of
`ops.float.prims` are core primitives, each on one width.

r[core.check.float]
The core states each float primitive's result with the prelude's
bit-level definitions (`Float.add_bits`, `Float.lt_bits`,
`Float.is_nan_bits` and the others), which take the exponent and
precision widths as arguments and give the IEEE 754 result's bits, with
one fixed NaN pattern when the result is a NaN. A comparison's result is
the prelude's decider applied to the operands' contents, so that each arm
of a `case` on it knows the outcome. Negation's result is its operand's
bits with the sign bit flipped; `to_bits` and `from_bits` give their
operand's content. The result of each operation that `ops.float.nan`
lists is `if is_nan_bits(v) { n } else { v }`, where `v` is the
definition applied to the operands' contents and `n` is a variable of
that operation alone, below `2^w`, with the fact `is_nan_bits(n)`. A
float to integer conversion has a proof parameter, its obligation of
`ops.float.convert`. The core names no std definition. For each width the
prelude proves the IEEE exceptional cases and signs separately from
the rounding of finite magnitudes, including subnormals and overflow.

- Classify exceptional operands first. A NaN operand of division or
  square root, zero divided by zero, infinity divided by infinity and
  the root of a negative nonzero value give NaN (`ops.float.nan`).
  Otherwise division uses the exclusive-or of the sign bits, including
  for zero and infinity. An infinite numerator or a zero denominator
  gives infinity. A zero numerator or an infinite denominator gives
  zero. Square root preserves the sign of both zeros and returns positive
  infinity for positive infinity.
- For arithmetic rounded to nearest with a finite exact result,
  round its magnitude once. The exact results of addition, subtraction,
  multiplication, remainder and fused multiply-add are dyadic. For
  nonzero division
  and positive square root, compute a scaled integer quotient or integer
  square root with at least two bits beyond the precision. A nonzero
  remainder sets the sticky bit. The scale ensures that no rounding
  boundary lies strictly inside the step containing the exact magnitude.
  A nonzero remainder places it strictly inside that step.
- Let `M` be the largest finite magnitude and `U` the gap from its
  predecessor. At or above `M + U/2` the rounded magnitude is infinity.
  Below it choose the nearest finite magnitude, including zero and
  subnormals, breaking ties toward the even significand. Half the least
  positive subnormal rounds to zero. Apply the operation's sign even
  when rounding gives zero or infinity.
- In the finite-result case for finite `a` and nonzero finite `b`,
  division proves `|r*b - a| <= |f*b - a|` for every finite candidate
  `f`, with the tie rule above. For positive finite `x`, square root
  proves that the result is positive and `x` lies between the squares
  of the midpoints to its two neighbours. These comparisons use exact
  integers after scaling, including the comparison with the overflow
  threshold.

`core.check.prim`, revised: its sentence "A primitive operation's
declaration has no `gives`: what it gives is this value" holds for float
primitives too, except that the value of an operation `ops.float.nan`
lists mentions its own variable `n`, which the context holds as an opaque
variable with one fact, `is_nan_bits(n)`.

`core.check.literal`, revised: a float constant carries `f32` or `f64` and
bits below `2^32` or `2^64`.
