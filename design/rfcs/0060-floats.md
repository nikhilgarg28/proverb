# RFC 0060: Floating-point numbers, end to end

- **Status:** proposed
- **Issue:** issues/floats.md
- **Supersedes:** none

## Summary

Floats become a full part of the language: written, computed, proved
about, compiled and evaluated, with one meaning everywhere.

- **Types.** `f32` and `f64`, IEEE 754 binary32 and binary64, which the
  language already has. `f16`, `f128` and `bf16` are left to a later RFC
  ([float-extra-widths](../../issues/float-extra-widths.md); F6); the
  logic is generic in the widths, so they add no new design here.
- **One exact semantics.** Every arithmetic operation gives the IEEE 754
  result rounded to nearest, ties to even, on every target and backend and in
  the compiler's evaluator, except where a primitive specifies its own
  rounding direction. This extends RFC 0058's `ops.float.exact`
  (decided as C10 on 2026-12-11) to both widths and to the operations
  this RFC adds. The one thing left to the machine is which NaN an
  operation gives, and the proposal states exactly how little a proof may
  assume about it.
- **Proofs see floats.** A float's model is its IEEE 754 value (a finite
  number, an infinity or NaN), and the logic computes every operation on
  it. A proof can state `0.0 <= r && r <= 1.0`, and the checker finds the
  NaN case a function forgot. This replaces `types.float.opaque`.
- **The core has float operations.** Constants, arithmetic, comparison,
  conversion, square root and fused multiply-add are core primitives, each
  stated by the IEEE definitions in the logic, so the core checker, the
  erasure, the three backends and the evaluator all implement one table.
- **The library.** `PartialEq` and `PartialOrd` by IEEE comparison,
  `total_cmp`, a `Total<F>` wrapper with `Eq`, `Ord` and `Hash`, the
  operator traits, and the usual methods (`abs`, `copysign`, `min`,
  `floor`, `is_nan`, ...), written in Proverb over the core primitives.

Accepting this RFC authorizes the proposed rules in
`spec/60-proposed-floats.md` and
a build in slices: logic and Lean model first, then the core, elaboration,
erasure, backends and evaluator. It answers
[floating-point-runtime-semantics](../../issues/floating-point-runtime-semantics.md).
It revises the rules listed under [Rules](#rules). Decisions F1 to F13 of
[issues/floats.md](../../issues/floats.md) were taken by the owner on
2026-12-12 and the text states the chosen options; F14 (exact operations
on targets without an instruction) and F15 (the environment at a foreign
boundary) were raised by reviews and decided the same day, and F7 was
revisited after review (`as` from a float needs an integral value). The
rules have 59 package examples in `litmus-packages/floats/`.

The starting point on main at `dcf111d4` is the Chapter 13 pipeline.
The language has opaque floats and bit conversions. Elaboration in
`from_typed.rs` rejects float literals. Core's `FloatBits`, erasure's
`FloatBitConversion` and the backends carry bits. The C backend uses
unsigned integer storage internally. Lean's `CoreSpec/Run.lean` and
`IRRun.lean` preserve these bits. Arithmetic, the IEEE model and the
constant evaluator described here remain proposed.

The [consistency audit](../../issues/consistency-audit.md) records the
missing float snapshot in CORE-17. Before checking float contracts,
give `float(w)` the unsigned width-`w` snapshot shape in Lean's
`CoreSpec/Kernel.lean` and its Rust counterpart. This supplies the
bits needed by `ops.float.bits` and keeps the IEEE model in std.
The other types in CORE-17 are outside this proposal.

## Motivation

A systems language without floats cannot be used for graphics, audio,
simulation, statistics, machine learning, geometry or parsing of any
common data format. Proverb has the types and nothing else.

Proofs about floats matter more than in other languages, because the bug
everyone writes is the NaN case:

```
fn clamp01(x: f32) -> (r: f32)
    gives(@(0.0 <= r && r <= 1.0))
{
    if x < 0.0 { 0.0 } else if x > 1.0 { 1.0 } else { x }
}
```

When `x` is NaN, both comparisons are false and the function returns NaN,
which is not between 0 and 1. Under this RFC the checker rejects the
function and shows the case: `x` is NaN, `r` is `x`, and `0.0 <= r` is
false. Adding `else if x.is_nan() { 0.0 }` makes it check. Today the
contract cannot even be written, since floats are opaque in the logic.

## Design

### Types and literals

```
let b = 2.5f32;
let c = 1e-300f64;
let e = 0x1.8p3f64;          // 12.0, written exactly
let f = f64::INFINITY;
let g = f64::NAN;            // one fixed bit pattern, 0x7FF8000000000000
```

`f32` and `f64` are binary32 and binary64. Each is `Copy`, has the size
of its width in bytes and the alignment the target's C ABI gives `float`
and `double` (as in Rust, `f64` is 4-aligned on 32-bit x86 Linux), and
is passed to C as `float` and `double`.

A decimal literal denotes the float nearest its exact decimal value, ties
to even: `0.1f32` is the binary32 nearest one tenth. A literal whose value
rounds to an infinity is an error (`1e39f32`), as is a nonzero literal
that rounds to zero (`1e-50f32`). A hexadecimal literal must be exact.
There is no literal for an infinity or a NaN; the constants
`INFINITY`, `NEG_INFINITY` and `NAN` are written with `from_bits`.
This is decision F8, decided as written.

### What a float means in a proof

Every float has two logical views (F1, F3):

- its **snapshot**, the bit pattern, of the bounded integer type `Nat32`
  or `Nat64`, as for `u32` and `u64`. `snap!(a) === snap!(b)` is equality
  of bits, so two NaNs with different payloads are different snapshots,
  and logical code reads the bits as `as_nat(snap!(x))`. A float named
  bare in logical code is its model (`logic.capture`), so there `a === b`
  holds for any two NaNs;
- its **model**, a value of the logical type `Ieee` at its format's widths:

```
#[derive(Logical)]
pub enum Ieee<const EXP: u32, const PREC: u32> {
    Nan,
    Inf { neg: bool },
    Fin { neg: bool, exp: Int, sig: Nat },   // (-1)^neg * sig * 2^exp, normalized for the format
}
```

The model collapses every NaN into `Nan`, keeps both zeros, and is
otherwise the number. `EXP` is the exponent width and `PREC` the precision
counting the hidden bit (const parameters, RFC 0058, or the core's
logical indices if the surface admits them on a logical enum); std names
`Ieee32 = Ieee<8, 24>` and `Ieee64 = Ieee<11, 53>` (owner, 2026-12-12);
a later width is one more alias. If RFC 0058 is not
accepted when this is built, format marker types stand in for the two
values.

`Ieee` is an ordinary std type, not a native twin. The native twin of a
float is its snapshot's content, a `Nat`, which is already the prelude's
(the owner's twin rule of 2026-12-12 is met by `Nat`). std implements
`Model` for each float type by hand:

```
impl Model for f32 {
    type M = Ieee32;
    logic fn model(s: Snap<f32>) -> Ieee32 { Ieee32::decode(as_nat(s)) }
}
```

The semantics live in the core's prelude (F11). Its bit-level
definitions, `Float.add_bits(e, p, a, b)` (the bits of the IEEE sum, one
fixed NaN pattern when the value is a NaN), `Float.lt_bits`,
`Float.is_nan_bits`, `Float.total_le_bits` and the rest, are built on one
`Float.round(neg, sig, exp, sticky)`, the rounding to the format of a
finite magnitude that lies in `[sig * 2^exp, (sig + 1) * 2^exp)`, exactly at its
bottom when `sticky` is false and strictly inside when it is true.
The sign is separate. On finite inputs with a defined exact result, sums,
differences, products, `%` and `mul_add` have exact dyadic results (an
`Int` times a power of two), so they pass `sticky = false`. Division and
square root need not: `1 / 3` is not dyadic and `sqrt(2)` is irrational.
For nonzero finite quotients and positive finite roots it computes, from the operands' integer
significands, an integer quotient or integer square root with at least
`PREC + 2` bits, and sets `sticky` when a remainder is left (`r != 0`, or
`s * s != m`). With a remainder the magnitude lies strictly inside one step of that
value, and with two bits beyond the precision no rounding boundary (a
representable value or a midpoint) lies strictly inside that step, so
rounding the pair gives the correctly rounded result.

The proof first classifies the inputs, then proves the result's sign,
range and rounded magnitude separately (`core.check.float`). For example,
`f32::MAX / 0.5` overflows even though both inputs are finite. A nearest
finite value test alone would select `MAX`. Squaring midpoints alone
cannot distinguish the two zeros, so `sqrt(-0.0)` has a bit identity
proof. For an ordinary quotient the proof compares integer distances
after clearing the denominator. For a positive finite root it compares
the input with squared midpoints. Scaling by powers of two makes these
integer comparisons exact. The definitions and proofs live in Lean
and are exported like the prelude's other definitions, so both kernels check them. The core states
each primitive's result with them and names no std definition (the
owner's direction of 2026-12-12, as with `pow2`). The prelude never
mentions `Ieee`.

std's `Ieee` and its operations are defined over the prelude's through
`decode` and `encode` (`Ieee32::add(x, y)` is
`decode(Float.add_bits(8, 24, encode(x), encode(y)))`), so every one of
them is total on every `Ieee` value, normalized or not, and the laws of
`gen.std.logical` hold for all values. The facts that relate the two
forms are std lemmas with checked proofs, which search is given; they
add no trust.

In contracts, `x == y` on floats is the model's equivalence, IEEE
equality: `NaN == NaN` is false and `0.0 == -0.0` is true. It is a partial
equivalence relation, as `PartialEq` requires (`gen.std`). `x < y` is
IEEE less-than, from a new logical trait `PartialOrder` that `Ieee`
implements (`logic.eq.equiv` and `gen.std.logical`, revised: today `<` in
logic comes only from `TotalOrder`, which needs a reflexive `==`). Logic
code may write `x + y` on models, meaning IEEE `add`, by RFC 0037's
operator traits on models (`ops.trait.model`, accepted tentatively, on
its own branch).

Because the logic computes, a closed float expression is decided by
evaluation:

```
const HALF: f32 = 0.5;
fn one() -> (r: f32) gives(@(r == 1.0)) { HALF + HALF }   // accept: the kernel computes 0.5 + 0.5
```

and a proof over variables reasons through the definitions and the
library's lemmas:

```
fn abs_nonneg(x: f64) -> (r: f64)
    gives(@(!x.is_nan() ==> 0.0 <= r))
{ x.abs() }                                                 // accept
```

No real-number reading of float arithmetic is given: `x + y` is not the
real sum, and no law of real arithmetic (associativity, `x + 0.0 === x`)
holds by default. A later library may add lemmas relating a finite float
to its exact dyadic value and bounding rounding error; they would be
proved, not assumed.

### Which NaN an operation gives

IEEE 754 fixes the value of every result but leaves the bits of a NaN
result to the machine, and machines differ: x86 gives `0xFFC00000` for
`0.0f32 / 0.0`, ARM gives `0x7FC00000`, and an optimizer folding the same
expression may give a third. Proverb does not pay to canonicalize at run
time (F2). Instead each arithmetic operation's result is defined in the
core as

```
v := add_bits(a, b)
r := if is_nan_bits(v) { n } else { v }       n : fresh, with @(is_nan_bits(n))
```

The result is the computed bits when they are not a NaN, and the
operation's own unknown NaN `n` when they are. So a non-NaN result is known exactly and computes, and a NaN result
is known to be a NaN and nothing more. Each operation has its own `n`,
so two evaluations of `0.0 / 0.0` are not known to give the same bits,
which is true of real machines and of constant folding.

Moves, copies, `to_bits`, `from_bits`, negation, and std's `abs` and `copysign`
keep or change exactly the bits they say (F3): NaN boxing can be proved.

```
use std::logical::pow2;
fn boxed(tag: u64) -> (r: f64)
    needs(@(tag < pow2(51)))
    gives(@(as_nat(snap!(r)) === 0x7FF8_0000_0000_0000 + tag))
{ f64::from_bits(0x7FF8_0000_0000_0000 + tag) }            // accept
```

```
fn nan_bits() -> (r: u32) gives(@(r === 0x7FC0_0000)) {
    let n = 0.0f32 / 0.0;
    n.to_bits()                                             // reject: only that `r` is a NaN's bits is known
}
```

RFC 0058's constants keep their rule: an evaluated operation of this list
that gives a NaN is a compile error, since the core could not name the
constant's bits. Negation and `from_bits` are not in the list: they give
known bits, so a constant may be a NaN through them (std's `NAN`).

### Operations

The core primitives on a float format `F` (F5):

| Operation | Written | Result |
|---|---|---|
| `+ - * /` | `a + b` | IEEE, round to nearest even |
| `%` | `a % b` | `a - n * b` exactly, `n` the exact quotient rounded toward zero; always representable; a zero result has `a`'s sign (`-4.0 % 2.0` is `-0.0`); C's `fmod`, not IEEE `remainder`; NaN for `x % 0` and `inf % y`; `x % inf` is `x` for finite `x` |
| `sqrt` | `x.sqrt()` | correctly rounded; `sqrt(-0.0)` is `-0.0` |
| `mul_add` | `a.mul_add(b, c)` | `a * b + c` rounded once |
| negation | `-a` | flips the sign bit only |
| comparisons | `== != < <= > >=` | IEEE: NaN unordered, `-0.0 == 0.0` |
| round to integral | `floor ceil trunc round round_ties_even` | exact |
| float to float | `as` widening, `F::round_from(x)` narrowing | widening exact; narrowing rounds |
| int to float | `as` when every value is exact, `F::round_from(i)` otherwise | see F7 |
| float to int | `as` proved (integral and in range), `T::trunc_from` proved (in range), `T::try_from`, `T::saturating_from` | see F7 |
| bits | `to_bits`, `from_bits` | every bit kept |

None aborts. Only `as` from a float to an integer, and std's `trunc_from`
over it, have an obligation;
division by zero gives an infinity or NaN, as IEEE says. Each is reached only through a std method or operator whose
body is the primitive, as for integers.

Everything else is std code with an ordinary checked body, and std offers
Rust's full method list on each float type (owner, 2026-12-12): the
constants (`MIN`, `MAX`, `MIN_POSITIVE`, `EPSILON`, `INFINITY`,
`NEG_INFINITY`, `NAN`, `RADIX`, `MANTISSA_DIGITS`, `DIGITS`, `MIN_EXP`,
`MAX_EXP`, `MIN_10_EXP`, `MAX_10_EXP`) and `consts` (`PI`, `E`, `LN_2`,
...); `abs`, `copysign`, `signum`, `is_sign_positive`,
`is_sign_negative` over the bits; `is_nan`, `is_infinite`, `is_finite`,
`is_normal`, `is_subnormal`, `classify`; `min`, `max` (IEEE 754-2019
`minimumNumber`/`maximumNumber`: a NaN operand is ignored, `-0.0` is below
`0.0`), `minimum`, `maximum` (IEEE 754-2019, NaN-propagating), `clamp`,
`total_cmp`; `recip`, `powi`, `to_degrees`, `to_radians`, `div_euclid`,
`rem_euclid`, `fract`, written over the primitives; `next_up`, `next_down` over the bits;  the
elementary functions (`sin`, `cos`, `tan`, `exp`, `exp2`, `ln`, `log2`,
`log10`, `powf`, `cbrt`, `hypot`, ...) come later (F10).

The run-time rules are RFC 0058's `ops.float.exact` and this RFC's
`ops.float.env`: no operation is carried out at a wider precision, no
multiply and add are fused unless written as `mul_add`, subnormal inputs
and results are kept (no flush to zero), the rounding mode is always to
nearest even, and the floating-point environment (rounding mode,
exception flags, traps) cannot be read or changed (F9). Foreign code can
change the hardware's environment (MXCSR, FPCR): audio and game code turn
on flush-to-zero, and a library built with `-ffast-math` does so for the
whole process when loaded. So every entry from foreign code (an exported
function, or a callback passed to C) reads the control register and, only
when its control settings (rounding mode, flush-to-zero, exception masks)
differ from the default, sets the default and restores the caller's
control settings on return (F15): a read of about a cycle in the common
case. The sticky exception flags in the same register are not control
settings: Proverb never reads them, and Proverb arithmetic may raise them,
so after a call into Proverb they are unspecified. A C function Proverb
calls must return with the control settings it was given, a trusted
obligation like its contract; it may change the flags. Rust instead assumes the default
everywhere and leaves a changed one undefined. Backends compile
accordingly. LLVM uses no fast-math flags. For GCC and Clang the C
backend uses `-fno-fast-math -ffp-contract=off -fno-math-errno` and
requires `FLT_EVAL_METHOD == 0` for native arithmetic. Other compilers
need equivalent guarantees. With math errno enabled, even a target with
hardware square root can emit a call to `sqrt` on the negative input path.

### Targets without an instruction

Proverb runs wherever Rust runs (owner, 2026-12-12), so some targets lack
an exact instruction for some primitive:

- `%` has no instruction anywhere; LLVM's `frem` and C's `fmod` call the C
  math library.
- `mul_add` on x86-64 without FMA3, and the roundings to an integral value
  without SSE4.1, are library calls in LLVM.
- Cranelift has no `frem` and no round-ties-away instruction.
- Targets with no FPU (`thumbv6m`, `riscv32imac`, ...) have no float
  instruction at all, and LLVM calls `compiler-rt`/`libgcc` soft-float.
- i686 returns floats from C functions in x87 registers, which quiet a
  signalling NaN (`0x7f800001` comes back as `0x7fc00001`), in both
  directions: from a C function Proverb calls, and from an exported
  Proverb function or callback to its C caller. `ops.float.env` states
  it: a trusted `extern` contract cannot state a returned NaN's bits, and
  an exported function's proved postcondition holds of the value it
  returns, which C receives with the same quieting. Arguments go through
  memory and keep every bit. i586 has no SSE and computes in x87's wider
  precision.

Decision F14 (`ops.float.routines`): every such operation is carried out
by a routine written in Proverb, in std, proved against the prelude's
definition, and never by the C math library or a C soft-float runtime.
This keeps F10's "no C math library" true of the backends too, and adds no
trust. Proverb's own calling convention never passes a float through x87
registers, and i586 uses the routines for everything. A float returned
from C through x87 registers may have had a signalling NaN quieted, so a
trusted contract of an `extern fn` cannot state the bits of a NaN it
returns there. The cost is the routines themselves: the arithmetic of a
soft-float library, written once and proved, and slower than hardware on
the targets that need it.

### Elementary functions

`sin`, `exp`, `ln`, `powf` and their kin are not correctly rounded by
platform math libraries, so their results differ by target. Decision F10:
std does not call the C math library. These functions come later, as
correctly rounded implementations written in Proverb and proved against
`Ieee`, so they are exact and the same on every target
([float-elementary-functions](../../issues/float-elementary-functions.md)).
This RFC adds none of them.

### Library traits

```
impl PartialEq for f32 { .. }       // IEEE ==
impl PartialOrd for f32 { .. }      // IEEE order; None when either is NaN
// no Eq, no Ord, no Hash on f32

#[derive(Copy, Literal)]
pub struct Total<F>(pub F);         // same layout as F; model: TotalBits<32>, the bits
impl Clone for Total<f32> { fn clone(&self) -> Self { *self } }  // a copy keeps every bit
impl PartialEq for Total<f32> { .. }  impl Eq for Total<f32> {}
impl PartialOrd for Total<f32> { .. } impl Ord for Total<f32> { .. }
impl Hash for Total<f32> { .. }       impl Structural for Total<f32> { .. }
```

`f32` implements `Add`, `Sub`, `Mul`, `Div`, `Rem` and `Neg` with no
bound, so generic code over `T: Add` runs on floats.

`f32` cannot itself be `Eq`: a type has one `==` in the logic, its
model's relation, and `PartialEq::eq` must agree with it. `a == b` on
`f32` runs IEEE equality, so that relation is IEEE equality, which is not
reflexive. A total order therefore needs a second type with another `==`,
which is all `Total<F>` is.

The order is IEEE `totalOrder`:
`-NaN < -inf < ... < -0.0 < +0.0 < ... < +inf < +NaN`, equal exactly when
the bits are, so `Total(0.0) != Total(-0.0)`. It is defined in the
prelude on bits (`Float.total_le_bits`). `Total<F>`'s model is the
logical type `TotalBits<W>`, a newtype over the bits whose `Equiv` is
`===` and whose `TotalOrder` is `Float.total_le_bits`, so `Ord`'s law in
`gen.std` holds (the plain `Nat` order of the bits would not: `-1.0` has
larger bits than `1.0`). `Ieee` has its own total order, `Ieee::total_le`,
in which the one `Nan` sits above everything; it agrees with
`total_le_bits` on non-NaN operands only, and std's lemma relating them
says so. `x.total_cmp(&y)` and `Total<f32>::cmp` run Rust's algorithm,
written in Proverb: take the bits as an `i32`, flip the magnitude bits
when the sign is set
(`x ^ (x >> 31).cast_unsigned().wrapping_shr(1).cast_signed()`), and
compare the integers; the body is proved against `total_le_bits` once in
std. `Hash` feeds the bits,
which agrees with `Eq`. `Total<f32>` is `Structural` and `Literal`, so it
may be a const parameter's type under RFC 0058; `f32` may not.

### Core

`core.syntax.types` keeps `float(w)`, for `w` in 32 and 64. Added:

- a float constant `float(w, bits)`, validated like an integer constant;
- primitives `fadd`, `fsub`, `fmul`, `fdiv`, `frem`, `fsqrt`, `ffma`,
  `fneg`, the six comparisons, `fround(mode)`, `fconv(w)` between widths,
  `itof` and `ftoi` (proved: the operand is integral and fits; std's
  `trunc_from` is `fround(trunc)` then `ftoi`) with their declarations in `D` like other primitives
  (`core.check.prim`);
- the result rule above: a comparison's result is the decider applied to
  bits (`lt_bits(a, b)`), like integer comparisons, so a `case` arm knows
  the outcome; negation flips the sign bit; `to_bits` and `from_bits` are
  the identity on content; the result of every other operation that can
  give a NaN (`fadd fsub fmul fdiv frem fsqrt ffma fround fconv`) is the
  bits, or its own NaN variable. That variable is new in the core: an
  opaque variable with one fact, `is_nan_bits(n)` (and `n < 2^w`), so
  `core.check.prim`'s "a primitive's result is a definition" is revised
  for these operations.

The Lean model (`CoreSpec`) owns the prelude definitions above.

### Erasure, backends and evaluator

The erase IR gets `Operand::Float { width, bits }` and the primitives
above. LLVM maps them to `fadd`, `fcmp`, `llvm.sqrt`, `llvm.fma`, `fptrunc`
and so on with no fast-math flags; Cranelift to its float instructions;
C to operators and builtins such as `__builtin_sqrt` and `__builtin_fma`.
These mappings are conditional on the compiler, target features and
options producing the specified result without a library fallback.
When this cannot be guaranteed, select the proved std routine before
lowering (F14). Keep internal bit storage separate from the C ABI.
Use bit-preserving transfers between storage and native operands and
use C `float` and `double` at the boundary, including header checks.

The proposed constant evaluator computes on bits using a Rust
implementation of
the prelude's definitions (or `rustc_apfloat`), as rustc's constant
evaluation does. It may use a host instruction only for an operation that
is exact on every supported compiler host (`+ - * / sqrt` on SSE2 and
NEON hosts), and never the host's C math library, so a constant does not
depend on the machine that compiled it. RFC 0058's `const.eval.supplied`
already lists every primitive (F12).

### Testing

Every stage gets the differential test the project requires, plus one
more oracle that the integers never had, the hardware:

- the logic definitions computed by the Lean kernel against the Rust
  kernel, on edge and random operands of every width;
- the same operands against the host's `f32`/`f64` instructions and a
  software reference (`rustc_apfloat`, a port of LLVM's `APFloat`);
- the constant evaluator and Lean's Core and erased interpreters against
  each other and the kernel;
- for each supported backend configuration, compile probes with runtime
  operands at each supported optimization level. Inspect the emitted
  objects and final code after link-time optimization for calls to libm
  or foreign soft-float helpers, including on exceptional paths. Fail CI
  on such a dependency. Check square root with negative inputs, FMA with
  and without hardware support, remainder and targets without an FPU.
  A control object with a deliberate external `sqrt` call must fail the
  dependency check;
- programs compiled by the three backends and run by the evaluator,
  compared bit for bit. A NaN from an operation of `ops.float.nan` may
  differ between two conforming runs, and so may anything computed from
  it (`(0.0f32 / 0.0).to_bits()`, a branch on that integer), so the
  generated programs observe such a NaN only through operations that
  every choice gives alike (`is_nan`, comparisons, arithmetic that
  gives a NaN again); the generator
  tracks which values may hold such a NaN and never passes one to
  `to_bits`, `copysign`'s sign, `total_cmp` or `Total`. A NaN with known
  bits (from `from_bits`) is not tracked, and moves, copies, negation,
  `abs`, `copysign` and `to_bits` of it are compared bit for bit, payload
  and sign included;
- each operation of `ops.float.nan`, separately, on operands that give a
  NaN: every backend's result must satisfy `is_nan_bits`, whatever its
  payload;
- entry from C with a changed rounding mode and flush-to-zero, checking
  that the Proverb result is the default-environment one and that the
  caller's control settings are back on return.

## Rules

All in [chapter 60](../../spec/60-proposed-floats.md). New:
`types.float.literal`, `types.float.model`, `ops.float.prims`,
`ops.float.nan`, `ops.float.env`, `ops.float.routines`,
`ops.float.convert`, `ops.float.pattern`, `gen.std.float`,
`core.syntax.float`, `core.check.float`. Revised: `types.primitive`,
`types.float.opaque`, `logic.eq.equiv`, `gen.std.logical`, `gen.std`
(its sentence on floats), `ops.float.bits`, `ops.int.convert`,
`ops.as.value` (accepted RFC 0003), `ops.split`, `core.check.prim` and
`core.check.literal`. RFC 0058 (proposed in PR #181) supplies
`ops.float.exact` and `const.eval.supplied`. Its NaN error applies to
the operations in `ops.float.nan` and exempts bit-preserving operations.

RFC 0052 already makes floats `Literal`. The wrapper derives `Copy`
and `Literal` subject to the field's classes. Its explicit `Structural`
proof uses the fact that equality of `TotalBits` implies equality of
the wrapped snapshots. The model comparisons here are propositions.
The Core comparison primitive computes a boolean directly. This adds
no float case to RFC 0079's source `decide!` and no implicit import.

The package cases are proposed verdicts. Two await a hexadecimal float
lexer. Bit-level postconditions also need the snapshot projection
`as_nat` of `types.logical.snapshot.int` during elaboration.
The three overflow cases add the binary32 values immediately
below, at and above `2^103` to the largest finite binary32 value.
The middle sum is exactly the overflow threshold. The subnormal
division cases exercise both directions of ties to even.

`core.syntax.float` rejects only malformed core (a constant's bits
out of range), which only a compiler defect produces; `ops.float.env` and
`ops.float.routines` state how programs are compiled, and no source
program is rejected by them; the revisions to `logic.eq.equiv` and
`gen.std.logical` are exercised by the `types.float.model` cases.

Existing decided examples: `litmus/types-float/float-arithmetic-fact.reject.prvb`
keeps its verdict (`x + 0.0 === x` is false for `x = -0.0`), but its
expected message, "nothing is known about float arithmetic", becomes
untrue; accepting this RFC is the owner's authorization to change that
message in the build. `litmus/ops-float/float-bits-round-trip.accept.prvb`
is unchanged. The lemma `bits_round_trip` keeps its name.
`litmus/types-class/structural-bound-float.reject.prvb` still rejects
plain floats under the `Structural` bound.

| Rule | Examples |
|---|---|
| `types.float.literal` | `litmus-packages/floats/literal-hex-exact.accept.json`, `litmus-packages/floats/literal-hex-inexact.reject.json`, `litmus-packages/floats/literal-nearest.accept.json`, `litmus-packages/floats/literal-overflow.reject.json`, `litmus-packages/floats/literal-underflow.reject.json`, `litmus-packages/floats/literal-zero.accept.json` |
| `types.float.model` | `litmus-packages/floats/clamp-nan-forgotten.reject.json`, `litmus-packages/floats/clamp-nan-handled.accept.json`, `litmus-packages/floats/constant-sum.accept.json`, `litmus-packages/floats/models-identify-nans.accept.json`, `litmus-packages/floats/rounding-not-real.reject.json`, `litmus-packages/floats/signed-zeros-distinct.reject.json`, `litmus-packages/floats/signed-zeros-equal.accept.json` |
| `logic.eq.equiv` | `litmus-packages/floats/clamp-nan-forgotten.reject.json`, `litmus-packages/floats/clamp-nan-handled.accept.json` |
| `gen.std.logical` | `litmus-packages/floats/clamp-nan-handled.accept.json` |
| `ops.float.prims` | `litmus-packages/floats/arithmetic.accept.json`, `litmus-packages/floats/divide-by-zero.accept.json`, `litmus-packages/floats/mul-add-every-target.accept.json`, `litmus-packages/floats/no-shift.reject.json`, `litmus-packages/floats/sqrt-mul-add.accept.json` |
| `ops.float.nan` | `litmus-packages/floats/nan-bits-unknown.reject.json`, `litmus-packages/floats/nan-boxing.accept.json`, `litmus-packages/floats/nan-is-nan.accept.json`, `litmus-packages/floats/neg-flips-sign.accept.json` |
| `ops.float.env` | `litmus-packages/floats/subnormal-kept.accept.json` |
| `ops.float.routines` | `litmus-packages/floats/mul-add-every-target.accept.json` |
| `ops.float.bits` | `litmus-packages/floats/bits-wrong-width.reject.json`, `litmus-packages/floats/nan-boxing.accept.json` |
| `ops.float.convert` | `litmus-packages/floats/float-narrow.reject.json`, `litmus-packages/floats/float-widen.accept.json`, `litmus-packages/floats/int-inexact.reject.json`, `litmus-packages/floats/int-widen.accept.json`, `litmus-packages/floats/round-from.accept.json`, `litmus-packages/floats/to-int-fraction.reject.json`, `litmus-packages/floats/to-int-proved.accept.json`, `litmus-packages/floats/to-int-unproved.reject.json`, `litmus-packages/floats/trunc-from.accept.json` |
| `ops.float.pattern` | `litmus-packages/floats/compare-instead.accept.json`, `litmus-packages/floats/constant-pattern.reject.json`, `litmus-packages/floats/literal-pattern.reject.json` |
| `gen.std.float` | `litmus-packages/floats/not-eq.reject.json`, `litmus-packages/floats/not-ord.reject.json`, `litmus-packages/floats/partial-ord.accept.json`, `litmus-packages/floats/total-ord.accept.json`, `litmus-packages/floats/total-zeros-differ.accept.json` |
| `core.syntax.float` | `litmus-packages/floats/literal-nearest.accept.json` |
| `core.check.float` | `litmus-packages/floats/comparison-arm.accept.json`, `litmus-packages/floats/constant-sum.accept.json`, `litmus-packages/floats/nan-bits-unknown.reject.json`, `litmus-packages/floats/nan-is-nan.accept.json`, `litmus-packages/floats/rounding-not-real.reject.json`, `litmus-packages/floats/subnormal-kept.accept.json`, `litmus-packages/floats/overflow-below.accept.json`, `litmus-packages/floats/overflow-at.accept.json`, `litmus-packages/floats/overflow-above.accept.json`, `litmus-packages/floats/division-overflow.accept.json`, `litmus-packages/floats/division-overflow-finite.reject.json`, `litmus-packages/floats/division-half-subnormal.accept.json`, `litmus-packages/floats/division-subnormal-even.accept.json`, `litmus-packages/floats/division-third.accept.json`, `litmus-packages/floats/division-zero-sign.accept.json`, `litmus-packages/floats/division-infinite-denominator.accept.json`, `litmus-packages/floats/division-two-infinities.accept.json`, `litmus-packages/floats/sqrt-negative-zero.accept.json`, `litmus-packages/floats/sqrt-lost-sign.reject.json`, `litmus-packages/floats/sqrt-negative.accept.json`, `litmus-packages/floats/sqrt-infinity.accept.json`, `litmus-packages/floats/sqrt-nan.accept.json`, `litmus-packages/floats/sqrt-two.accept.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | No new types; float literals checked for range; `as` gains float conversions |
| Contracts, logic and proofs | `types.float.opaque` goes; floats have a computing IEEE model; `==` on floats is a partial equivalence |
| Ownership and permissions | None: floats are `Copy` plain data |
| Erasure and runtime behavior | New IR operand and primitives; exact IEEE on every backend; NaN bits per operation unspecified |
| Modules, compilation and caching | The IEEE library definitions are part of the std sysroot, checked once |
| C interoperability | `float`, `double`; `long double` stays unsupported |
| Diagnostics | Literal overflow/underflow; proofs that fail on a NaN case show the NaN case; no core names in messages |
| Trust model and Lean model | No new trust in the checker: the bit-level definitions are the prelude's, checked by both kernels; no C math library (F10). One new obligation at the foreign boundary, trusted like an `extern` contract: a C function Proverb calls returns with the control settings it was given (F15) |

## Alternatives

- **Keep floats opaque in the logic.** Cheapest; no proof about a float
  is possible, and `clamp01` cannot be specified. Rejected in the
  decision F1.
- **Read floats as real numbers in proofs.** What many verifiers do for
  convenience. Unsound: `(1e20 + 1.0) - 1e20` is `0.0`, not `1.0`.
- **Canonical NaN at run time.** Makes every result's bits known, at the
  cost of a test after every operation that may give a NaN. F2.
- **Collapse NaNs in the snapshot.** Simpler core (every result a closed
  function), but no proof about NaN boxing. F3.

## Prior art

- Rust [RFC 3514](https://rust-lang.github.io/rfcs/3514-float-semantics.html):
  IEEE results except NaN bits, which are chosen nondeterministically from
  a set (preferred NaN or a propagated input payload); `-`, `abs`,
  `copysign` are bitwise; no fast-math, no flush to zero, no environment.
  Proverb takes the same frame and promises less about NaN bits (any NaN).
- Rust `f16`/`f128` ([RFC 3453](https://rust-lang.github.io/rfcs/3453-f16-and-f128.html)):
  `f16` stabilizing in 2026 (LLVM 22 clears its blockers, Cranelift still
  lacks builtins), `f128` further off, tied to `long double` interop
  ([project goal](https://goals.rust-lang.org/2026/stabilizing-f16.html)).
- Flocq (Coq) and the IEEE model in Isabelle/HOL: floats as a format plus
  a rounding of exact values, with proofs relating it to IEEE's text. The
  `Ieee` model and `round` follow the same shape.
- Zig: `f16`, `f32`, `f64`, `f80`, `f128`, software where the target lacks
  them; `@setFloatMode` opts into fast math. Proverb has no fast mode.
- Why3, SPARK, Frama-C: an IEEE theory in the logic, with float values
  rounding exact reals; SMT float theory does the proving there.

## Unresolved questions

None open in this RFC. Left to later RFCs, by
decision: `f16`, `f128` and `bf16`
([float-extra-widths](../../issues/float-extra-widths.md)); correctly
rounded elementary functions
([float-elementary-functions](../../issues/float-elementary-functions.md));
directed rounding as explicit library operations; lemmas bounding
rounding error. The build depends on RFC 0058 for `Ieee<EXP, PREC>`'s
const parameters (format marker types stand in if it is not accepted
first) and for constant evaluation.

Implementation sequence after acceptance: (1) the IEEE library
definitions and their Lean proofs, kernel/kernel differential test;
(2) core constants, primitives and the checker, Lean then Rust;
(3) elaboration of literals, operators and conversions, std impls;
(4) erasure IR and the three backends; (5) the evaluator and Lean interpreters.
Owners: agent 4 for core, erasure and backends; the macros thread for the
evaluator.
