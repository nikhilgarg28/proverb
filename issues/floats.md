# Floating-point numbers, end to end

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-18, accepting RFC 0060
- **Blocks:** RFC 0060; every float operation past type checking (elaboration refuses float literals today); proofs about floats; float support in the three backends and the evaluator
- **Rules:** `types.primitive`, `logic.eq.equiv`, `gen.std.logical`, `ops.split`, `types.float.opaque`, `ops.float.bits`, `ops.int.convert`, `gen.std`, `core.syntax.types`, `core.check.prim`, `core.check.literal`

## Scope

The owner asked on 2026-12-11 for floats through the whole language:
`f16` and the other widths, the core, proofs, traits, elaboration,
erasure, the three backends and the evaluator, starting with an RFC.
[RFC 0060](../design/rfcs/0060-floats.md) proposes it. It must agree with
RFC 0058's decision C10 (`ops.float.exact`: exact IEEE 754 `+ - * /`,
negation and comparison at run time and in constants; a NaN result in a
constant is a compile error). It answers
[floating-point-runtime-semantics](floating-point-runtime-semantics.md).

## Decision

| # | Question | Options | Recommended | State |
|---|---|---|---|---|
| F1 | What can a proof know about a float? | (a) nothing but bits and snapshot identity, as today (`types.float.opaque`); (b) its IEEE 754 value: the logic defines every operation exactly and computes it, so a proof reasons about NaN, infinities, zeros and order; (c) a real-number reading of float arithmetic | (b): (a) cannot state `clamp01`'s contract; (c) is unsound (`(1e20 + 1.0) - 1e20` is `0.0`) | Decided (b), 2026-12-12 |
| F2 | Which NaN does an operation that gives a NaN give at run time? | (a) any NaN, chosen per execution; a proof knows only that it is a NaN; (b) Rust's set: a quiet NaN that is the preferred NaN or a propagated input payload, sign arbitrary; (c) one canonical NaN, enforced at run time | (a): no run-time cost, true of every target and of constant folding; (b) promises a little more that no proof seems to need; (c) costs a test after every operation | Decided (a), 2026-12-12 |
| F3 | Does a float's snapshot keep a NaN's payload? | (a) yes: the snapshot is the bits; moves, `to_bits`, `from_bits`, negation, `abs`, `copysign` are exact on bits; an arithmetic result is `encode(value, n)` with a fresh NaN `n` per operation; (b) no: the snapshot is the IEEE value with one NaN, `to_bits` of a NaN gives an unknown NaN pattern | (a): NaN boxing can be proved, and the round trip of `ops.float.bits` stays true. Its cost is one fresh logical variable per float arithmetic operation in the core | Decided (a), 2026-12-12 |
| F4 | Which comparison traits do floats implement? | (a) `PartialEq`, `PartialOrd` by IEEE; no `Eq`, `Ord`, `Hash`; `total_cmp`; a std wrapper `Total<F>` with `Eq`, `Ord`, `Hash`, `Structural` by IEEE totalOrder; (b) as (a) without the wrapper; (c) floats themselves `Eq` and `Ord` by totalOrder, with `==` still IEEE | (a): IEEE `==` is a partial equivalence, so it fits `PartialEq`'s law exactly; (c) makes `==` and `Eq` disagree | Decided (a), 2026-12-12: pure totalOrder (equal = same bits); the order also defined on `Ieee` |
| F5 | Which float operations are core primitives? | (a) the operations IEEE requires correctly rounded and the hardware has: `+ - * / %`, `sqrt`, `mul_add`, negation, comparisons, round to integral, conversions, bits; everything else std over them; (b) only `+ - * /`, negation, comparisons, conversions, bits; `sqrt`, `mul_add`, `%`, rounding in std code over bits; (c) (a) plus `min`, `max`, `abs`, `copysign` | (a): (b) makes `sqrt` and `floor` software loops, many times slower than one instruction; `abs` and `copysign` are bit masks the backends compile to one instruction anyway | Decided (a), 2026-12-12; std offers Rust's full method list over the primitives |
| F6 | Which widths? | (a) `f16`, `f32`, `f64`, `f128` now; `bf16` later; (b) those and `bf16` now; (c) `f32`, `f64` now, the rest later | (a): one format-generic definition in the logic covers all; backends use software routines where needed. `bf16` is not an IEEE interchange format and has no C type on most compilers yet | Decided (c), 2026-12-12: `f32` and `f64` now; `f16`, `f128`, `bf16` in [float-extra-widths](float-extra-widths.md) |
| F7 | What does `as` do between floats and integers? | (a) as for integers, `as` keeps the value: int to float only when every value is exact (`i32 as f64`), float to float only widening, float to int proved (not NaN, truncation fits); `round_from`, `try_from`, `saturating_from` for the rest; (b) Rust's `as`: rounding and saturating, NaN to 0 | (a): matches `ops.int.convert`, where `as` never changes a value silently | Decided (a) 2026-12-12; reopened 18:42Z; re-decided 18:53Z: `as` needs an integral value in range, `trunc_from` truncates |
| F8 | What does a decimal literal that is not exact mean? | (a) the nearest float, ties to even; an error if it rounds to an infinity or a nonzero literal rounds to zero; (b) an error unless exact (hexadecimal literals for exact values); (c) the nearest float, never an error | (a): (b) rejects `0.1`; (c) lets `1e39f32` silently mean infinity | Decided (a), 2026-12-12 |
| F9 | Rounding modes and the floating-point environment? | (a) always round to nearest even; flags, traps and modes cannot be read or set; directed rounding later as explicit library operations; (b) expose the C environment | (a): the environment is global hidden state the optimizer and proofs cannot see | Decided (a), 2026-12-12 |
| F10 | Elementary functions (`sin`, `exp`, `ln`, `powf`)? | (a) now, from the C math library, with an opaque result (some float; nothing known; not in constants), trusted only to return; (b) later, as correctly rounded implementations in Proverb (CORE-MATH style), with exact models; (c) (a) now, replaced by (b) later | (c): users need them now; the trust is narrow; (b) makes them deterministic later without changing signatures | Decided (b), 2026-12-12: no C math library; [float-elementary-functions](float-elementary-functions.md) |
| F11 | Where are the IEEE definitions declared? | (a) the operations on bits (`Float.add_bits`, `Float.lt_bits`, `Float.is_nan_bits`, ...) in the core's prelude, written in Lean, checked by both kernels; the core states float primitives with them and names no std definition; `Ieee` and its operations in std, defined over the prelude's through `decode`/`encode`, with search facts relating the two; (b) the bit-level operations in std, named by the core through lang items | (a): the owner's direction of 2026-12-12 that the core names no std definition (the removal of the core's lookup of std's `pow`) | Decided (a) in discussion, 2026-12-12 |
| F12 | Which float operations may a constant evaluate? | (a) RFC 0058's narrow set (`+ - * /`, negation, comparisons, bits); (b) the whole primitive table of F5, all exact | (b): every primitive is deterministic except for NaN bits, which already make a constant an error. Changes one sentence of RFC 0058's `const.eval.supplied` | Decided (b), 2026-12-12 |
| F13 | May a float literal be a pattern? | (a) no: compare with `==`; (b) yes, except NaN, matching by `==` | (a): `-0.0` and `0.0` would match each other's arm, and NaN cannot be matched | Decided (a), 2026-12-12 |
| F14 | How is a float operation carried out on a target with no exact instruction for it (`%` everywhere; `mul_add` without FMA3; rounding without SSE4.1; every operation on FPU-less targets; i586)? | (a) by a routine written in Proverb, in std, proved against the prelude's definition; no C math library or soft-float runtime; (b) by the C math library and `compiler-rt`/`libgcc` soft-float, trusted (a TRUST row); (c) (b) now, (a) later | (a): keeps F10's "no C math library" true of the backends and adds no trust; the cost is writing and proving a soft-float library | Decided (a), 2026-12-12 |
| F15 | What may Proverb code assume about the floating-point environment at a foreign boundary (a C caller that set another rounding mode or flush-to-zero)? | (a) a trusted obligation of the boundary: callers and `extern` callees keep the default environment, as Rust assumes; (b) exported functions save, set and restore it; (c) (a) plus an opt-in attribute for (b) | (a): the boundary is already trusted; no per-call cost | Decided (b) 18:53Z, refined: check-then-set on every entry from foreign code (exports and callbacks), restore on return; extern callees keep a trusted obligation |

## Log

### 2026-12-11, RFC 0060

The owner asked for floats end to end, starting with an RFC. Survey of
the branches of the new pipeline: the core has `float(w)` and the bit
conversions only; elaboration refuses float literals; the erase IR has the
type but no operand; no backend has a chapter-13 float path; the
evaluator is stuck on floats. RFC 0058's C10, decided earlier the same
day, already fixes exact IEEE semantics for `+ - * /`, negation and
comparison and leaves the NaN bits open; F2 and F3 answer that.

### 2026-12-12, owner

The owner agreed to the name `Ieee` with width aliases, generic over the
format by const parameters (RFC 0058) where available, and asked that it
follow the convention for logical twins of native types: defined in the
core's prelude, declared in std with a lang item, checked identical.

The owner then chose F1 (b), the exact IEEE model, and F3 (a), the
snapshot is the bits ("yep I like your approach", 2026-12-12 07:30Z, after
the snapshot and NaN-variable form was explained). He observed that
`Ieee` then needs no special status: it lives in std with a hand-written
`Model` impl for each float type. Agreed: the core states float
primitives through std's bit-level functions by lang item, and neither
the core nor its prelude mentions `Ieee` (F11).

Correction the same night: the coordinator pointed out that the owner had
just removed the core's lang-item lookup of std's `pow` (06:30Z), so the
bit-level operations belong to the core's prelude, with std's `Ieee`
defined over them, not the reverse. F11 updated.

The owner chose F2 (a): an operation that gives a NaN gives any NaN,
chosen per execution; a proof knows only that it is a NaN (07:44Z).

The owner chose F4 (a) (08:53Z), after asking why the wrapper is needed
(f32 cannot be `Eq`: its one logical `==` is IEEE equality) and whether
the order belongs on `Ieee` (yes, as `Ieee::total_le`, as well as on
bits). `Total<F>` is a runtime type; its `cmp` runs the bit-flip
algorithm of Rust's `total_cmp`, written in Proverb and proved once.

The owner chose F5 (a) for the core (09:09Z), with std offering a method
list as full as Rust's, written over the primitives. He asked whether
methods could stay out of the core as with `List`; answer: they do, every
method is std; only the bodies of machine operations are primitives,
since a bodiless trusted std declaration would add trust per operation.

The owner chose F6 (c) (09:32Z, "only f16 and f32", read as `f32` and
`f64`, the two widths the language has): the other widths wait for a
later RFC, recorded in [float-extra-widths](float-extra-widths.md). He
also set a standing requirement: Proverb must run on any hardware Rust
runs on.

The owner chose F7 (a) (09:56Z): `as` keeps the value; lossy
conversions are named methods.

The owner chose F8 (a) (10:00Z): a decimal literal means the nearest
float, ties to even; one that rounds to an infinity, or a nonzero one
that rounds to zero, is an error; a hexadecimal literal must be exact.

The owner chose F9 (a) (10:03Z): always round to nearest even; the
floating-point environment cannot be read or set; directed rounding
later as explicit library operations.

The owner chose F10 (b) (10:04Z), against the recommendation: no
elementary functions from the C math library; std gets them only as
correctly rounded Proverb code proved against `Ieee`, recorded in
[float-elementary-functions](float-elementary-functions.md).

The owner chose F12 (b) (16:02Z): constants evaluate every float
primitive of F5; a NaN result stays a compile error. This changes one
sentence of RFC 0058's `const.eval.supplied`.

The owner chose F13 (a) (16:15Z): a float literal is not a pattern.
Every decision of this issue is now taken.

### 2026-12-12, fresh review

A fresh adversarial review found 29 problems (4 high), none reopening a
decision: `Total`'s model had to be a newtype with the totalOrder relation
(not `Nat`), the core rule gave negation a fresh NaN, x87 targets were
handled three different ways, and the backends silently relied on the C
math library and soft-float runtimes. All fixed in the text except the
last, which is new decision F14. The review also asked for the owner's
explicit confirmation of two readings: F6 as `f32` and `f64` (he wrote
"f16 and f32"), and F11 (a) as corrected after his lang-item answer.

The owner confirmed F6 as `f32` and `f64` and chose F14 (a), Proverb
routines (18:15Z). He agreed that `Ieee` lives in std and asked whether
the core needs to know IEEE semantics at all; answered that the core
needs only the bit-level definitions, as it needs `Nat.add` for integers
(F11 (a)), with the alternatives (trusted std intrinsics, or the core
naming std definitions) explained. F11 awaits his reply.

The owner confirmed F11 (a) (18:17Z): the core's prelude holds the
bit-level definitions, std holds `Ieee`. All decisions F1 to F14 are
made; the RFC is proposed.

Owner's review at bf38c890 (18:42Z), request changes. Fixed in text: a
float named in logic is its model (`logic.capture`), so bare `a === b`
compares models (two NaNs equal); bits are `as_nat(snap!(x))`, the
snapshot being `Nat32`/`Nat64`; `%` keeps `a`'s sign on a zero and uses
the exact quotient; `round_from` overflows to infinity only after
rounding; alignment is the C ABI's (4 for `f64` on 32-bit x86 Linux);
FMA fixture now detects an unfused product; `Total<F>` is `Copy`/`Clone`
when `F` is. Two questions back to the owner: new F15 (environment at a
foreign boundary) and F7 reopened (float-to-int `as` requires an integral
value, rec, versus truncating as worded); the text follows both
recommendations meanwhile.

Owner 18:53Z: F7 integral `as` (the invariant: `as` loses nothing; other
conversions are named). F15 (b), enforcement at entry, with the
check-then-set and callback refinements proposed to him; text updated.

Owner 18:57Z agreed to the F15 refinements (check-then-set; exports and callbacks; extern callees trusted). Threads need no change: the control register is per thread.

Owner re-review at 6f1977ad (19:04Z): fixed: F15 restores control settings only (sticky flags unspecified after a call; extern callees may change flags), trust row names the new boundary obligation; `Total<f32>`/`Total<f64>` Clone is an explicit bit copy (field-wise Clone unprovable); `trunc_from` named among obligations; testing compares NaN bits exactly for bit-preserving operations and checks foreign entry; summary names F15 and the 42 examples.

Owner review at 50f61bc4 (12-14 02:00Z): fixed: x87 quieting in both
directions (exported functions and callbacks returning to C on 32-bit
x86; postconditions hold of the returned value, C receives it quieted);
`/` and `sqrt` round from an integer quotient or square root with two
extra bits and a sticky bit, proved correct against integer statements
(cross-multiplication, squares of midpoints); differential tests never
observe a nondeterministic NaN's bits or anything computed from them,
and test each NaN-giving operation by `is_nan_bits` alone. Merged main
(spec/README.md conflict).

The owner accepted RFC 0060 on 2026-12-18 (PR 187 merged 09:42Z; asked to mark it accepted 19:02Z, build not started).
