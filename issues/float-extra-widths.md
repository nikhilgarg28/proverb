# Float widths beyond f32 and f64: f16, f128, bf16

- **Kind:** design
- **Status:** later
- **Blocks:** half-precision and quad-precision code (ML weights, graphics, audio, extended-precision numerics)
- **Rules:** `types.primitive`

## Scope

RFC 0060 brings `f32` and `f64` through the whole language. The owner
chose on 2026-12-12 (decision F6 of [floats](floats.md)) to leave `f16`,
`f128` and `bf16` to a later RFC, recorded here.

What carries over unchanged: the logic is generic in the format
(`Ieee<EXP, PREC>`), so each width is one alias (`Ieee<5, 11>`,
`Ieee<15, 113>`, `Ieee<8, 8>`) and the core's bit-level definitions take
the widths as arguments. Nothing in RFC 0060's design needs to change.

Questions the later RFC must answer:

1. **Every target Rust runs on** (the owner's standing requirement).
   Rust keeps `f16`/`f128` unstable because of per-target LLVM lowering
   bugs, missing runtime builtins, Cranelift gaps, and C ABI disagreements
   between GCC and Clang. Proposed rule: a width is exact on every target;
   where a backend's native lowering is not verified on a target, the
   value is stored as its bits and arithmetic calls a software routine.
   The cost accepted is a performance cliff on unverified targets.
2. **Software routines written in Proverb**, in std, proved against the
   logic's definitions (add, mul, div, sqrt, fma, conversions, rounding),
   so no trust and no C library is added. Alternative: Berkeley SoftFloat
   or compiler-rt builtins, trusted.
3. **C ABI.** `extern fn` with `f16`/`f128`/`bf16` admitted only on
   targets whose ABI is settled; rejected elsewhere.
4. **`bf16`.** Not an IEEE interchange format. `+ - * / sqrt` may run in
   `f32` and round back (exact, since 24 >= 2*8 + 2); `fma` needs a
   routine. Some hardware conversions flush subnormals, so a backend may
   use an instruction only where it is exact.
5. **Testing.** Every binary operation on `f16` and `bf16` can be tested
   exhaustively (2^32 operand pairs) against the kernel's definitions and
   each backend; `f128` by edge cases, random operands and `rustc_apfloat`.
6. **Elementary functions** for `f128`, which many platform math
   libraries lack (depends on F10 of [floats](floats.md)).

## Log

### 2026-12-12, RFC 0060

Discussed with the owner while deciding F6. He first leaned to all five
widths, then chose `f32` and `f64` now with this issue for the rest.
