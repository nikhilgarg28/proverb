# Correctly rounded elementary functions in std

- **Kind:** design
- **Status:** later
- **Blocks:** `sin`, `cos`, `tan`, `exp`, `exp2`, `ln`, `log2`, `log10`, `powf`, `cbrt`, `hypot` and kin on `f32` and `f64`
- **Rules:** `types.primitive`

## Scope

Decision F10 of [floats](floats.md) (owner, 2026-12-12): std does not
call the C math library, whose results differ by platform. Elementary
functions come only as correctly rounded implementations written in
Proverb, proved against the `Ieee` model, so each is exact and the same on
every target and in constants.

Questions for the RFC that adds them:

1. **Logical definition of the exact value.** The logic has no reals. A
   correctly rounded `exp(x)` needs a statement of "the float nearest
   e^x". Options: rational interval bounds computed by series in the
   logic (the function's value is the unique float whose rounding interval
   contains e^x, shown by computable bounds), or a real-number theory in
   the logic.
2. **Algorithms.** CORE-MATH (correctly rounded, open source) gives
   algorithms with proven error bounds for binary32 and binary64; port and
   prove, or derive our own.
3. **Proof cost and compile time.** The proofs are std's, checked once at
   compiler build; users pay nothing.
4. **Performance.** CORE-MATH reports speeds comparable to glibc for
   many functions; to be measured on our backends before committing.
5. **Order.** Likely `sqrt`-adjacent first (`cbrt`, `hypot`), then `exp`,
   `ln`, `sin`/`cos`, then `powf`.

## Log

### 2026-12-12, RFC 0060

The owner chose F10 (b): only correctly rounded Proverb code, no C math
library, not even as an interim with opaque results.
