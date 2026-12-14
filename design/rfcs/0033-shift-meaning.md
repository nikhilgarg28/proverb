# RFC 0033: Shifts by their mathematical meaning

- **Status:** accepted
- **Issue:** issues/shift-meaning.md
- **Supersedes:** none

## Summary

`x << n` means `x * 2^n` and `x >> n` means `floor(x / 2^n)`, for every
count. A left shift is arithmetic like `*`: it aborts when its exact result
does not fit, and it is proved, with no test, where facts show it fits.
Wrapping stays explicit through `wrapping_shl`. A right shift always fits
and has no obligation. The shift methods follow the same reading.

This changes accepted decisions T17-T18 of RFC 0005, which made shifts
require a count below the width, drop bits without notice, and reduce
counts modulo the width in the wrapping methods, and the sentence of RFC
0009 that 128-bit shift counts need a proof of being below 128. The owner decided the new
meaning on 2026-12-09, in the project chat. Accepting this RFC authorizes
the revised text of `ops.int.bits`, `ops.int.shift-methods`,
`ops.result-facts`, `logic.runtime-arith` and the shift rows of
`ops.split`, and the changed examples below.

The chapter 13 core and runtime implement this meaning in PR #132, which is
not merged and is not under this branch: there the IR's shifts, the C,
Cranelift and LLVM backends, and the Lean models of the core and the IR
agree on 23 runnable programs of shifts (`cargo xtask diff-run --core`). Elaboration of source shifts to
those primitive operations is not built yet, so no example below has been
run through the compiler.

## Motivation

```proverb
fn bucket(h: u64, bits: u32) -> u64 { h >> (64 - bits) }
fn flags(x: u8) -> u8 { x << 4u32 }
```

Under the accepted rules `bucket` is rejected unless the caller proves
`64 - bits < 64`, although a right shift by 64 has an obvious answer, and
`flags` silently drops the top four bits of `x`. Every other arithmetic
operator in Proverb either fits or fails: `x * 16` aborts where `x << 4`
truncates, so the two spellings of one product disagree, and a proof
about `x << 4` must reason about bit truncation instead of
multiplication.

## Design

```proverb
fn scale(x: u8) -> (r: u8) needs(@(x < 16)) gives(@(r === x * 16)) { x << 4u32 }
fn hash_step(h: u32) -> u32 { h.wrapping_shl(5u32) ^ h }
fn top(x: u64, n: u32) -> u64 { x >> n }            // 0 once n >= 64
```

- `x << n` is the integer `x * 2^n`. It is checked like `*`: it aborts
  when the result does not fit the type, and `ops.checked.elide` makes it
  proved where `linear` shows it fits. A count of `W` or more fits only
  for `x == 0`.
- `x >> n` is `floor(x / 2^n)`: zeros come in for unsigned types and the
  sign for signed ones. It always fits, so it has no obligation and never
  aborts. A count of `W` or more gives `0` or `-1`.
- The amount of `<<` and `>>` may be any unsigned integer type; the
  methods keep `u32` (S1, recommended option b). A signed amount is
  rejected, so no rule for a negative amount is needed.
- `checked_shl(n)` is `Some(x * 2^n)` when that fits, else `None`.
  `wrapping_shl(n)` is `x * 2^n` reduced into the type (`D_W(U_W(..))`,
  as for every wrapping method), so `0` once `n >= W`.
  `overflowing_shl(n)` pairs that with whether `x * 2^n` does not fit
  (for a signed type, also when only the sign would change).
- `checked_shr(n)` is always `Some(x >> n)`, `wrapping_shr(n)` is
  `x >> n`, and `overflowing_shr(n)` is `(x >> n, false)` (S2). That
  `wrapping_shr` does not reduce its count follows from `ops.int.variants`,
  which reduces the result, not the count.
- The `ops.split` table loses its proved shift row: `<<` joins `+`, `-`
  and `*` in the checked column, and a right shift has nothing to prove.
- The facts of a shift (`ops.result-facts`, `logic.runtime-arith`): the
  result of `x << n` is `x * 2^n`; the result `r` of `x >> n` satisfies
  `r * 2^n <= x < (r + 1) * 2^n`. `2^n` for a variable `n` is not linear,
  so `ops.checked.elide` removes the check of `x << n` only where `n` is
  a constant or the facts are otherwise linear.

## Rules

| Rule | Examples |
|---|---|
| `ops.int.bits` | `litmus/ops-int/shift-by-usize.accept.prvb`, `litmus/ops-int/shift-by-signed.reject.prvb`, `litmus/ops-int/left-shift-fits.accept.prvb`, `litmus/ops-int/left-shift-overflow.accept.prvb`, `litmus/ops-int/left-shift-loses-bits.reject.prvb`, `litmus/ops-int/right-shift-past-width.accept.prvb`, `litmus/ops-int/right-shift-past-width.reject.prvb`, `litmus/type-numeric/signed-shift.accept.prvb`, `litmus/type-numeric/right-shift-families.accept.prvb` |
| `ops.int.shift-methods` | `litmus/type-numeric/checked-shifts.accept.prvb`, `litmus/type-numeric/shift-families.accept.prvb`, `litmus/type-numeric/shift-families.reject.prvb`, `litmus/type-numeric/right-shift-families.accept.prvb` |
| `ops.split` | `litmus/ops-int/left-shift-fits.accept.prvb`, `litmus/ops-int/left-shift-overflow.accept.prvb`, `litmus/ops-int/right-shift-past-width.accept.prvb` |
| `ops.result-facts` | `litmus/ops-int/left-shift-fits.accept.prvb`, `litmus/ops-int/left-shift-loses-bits.reject.prvb`, `litmus/ops-int/right-shift-past-width.accept.prvb` |
| `logic.runtime-arith` | `litmus/ops-int/left-shift-fits.accept.prvb`, `litmus/ops-int/left-shift-loses-bits.reject.prvb` |

`ops.split` has no new reject example of its own: the change removes an
obligation, and the checked case it adds aborts at run time rather than
being rejected, which `left-shift-overflow.accept` shows with a run line.
A reject example cannot show the abort: after a left shift that cannot
fit, the return point is unreachable and any contract holds there.

The `needs(@(n < 56))` in `litmus/ops-int/shift-by-u32.accept.prvb` is no
longer needed but still correct, and is left unchanged. Under S1's
recommended option, `litmus/ops-int/shift-by-usize.reject.prvb` becomes
`shift-by-usize.accept.prvb`, and `shift-by-signed.reject.prvb` keeps a
rejection for signed amounts. If the owner keeps `u32` (option a), those
two return to the old example.

Today's compiler still implements the old meaning, and the litmus records
show it: `right-shift-past-width.reject` is reported, but for the old
count obligation, not the result contract it marks. The build PR must
re-record it after removing that obligation.

Changed expectations of examples decided by RFC 0005:
`signed-shift.accept` (`64i8 << 1` no longer gives `-128`; the example now
shifts `-64` and uses `wrapping_shl` for the truncating form),
`checked-shifts.accept`, `shift-families.accept`, `shift-families.reject`
and `right-shift-families.accept` (flags report lost bits; counts are not
reduced), and `shift-by-usize.reject`, now an accepted example (S1). These need the `expectation-change` label.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | The amount of `<<` and `>>` may be any unsigned integer type (S1); the shift methods keep `u32` |
| Contracts, logic and proofs | `x << n` gives `r == x * 2^n` and `x >> n` gives floor division; the facts of `ops.result-facts` follow. No count obligation remains |
| Ownership and permissions | None |
| Erasure and runtime behavior | `<<` elaborates to the core's left shift in the mode of `+` (checked or proved), `wrapping_shl` to the wrapping one, `>>` to the right shift; all exist in chapter 13 Core and the runtime IR |
| Modules, compilation and caching | None |
| C interoperability | The backends never give C, Cranelift or LLVM a count of `W` or more; they select the result apart |
| Diagnostics | A failing checked left shift aborts with "integer shift overflow". The build PR removes the count obligation (`codes::shift_proof` in `compiler/crates/elab/src/codes.rs`) and its teaching in `diagnostics/P0312.md` |
| Trust model and Lean model | `CoreSpec/Prim.lean` states the meaning for both interpreters |

## Alternatives

- **Keep RFC 0005's reading** (Rust's): shifts need `n < W`, drop bits,
  and the methods mask the count. Familiar to Rust users, but `<<` is the
  one arithmetic operator that loses information silently.
- **`<<` wraps by default** while `+` and `*` stay checked. Cheaper for
  hash and packing code ported from Rust, at the cost of one exception to
  the operator rule; the owner chose the uniform rule.

## Prior art

Rust's `<<` drops bits and panics in debug builds only on a count of `W`
or more; its `checked_shl` tests only the count. C leaves both an
oversized count and signed overflow undefined. Python's `<<` and `>>` on
unbounded integers are exactly `x * 2^n` and `floor(x / 2^n)`, the meaning
proposed here, with the fixed width handled as for `*`.

## Unresolved questions

S1 and S2 in [shift-meaning](../../issues/shift-meaning.md), each with a
recommendation; neither blocks the other. Implementation order once
accepted: elaboration lowers source shifts and the shift methods to the
chapter 13 primitive operations (already built and tested at the core
and runtime level), then the examples above run through the compiler.
