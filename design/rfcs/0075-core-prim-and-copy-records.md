# RFC 0075: Wrapping conversion values and logical values as Copy

- **Status:** draft
- **Issue:** issues/core-prim-and-copy-records.md
- **Supersedes:** none

## Summary

Two chapter 13 rules changed while the subset was built, and no RFC lists
them: `core.check.prim` (the value a wrapping integer conversion gives) and
the definition of *Copy* in the core, which `pr-check` counts under
`core.ctx.own.cell`. Neither change has a recorded owner decision, so this
RFC proposes them for acceptance rather than recording them as decided.

Accepting it authorizes the specification text now in chapter 13 for:

1. **Wrapping conversion values.** A wrapping integer conversion that can
   fail gives the low `W` bits of the source in the target's signedness,
   in the shapes the standard library's contracts are written in.
2. **Logical values are Copy.** A proof or logical value other than a
   permission holds nothing, so it is Copy in the core, as
   `types.class.copy` already allows for a `Copy` type's fields.

## Motivation

`u8::truncate(x)` from every integer type (`ops.int.convert`) is a std
function whose body is the wrapping conversion primitive and whose
contract states the result:

```proverb
impl Truncate<u8> for i16 {
    #[attr(Lang { item: "intrinsic.convert.wrapping.i16.u8" })]
    fn truncate(x: i16) -> (r: u8)
        gives(@(r === to_nat((x % 256 + 256) % 256)));
}
```

The contract is proved by reflexivity against the value the core gives
the primitive's result, so the two must have the same shape. Before
this change, the core gave no value at all for a conversion that can
fail, and nothing about `r` could be proved.

`std::lifetime::Ref` is `Copy` and keeps the lent value's model in a
field (`captured: ModelOf<T>`). The type checker allows that field
(`types.class.copy`: fields must be Copy and none a permission), but the
core did not count a logical value as Copy, so it rejected copying a
`Ref`.

## Design

### Wrapping conversion values (`core.check.prim`)

A wrapping conversion between integer types, from `x` of width `ws` to a
type of width `W`, with `M = 2^W` and `H = 2^(W-1)` written as numerals:

| Source → target | Value | Fits by |
|---|---|---|
| unsigned → unsigned | `x % M` (`Nat.mod`) | `Nat.mod_lt` |
| signed → unsigned | `Int.toNat (((x % M) + M) % M)` (`Int.tmod`) | `Int.wrap_nonneg`, `Int.wrap_lt` |
| unsigned → signed | `(x + H) % M - H` on `Nat` (`Int.subNatNat`) | `Int.wrap_nat_fits` |
| signed → signed | `((x + H) % M + M) % M - H` on `Int` | `Int.wrap_fits` |

A conversion that every source value survives (to a type at least as
wide, signed to unsigned excluded) still gives the value itself, as
before. `x as T` on a widening pair lowers to the same primitive, and a
user proof about a widened value should not need a modulo fact.

The four lemmas are new in the prelude and proved in the Lean model
(`CoreSpec/NatLemmas.lean`). Kernel litmus cases check the values
(`-1` from `i8` to `u8` is `255`, `300` from `u16` to `i8` is `44`,
`128` from `u8` to `i8` is `-128`) and a wrong value is rejected.

### Logical values are Copy (`core.ctx.own.cell`)

The definition of *Copy* in chapter 13 adds "a proof or logical value
other than a permission, which holds nothing". Copying it duplicates no
resource. A permission is never Copy.

## Rules

| Rule | Examples |
|---|---|
| `core.check.prim` | `litmus/ops-proved/chained-adds.accept.prvb` |
| `core.ctx.own.cell` | `litmus/life-lend/captured-model.accept.prvb` |

Neither rule has a source rejection example. A wrong conversion value or
a copy of a non-Copy logical value is a term elaboration never emits, so
no source program reaches those rejections. The core corpus
(`litmus-chapter13/`) has the rejection cases: the conversion values
that are "not the source value", checked by both kernels. The wrapping
conversions themselves are reachable from source only through std's
intrinsic functions, which the std build checks.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. |
| Contracts, logic and proofs | A wrapping conversion's result now has a value that proofs can use. |
| Ownership and permissions | Logical values may be copied; permissions may not. |
| Erasure and runtime behavior | None: the run-time conversion is unchanged. |
| Modules, compilation and caching | None. |
| C interoperability | None. |
| Diagnostics | None. |
| Trust model and Lean model | Four new prelude lemmas, proved in Lean; both kernels state the same values. |

## Alternatives

- Leave a wrapping conversion's result a fresh variable. Then std's
  `truncate` contracts can't be proved.
- State every wrapping conversion as the full modulo form, the lossless
  ones included, so that a contract shared by 32- and 64-bit targets has
  one shape. This would add a modulo fact to every widening `as`. The
  proposal keeps the value for lossless pairs, and leaves proving
  `x % M === x` from `x < M` to search.
- Unsigned to unsigned through the source's bits at the wider width
  (`Int.toBits`), as first built. The table's forms are the ones std
  writes.

## Prior art

Rust's `as` between integers keeps the low bits; Lean's `Int.toNat` and
`Int.emod` give the same values. The shapes are chosen to match how the
std contracts read.

## Unresolved questions

R1 and R2 in the issue ask the owner to accept each part. The build is
on the integration branch (conversion names ed48ba91c, values 39a18eecc).
It goes to main in a separate build PR once this is accepted.
