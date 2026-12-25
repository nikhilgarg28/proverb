# Derives on a type with a const parameter

- **Kind:** task
- **Status:** open
- **Rules:** `gen.derive.impl`

## Goal

A type with a const parameter can't derive a trait that the library implements by
a macro. `Copy` and `Logical` work.

```proverb
#[derive(PartialEq)]
struct P<const N: usize> { a: u32 }

#[derive(Clone)]
struct Q<const N: usize> { a: [u8; N] }
```

- `PartialEq` gives P0201, "`P` takes 1 generic argument, and 0 are given", inside
  the derived implementation, and a P0225 that follows from it. The template
  names the type with its type parameters and leaves the const ones out.
- `Clone` gives P0300, "the compiler does not support deriving `Clone` for `P`
  yet".

## Required behavior

The derived implementation has the const parameters of the type, with their types,
and passes them wherever it names the type.

## Verification

For each derive of std: a struct and an enum with a const parameter, alone and
beside a type parameter.

## Log

### 2026-12-24
Found while making derived `==` on enums faster to check
([derived-enum-comparison-cost](derived-enum-comparison-cost.md)).
