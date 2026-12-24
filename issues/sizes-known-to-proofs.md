# What a proof knows about a type's size

- **Kind:** decision
- **Status:** open
- **Blocks:** `transmute` (RFC 0111), and closing [layout-from-a-snapshot-type](layout-from-a-snapshot-type.md)
- **Rules:** `mach.value`, `mach.value.size`

## Question

A type's layout can no longer be looked up by its snapshot type, which is
unsound. What may a proof know of `layout_size<T>()` and
`layout_align<T>()` instead?

```proverb
struct Padded { a: u8, b: u32, c: u8 }

logic fn known() -> @(layout_size<Padded>() === 12) { _ }
```

## Options

1. **The value, for every type without type parameters.** Two types'
   sizes can be compared, as `transmute` needs. A library's struct shows its
   size, and a client's proof about it can stop checking when a field is
   added.
2. **The value for scalars, arrays and pointers only.** A struct's size
   stays the library's own, and `transmute` between structs cannot be
   written.
3. **Nothing but that each type has one size.** Sound and smallest, and no
   two types' sizes can be compared.

## Log

### 2026-12-23
The owner chose the first
([type-sizes-are-computed-in-proofs](../design/decisions/type-sizes-are-computed-in-proofs.md)).
[RFC 0112](../design/rfcs/0112-sizes-known-to-proofs.md) has the rule. This
issue closes when it is accepted.
