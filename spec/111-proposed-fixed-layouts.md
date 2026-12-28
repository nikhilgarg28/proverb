# 111. Fixed layouts, bytes and conversions

The rules of [RFC 0111](../design/rfcs/0111-repr-and-transmute.md)
are in the chapters they amend.

## Where to find the rules

- [Chapter 2](02-types.md#fixed-layouts) defines fixed layouts, field
  offsets, common bytes of unions and [type identity](02-types.md#type-identity).
- [Chapter 6](06-operations.md#transmute) defines conversions by value,
  views, zeroing and [coercions](06-operations.md#coerce).
- [Chapter 9](09-memory.md#values-and-bytes) defines the byte classes,
  their laws, [pointer tags and recasting](09-memory.md#pointers-and-owned-memory).
- [Chapter 18](18-proposed-fungible-contracts.md) explains how a call
  determines the arguments of a contract.

The [design discussion](../issues/repr-and-transmute.md) records the choices.
