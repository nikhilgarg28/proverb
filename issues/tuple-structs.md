# Tuple structs

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0025; tuple structs in the end-to-end subset
- **Rules:** `types.struct.tuple`, `types.struct.tuple.literal`, `types.struct.tuple.pattern`, `types.struct.tuple.constructor`, `types.struct`, `perm.record`, `elab.table`

## Question

[RFC 0025](../design/rfcs/0025-tuple-structs.md) adds `struct Name(T, ..);`.
The owner decided (2026-12-09) that tuple structs are in the end-to-end
subset, that every field type is allowed, and that no field's type
mentions another field. Two choices remain.

| # | Question | Options | Recommended |
|---|---|---|---|
| T1 | Is the name of a tuple struct a function where a function pointer is expected (`map(Meters)`)? Blocks `types.struct.tuple.constructor` | (a) Yes, when every field is a runtime field. (b) No; write a function or a closure | (a): it is the common newtype use, and a constructor with only runtime fields is a function with no contract |
| T2 | May a tuple struct be `extern` with C layout? Blocks the `extern struct` part of `types.struct.tuple` | (a) Yes, fields in order. (b) No, C structs keep named fields | (a): C has no names in its layout, and fields in order is the same layout |

## Log

### 2026-12-09

Raised with RFC 0025, after the owner asked for tuple structs in the
subset and chose: every field type, no field mentioning another.
