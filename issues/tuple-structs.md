# Tuple structs

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner’s acceptance of RFC 0025 on 2026-12-09, recorded on PR #129
- **Blocks:** RFC 0025; tuple structs in the end-to-end subset
- **Rules:** `types.struct.tuple`, `types.struct.tuple.literal`, `types.struct.tuple.pattern`, `types.struct.tuple.constructor`, `types.struct`, `mod.names.struct`, `mod.names.pattern`, `perm.record`, `types.logical.model.structural`, `gen.derive.shape`, `elab.table`

## Question

[RFC 0025](../design/rfcs/0025-tuple-structs.md) adds `struct Name(T, ..);`.
The owner decided (2026-12-09) that tuple structs are in the end-to-end
subset, that every field type is allowed, and that no field's type
mentions another field. Two choices remain.

| # | Question | Options | Recommended |
|---|---|---|---|
| T1 | Is the name of a tuple struct a function where a function pointer is expected (`map(Meters)`)? Blocks `types.struct.tuple.constructor` | (a) Yes, when every field is a runtime field. (b) No; write a function or a closure | (a): it is the common newtype use, and a constructor with only runtime fields is a function with no contract |
| T2 | May a tuple struct be `extern` with C layout? Blocks nothing in the subset | (a) Yes, fields in order, named `_0`, `_1`, .. in C headers and matched by position against imported headers. (b) No: a C struct has named fields, and an `extern struct` names them | (b): `trust.layout` checks admitted structs against their headers by name, and positional names would need a naming scheme in both directions |

## Log

### 2026-12-09

Raised with RFC 0025, after the owner asked for tuple structs in the
subset and chose: every field type, no field mentioning another.

A fresh review of the draft (2026-12-09) found that classes are declared,
not inferred; that the constructor's name revises `mod.names.struct`; that
field visibility governs the literal, pattern and constructor; and that
several parse forms, the model, derive shapes and C layout were unstated.
The rules now state each. T2's recommendation changed to (b), and the
constructor examples are open on T1.

The owner took T1 (a): the name of a tuple struct whose fields are all
runtime fields is its constructor where a function pointer is expected,
as in Rust (2026-12-09).
The owner took T2 (b): a tuple struct is not `extern` (2026-12-09).

### 2026-12-09, accepted

The owner accepted RFC 0025 (2026-12-09, 03:46 UTC) together with RFCs
0025, 0026 and 0027, with no further decision.

### 2026-12-09, examples aligned to the compiler

The owner chose to align the RFC's example texts to the type checker's
messages, as an expectation change: the arity errors quote the struct
name (P0205), the permission-field example imports its permission
names, the private-field example puts `Meters` in its own module file
(P0204), and the proof-field constructor example is now a P0209
rejection rather than an open question. Rule text is unchanged.
