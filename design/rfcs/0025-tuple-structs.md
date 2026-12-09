# RFC 0025: Tuple structs

- **Status:** accepted
- **Issue:** issues/tuple-structs.md
- **Supersedes:** none

## Summary

A struct may have positional fields: `struct Pair(u16, bool);`, built as
`Pair(1u16, true)`, read as `p.0`, taken apart as `let Pair(a, b) = p;`.
Every type a field of a struct may have is allowed, proofs and permissions
included, and no field's type mentions another field, since a positional
field has no name to mention. A struct that needs that keeps named fields.
These are the owner's decisions of 2026-12-09.

Accepting this RFC authorizes the rules of
`spec/27-proposed-tuple-structs.md` and revises `types.struct`,
`mod.names.struct`, `mod.names.pattern`, `perm.record` (the rejection of
`struct Name(index: T) {..}` stays), `types.logical.model.structural`,
`gen.derive.shape` and `elab.table`. The core does not change. Nothing here has run:
the examples are fixtures a compiler has not checked.

## Motivation

The owner put tuple structs in the end-to-end subset (2026-12-09). Today
`struct Meters(u32);` is rejected with P0017, "a record with indices is a
permission, declared with `perm`", because RFC 0017 moved indexed records
to `perm Name(indices) { .. }` and kept the parenthesised list after
`struct` as an error. A newtype, a pair with a meaning, or a wrapper with
one proof field must today invent field names:

```
struct Meters { value: u32 }
struct Nonzero<const N: usize> { value: u32, ok: @(N > 0) }
```

## Design

```
struct Pair(u16, bool);
struct Wrap<T>(T);
struct Meters(pub u32);                                   // a field with visibility
struct Nonzero<const N: usize>(u32, @(N > 0));            // a proof field about a parameter
struct Held<C: Charter, a: Asset<C>, s: C>(Deed<C>(a, s)); // a permission field

fn flip(p: Pair) -> Pair { Pair(p.0, !p.1) }
fn first(p: Pair) -> u16 { let Pair(a, _) = p; a }
fn make() -> Nonzero<4> { Nonzero(7u32, _) }               // _ is a checked proof obligation
fn run() -> Meters { apply(3u32, Meters) }                // the constructor as a function (T1)
```

`types.struct.tuple`: fields are named `0`, `1`, .. and are read and
written through those paths, as a tuple's are. Classes are declared with
`#[derive(..)]` and checked against the fields, as for any struct: a tuple
struct is move-only unless declared otherwise. A field type may mention the
struct's parameters (types, consts, logical values), and not another field:
`struct Small(u32, @(self.0 < 100))` has no `self` (P0100), and is written
`struct Small { n: u32, small: @(n < 100) }`. So a permission field's
indices are the struct's parameters, and `perm.index-eq` and
`values.open.dependent` never relate two fields of a tuple struct:
assigning one field never needs another updated.

The parser tells the parenthesised forms apart by their entries. Today it
reports P0017 on seeing `(` after a struct's name; it must instead look
for an entry `name :`. A tuple struct lists types and ends with `;`, after
an optional `where`. An entry `name: T`, with or without a brace body, is
an index, still rejected with P0017 suggesting `perm`, and so is a list
that mixes the two. `struct Name();` is rejected (write `struct Name {}`),
as are a list followed by a brace body and the brace forms `Name { 0: e }`.

`types.struct.tuple.literal`: `Name(e..)` is a struct literal, not a call
of a function. It elaborates as a struct literal does, through the core's
construction, and permission arguments transfer by the literal's rules.
Every field must be visible where it is written (`mod.vis.fields`), so a
tuple struct with a private field is built only inside its module, through
a function it exports. `types.struct.tuple.pattern` is the struct pattern
with positions in place of names, under `values.match.modes`, plus `..` for
the fields not named, once. A wrong number of fields in a literal or a
pattern is P0205, the struct's error; its page gains a tuple-struct
example.

`mod.names.struct`: a tuple struct's name is in the type namespace and, as
its constructor, in the value namespace, as a variant with a payload is.
Today a struct with named fields is only a type and `Point(3)` calls a
function of the same spelling; for a tuple struct that function would
clash (P0101). `mod.names.pattern` resolves `Name(p..)` as it resolves a
variant.

`types.struct.tuple.constructor` (issue T1): where a function pointer is
expected, the name of a tuple struct whose fields are all runtime fields,
every generic parameter given and every field visible, is its
constructor's address. A logical, proof or permission field would be a
parameter of that kind, which a function pointer type cannot state
(`fn.pointer.from`).

The model of a tuple struct is a logical struct with its positional fields,
proof fields left out as for any struct
(`types.logical.model.structural`); the remaining fields keep their
positions as names, so `struct Checked(u32, @(N > 0), u8)` models as fields
`0` and `2`. The snapshot keeps proof fields. A derive sees
`Field<"0", A>` in the shape (`gen.derive.shape`).

### What each layer does

| Layer | Work |
|---|---|
| Grammar and parser | The declaration, `Name(..)` as an expression and a pattern; `p.0` exists |
| Resolution | The struct's name is in the type namespace and, as its constructor, in the value namespace (`mod.names.struct`) |
| Type checking | Positional fields, the constructor's type, arity (P0205) |
| Elaboration | A core struct with fields `0`, `1`, ..; the literal, pattern and paths of that struct; a generated constructor function only where T1 applies |
| Core | Nothing in its rules. The Lean model and `compiler/crates/core` hold field names as strings; the core printer and the litmus-core export must be checked to accept `0` |
| Logic | The model is a logical struct with the same positional fields (`types.logical.model.structural`) |
| Erasure | The layout of a struct with the same fields in order |

## Rules

| Rule | Examples |
|---|---|
| `types.struct.tuple` | `litmus-packages/types-struct-tuple/declare-build-read.accept.json`, `litmus-packages/types-struct-tuple/proof-and-perm-fields.accept.json`, `litmus-packages/types-struct-tuple/field-mentions-sibling.reject.json`, `litmus-packages/types-struct-tuple/indices-still-perm.reject.json`, `litmus-packages/types-struct-tuple/mixed-entries.reject.json`, `litmus-packages/types-struct-tuple/no-fields.reject.json` |
| `types.struct.tuple.literal` | `litmus-packages/types-struct-tuple/declare-build-read.accept.json`, `litmus-packages/types-struct-tuple/wrong-arity.reject.json`, `litmus-packages/types-struct-tuple/private-field-literal.reject.json` |
| `types.struct.tuple.pattern` | `litmus-packages/types-struct-tuple/pattern.accept.json`, `litmus-packages/types-struct-tuple/pattern-wrong-arity.reject.json`, `litmus-packages/types-struct-tuple/pattern-two-rests.reject.json` |
| `types.struct.tuple.constructor` | `litmus-packages/types-struct-tuple/constructor-as-function.open.json`, `litmus-packages/types-struct-tuple/constructor-with-proof-not-function.reject.json` |

The constructor's examples are open on issue T1 until the owner decides
it.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | A new declaration form; a tuple struct is a struct everywhere a struct is, with classes declared by `#[derive]` |
| Contracts, logic and proofs | Proof fields are allowed; a proof field cannot depend on another field |
| Ownership and permissions | Permission fields are allowed; their indices are the struct's parameters |
| Erasure and runtime behavior | Same as the equivalent named struct |
| Modules, compilation and caching | The constructor is a value-namespace name, so a tuple struct and a function of one name in one module clash (P0101), a change to `mod.names.struct` |
| C interoperability | None if T2 (b) is taken: a tuple struct is not `extern` |
| Diagnostics | P0017 keeps its text for indexed and mixed lists; P0205 covers a wrong number of fields in a literal or pattern; a field type that tries to name a sibling gets P0100 ("`self` means nothing here"), with a new note to name the fields |
| Trust model and Lean model | None |

## Alternatives

- **Keep named fields only.** Costs a name for every newtype field.
- **Allow fields to mention siblings as `self.0`.** Offered to the owner;
  the owner chose no mentions, so a dependent struct keeps names.
- **Spell tuple structs differently, to keep `(..)` after `struct` for
  indices.** RFC 0017 already moved indices to `perm`, so the list is free.

## Prior art

Rust's tuple structs, with the same syntax, positional fields `.0`, and
constructors usable as functions. Rust has no dependent fields, so its
question of mentioning a sibling does not arise.

## Unresolved questions

[issues/tuple-structs.md](../../issues/tuple-structs.md): T1 the
constructor as a function value (recommended yes), T2 `extern` tuple
structs (recommended no). Implementation
follows the end-to-end order: grammar and parser, resolution, types,
elaboration, with each fixture run when its layer lands.
