# RFC 0025: Tuple structs

- **Status:** draft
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
`perm.record` (wording only: the rejection of `struct Name(index: T) {..}`
stays) and `elab.table`. The core does not change. Nothing here has run:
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
written through those paths, as a tuple's are. The classes of the struct
(Copy, Discard, Logical) follow from the fields as for any struct. A field
type may mention the struct's parameters (types, consts, logical values),
and not another field: `struct Small(u32, @(self.0 < 100))` has no `self`
(P0100), and is written `struct Small { n: u32, small: @(n < 100) }`.

The parser tells the two parenthesised forms apart by their entries: a
tuple struct lists types and ends with `;`; an entry `name: T` is an index,
and `struct Seat(row: Nat) { .. }` stays rejected with P0017, suggesting
`perm`.

`types.struct.tuple.literal` and `types.struct.tuple.pattern` are
`types.struct.literal` and the struct pattern with positions in place of
names, plus `..` for the fields not named.

`types.struct.tuple.constructor` (issue T1): where a function pointer is
expected, the name of a tuple struct whose fields are all runtime fields is
its constructor's address. A field that is logical, a proof or a permission
would need a contract or a `needs` block, which a function pointer cannot
carry (`fn.pointer.from`).

### What each layer does

| Layer | Work |
|---|---|
| Grammar and parser | The declaration, `Name(..)` as an expression and a pattern; `p.0` exists |
| Resolution | The struct's name is in the type namespace and, as its constructor, in the value namespace |
| Type checking | Positional fields, the constructor's type, arity (P0201) |
| Elaboration | A core struct with fields `0`, `1`, ..; the literal, pattern and paths of that struct; a generated constructor function where T1 applies |
| Core | Nothing: a struct's field names are names, and `0` is one |
| Logic | The model is a logical struct with the same positional fields (`types.logical.model.structural`) |
| Erasure | The layout of a struct with the same fields in order |

## Rules

| Rule | Examples |
|---|---|
| `types.struct.tuple` | `litmus-packages/types-struct-tuple/declare-build-read.accept.json`, `litmus-packages/types-struct-tuple/proof-and-perm-fields.accept.json`, `litmus-packages/types-struct-tuple/field-mentions-sibling.reject.json`, `litmus-packages/types-struct-tuple/indices-still-perm.reject.json` |
| `types.struct.tuple.literal` | `litmus-packages/types-struct-tuple/declare-build-read.accept.json`, `litmus-packages/types-struct-tuple/wrong-arity.reject.json` |
| `types.struct.tuple.pattern` | `litmus-packages/types-struct-tuple/pattern.accept.json` |
| `types.struct.tuple.constructor` | `litmus-packages/types-struct-tuple/constructor-as-function.accept.json`, `litmus-packages/types-struct-tuple/constructor-with-proof-not-function.reject.json` |

`types.struct.tuple.pattern` has no rejection of its own: a wrong pattern
is the struct pattern's error (P0205).

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | A new declaration form; a tuple struct is a struct everywhere a struct is |
| Contracts, logic and proofs | Proof fields are allowed; a proof field cannot depend on another field |
| Ownership and permissions | Permission fields are allowed; their indices are the struct's parameters |
| Erasure and runtime behavior | Same as the equivalent named struct |
| Modules, compilation and caching | The constructor is a value-namespace name, so a tuple struct and a function of one name in one module clash (P0101) |
| C interoperability | `extern struct Name(T, ..);` has C layout, fields in order (issue T2) |
| Diagnostics | P0017 keeps its text for `struct Name(index: T) { .. }`; a field type that tries to name a sibling gets P0100 with a note to name the fields |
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
constructor as a function value, T2 `extern` tuple structs. Implementation
follows the end-to-end order: grammar and parser, resolution, types,
elaboration, with each fixture run when its layer lands.
