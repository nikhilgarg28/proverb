# Tuple structs

- **Kind:** design
- **Status:** open
- **Blocks:** the surface syntax of trait values in RFC 0012
- **Rules:** `types.struct`, `types.struct.literal`

## Scope

Add tuple structs, `struct Meters(f64);`, built with `Meters(3.0)` and taken apart with
`let Meters(x) = m;`. Today a struct has named fields only (`types.struct`), and the only
positional constructors are enum variants.

The design must answer:

- how positional fields interact with dependent fields, proofs and permissions, which a
  struct literal must supply explicitly (`types.struct.literal`);
- field visibility, and whether a tuple struct with a private field can be built or matched
  outside its file;
- whether the constructor is also a value (a function address), as in Rust;
- how classes (`Copy`, `Discard`) and models follow from the fields;
- whether a type alias of a tuple struct may be used as its constructor and pattern.

Trait values depend on it. The owner wants `Any<|S: Show| Box<S>>` to be treated as a
tuple struct with one field. Its constructor (`AnyShow(Box::new(p))`) and pattern
(`let AnyShow(b) = &d;`, `let Any::<T>(b) = &d;`) are then the tuple-struct forms, and no
`pack` or `unpack` operation appears in source.

## Log

### 2026-12-06, RFC 0012 design PR
The owner decided that Proverb will have tuple structs, and that trait values use their
constructor and pattern.
