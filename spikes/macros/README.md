# Macros: can a template be checked once?

A spike for [RFC 0006](../../design/rfcs/0006-macros.md). Run it with
`cargo test --release` and `cargo run --release` in this directory;
`cargo run --release -- sweep` runs the larger search.

## The questions

1. If a macro is checked once where it is defined, can a use that meets
   the macro's stated obligations ever expand to code the ordinary checker
   rejects? Which conditions does the definition check need?
2. Can the names a macro generates be computed before types are resolved,
   independently of the order in which a package's items are processed?
3. Can the contract of a derived `PartialEq` be established once, or only
   for each instance?

## What was tried

One Rust file, no dependencies.

- **An object language**: structs with typed fields, two field attributes
  (skip, rename), three traits, expressions with field access, comparison,
  `if`, `return`, `let`, trait calls, struct literals and vector literals,
  and a checker for it.
- **A macro language**: templates over that language with loops over
  field or argument lists (filtered by attribute, reversed), attribute
  tests, names computed from field names, obligations on one element or
  on a list, a generated struct, generated methods, and expression macros
  with arguments of one type or of many.
- **A definition check** that runs the macro on a representative use (a
  struct with one field of each attribute class per level of loop nesting,
  each field of its own unknown type) and checks the result. It returns
  *checked once* with the structural conditions left for each use,
  *check at each use*, or *rejected*.
- **A property test**: random macros, random uses. For a macro checked
  once and a use that meets its obligations, the expansion is checked
  directly. Any error is a disagreement.
- **Mutations**: each condition of the definition check is switched off in
  turn, and the search must then find a disagreement.
- **A names stage** over three structs whose fields refer to each other's
  generated types, run in all six orders.
- **A toy logic** for the contract "`eq` returns true exactly when every
  field is equal": a truth table with one atom per field.
- **The real compiler**: the code a derive of `PartialEq` would generate
  for a three-field struct, written by hand and given to `proverb check`
  ([partial_eq_instance/lib.prvb](partial_eq_instance/lib.prvb), the last
  of three forms tried).

## The answers

1. No disagreement in 545,612 macros checked once and 3,676,532 passing
   uses (ten seeds). Eight conditions are each needed; the search finds a
   disagreement without any one of them:
   - a loop iteration's `let`s and value are not visible after it;
   - generated names are shown distinct, or checked at each use;
   - a struct literal's coverage of fields is shown, or checked at each use;
   - a placement the check cannot decide sends the macro to checking at
     each use;
   - the representative has a field of every attribute class;
   - an obligation on a list covers only that list;
   - the representative's fields have different types;
   - the representative has as many fields of each class as loops nest.

   The last was not anticipated. The first version of the check accepted a
   macro that compared two different fields of the same class, and the
   search found a struct where their types differ.
2. Yes for a macro that reads only its own item: one result over six
   orders. A macro that asks whether a field's type is known gives two
   results, and the definition check rejects it.
3. In the toy logic, yes: the contract is established on the
   representative and holds on every use tried, and a comparison that
   skips fields is not established once and fails on 8,087 of 20,000
   random structs, each caught when the instance is checked. In the
   compiler, unknown: `proverb check` reports P0300, because methods of a
   trait implementation, `==` on models and a contract stating equality
   field by field are not translated to the core yet.

## What this does not show

- Enums and `match` are not modelled.
- The macro language has no general code. A macro that branches on a
  field's name, a count or a string's contents is outside it, and the
  representative check is not sound for such a macro. The RFC proposes
  checking templates in place instead (decision M15); that check is not
  built here.
- The toy logic is not Proverb's prover, and a fixed representative is not
  an induction over a list of fields.
- The timing printed by `cargo run` compares two toy checkers.
