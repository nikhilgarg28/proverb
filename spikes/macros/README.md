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

# Macros: does the pipeline hold together?

A second spike, `src/bin/pipeline.rs`, for decision M17 and the review of
the RFC. Run it with `cargo test --release --bin pipeline` and
`cargo run --release --bin pipeline`; add `-- sweep` for the larger
search.

## The questions

1. Can a macro be used in the crate that defines it, with no rule about
   where it is placed and no fixed order of items?
2. Do generated names come out the same whatever is asked first?
3. After an edit, is the incremental result the one a rebuild gives, and
   what is rechecked?

## What was tried

A crate is a set of items: structs that use macros, functions that refer
to names (generated ones included), helper functions that macros call,
and macros. A macro has ordinary code (helpers it calls, names it needs,
the names it generates) and template insides (names the generated bodies
refer to). Nothing is type-checked; an item's check is that every name it
mentions resolves.

Every stage is a memoized query that records what it read: a helper's
value, the check of a macro's ordinary code, the names an item's macros
generate, the table of all names, a lookup, the generated bodies, an
item's check. A query asked for while it is being computed is a cycle.

## The answers

1. Yes. A builder macro, its helper, its options struct, a struct using
   it and a function calling a generated method check together in one
   crate. A macro whose ordinary code needs a name it generates is
   reported as a cycle, as are two macros that need each other's output;
   one needing the other's is fine.
2. Yes: 300,000 random crates, each asked in five different orders, give
   the same names and the same accepted items. This needed one rule that
   was not obvious. When a macro's ordinary code mentions a generated
   name, the search for who generates it must skip an expansion that
   leads back to the macro, and must not treat that as an error unless the
   name is found nowhere else.
3. Yes: 30,000 random crates with 30 random edits each match a rebuild
   after every edit. Getting there took three corrections, each found by
   the test: a dependency still being computed counts as changed during
   revalidation; a result computed inside a cycle is not kept; and what
   such a discarded computation read is passed up to the query the cycle
   leads back to. Without recording that a macro read its helper, the test
   finds a stale result.

   On 2,000 structs using one macro and 2,000 functions calling generated
   methods, the queries rerun after an edit:

   | Edit | Reruns |
   |---|---|
   | One function body | that function's check |
   | The inside of the macro's template | every use's bodies; no names, no function |
   | The helper, returning the same value | the helper |
   | A field added to one struct | that struct's names and bodies, the name table, and every lookup of a generated name (2,002), after which nothing else |
   | The helper, so that every generated name changes | everything that uses the macro or a generated name |

   The fourth row is a cost: with one table of names, any change to
   generated names revalidates every lookup of a generated name. A
   macro that states the pattern of names it generates would let a lookup
   ask one item.

Two things the names stage must not do are enforced and tested: it cannot
read a type, and the body stage cannot add a name the names stage did not
produce.

## What this does not show

- No code is type-checked, so nothing here measures the cost of checking
  a macro's ordinary code early.
- Times are of string tables in a toy and say nothing about the compiler.
- One crate only; no signatures crossing crates.
- No parallel execution.

# The Rust profile

`rust-profile/` holds the generator and the raw `-Ztime-passes` output
behind the table in the RFC's Motivation: `gen.py` writes `src/lib.rs`
(200 structs, 60 enums, derives behind features), and each `tp_*.txt` is
one build. rustc 1.97, two cores, `CARGO_INCREMENTAL=0`. It is one
derive-heavy crate on one machine, and a motivation, not a prediction.
