# The serialized core

A core program is a JSON document. This describes format version 0, which
covers the fragment the Lean model covers. The types are in `src/syntax.rs`
and, on the Lean side, in `lean/Proverb/Syntax.lean` with the writer in
`lean/Export.lean`.

## Encoding

| Kind of value | JSON |
|---|---|
| A constructor with no fields | Its name as a string: `"Skip"` |
| A constructor with one field | An object with one key: `{"Var": "x"}` |
| A constructor with several fields | An object whose value is an array: `{"App": [f, a]}` |
| A record | An object with a key for each field |
| A pair | An array of two |
| A list | An array |
| An absent optional value | `null` |
| A number | An unsigned integer that fits in 64 bits |

Constructor names are those of `src/syntax.rs`. A record's keys are its
field names there.

## Foreign metadata

Function, struct and enum declarations have optional `linkage`: `"Internal"`
(the default), `"C"` (private extern qualification), or
`{"Export":"PublicName"}` (unrestricted public extern publication).
Omitted metadata preserves the meaning of existing files. The Lean writer
omits defaults. Defined C functions are checked against the conservative
entry rule before erasure, even when unused. Extern structs are checked
recursively from complete fields; annotated enums are currently rejected.

Programs have optional `type_exports`, a list of `["PublicAlias", type]`
pairs with already-resolved targets. These publish typedefs, not new nominal
types or symbols; the targets must already be admitted extern values.
Foreign publication names must be nonempty and unique across functions,
structs and aliases. The backend additionally validates C identifiers.

Imported trusted declarations with no body remain distinct from checked
foreign entries: they cannot declare named exports. Core v0 has no C header
imports or function-pointer values. Source-to-core elaboration must preserve
qualification, publication and logical obligations for the core checker.

## Differences between the two sides

- The Lean model has a binary `seq` and a `skip`. The writer flattens every
  chain of `seq` into one `Block`. An empty block and `Skip` mean the same.
- The Lean model's numbers are unbounded. A core file's numbers fit in 64
  bits, and the compiler's evaluation of closed arithmetic leaves a term
  unevaluated where the result would not.

## Files

- `litmus-core/<name>.<accept|reject>.json`: one litmus program, with what
  the model said about it (`lean.verdict`, `lean.error`, `lean.outcome`) and
  what its author required (`expect`, `run`).
- The exporter's `fuzz` command writes one random program per line, with
  the seed and the model's verdict. Its optional `outcome` field records
  the interpreter's result for native execution comparisons. Older readers
  ignore this metadata and older exports omit it; the program format is
  unchanged.

## Changing the format

The two sides are written by hand against this page. `cargo xtask
diff-core` reads everything the Lean side writes, so a mismatch fails
there. A single schema from which both are generated is an
[issue](../../../issues/core-schema-single-source.md).
