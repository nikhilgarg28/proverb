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
| A structural number | An unsigned integer that fits in 64 bits |
| A logical natural | `{"Nat": n}` for a small value; `{"BigNat": "decimal digits"}` for an unbounded one |

Constructor names are those of `src/syntax.rs`. A record's keys are its
field names there.

An erased resource step may use `StepInstance` with a free generic call
target, a list of permission arguments and a list of result names. Core
checks the instantiated signature and includes the declaration in the
resource-step cycle check. Preparation rewrites it to a checked `Step`.

`TokenStep` contains a primitive erased token operation. `Create` is
`[carrier, value, validity, location_name, token_name]`. `Split` is
`[token, left, right, first_name, second_name]`. `Join` is
`[first, second, token_name]`, and `Validate` is `[token, proof_name]`.
`Update` is `[token, replacement, frame_proof, token_name]`.
`ValidateTwo` is `[first, second, disequality_proof, proof_name]`.
`Transfer` is `[source, indices, destination]`. It moves an owned token
to a fresh binding. `indices` is `null` to keep its type, or a pair of
`{value, equality}` records for the location and contribution. Each
equality proves that the original index equals the supplied value at the
token's unchanged carrier. A `null` equality uses reflexivity checked by
the kernel.
Values and proofs are typed kernel terms. Their binders are the function's
type models and logical witnesses, followed in order by the location
values from `Create` and the proofs from `Validate` and `ValidateTwo`.
`Create` issues an opaque `Loc<R>` and an owned token. `Split`, `Join` and `Update` consume
their inputs and keep the location. `Update` requires evidence of validity
preservation under every frame of the carrier. `Validate` borrows one token
and binds a proof of its contribution's validity. `ValidateTwo` borrows two
tokens at one location and checks that their exact contributions differ
before binding a proof of validity of their join. Continuing case arms and
loop exits agree on which incoming tokens remain live. Every backedge
preserves the live tokens on loop entry. Proof, location, and token names
created inside an arm or iteration belong to that region. An erased step
needs no runtime dictionary entry.

`TokenStep.Record` stores primitive permissions in an erased local record.
`Declare` is `[name, fields]`, where fields pair a name and a token type.
`Put` is `[record, field, token]` and moves an owned token into an empty
field of the open record. `Take` is `[record, field, destination]` and
moves its actual contents into a fresh binding. `Pack` is `[record, proofs]`,
where `proofs` pairs a field name with an optional equality proof for each
index. Every field must be present and match the declared carrier and indices.
`Unpack` takes a packed record name and opens its fields for further moves.
`Move` is `[source, destination]` and transfers a packed record with all its
fields to a fresh binding. The source binding becomes unavailable.
Local record operations currently stay in their declaring control-flow region.

A nominal permission declaration can provide a `layout` with an
`indices` telescope, named logical `values` and named token `fields`.
The value types follow the index binders. The token types refer to the
complete logical telescope. Both checkers validate this declaration
with its declared type models and bound witnesses, including unused
layouts.

`PackAs` is `[record, permission_type, logical_values, field_equalities]`.
It checks the packed fields against the instantiated layout and retains
the nominal type, checked indices and logical field values. `BorrowAs` is
`[record, permission_type, field, loan, mode]`. It checks that type and
its indices before creating the shared or exclusive field loan. Unpacking
ends the association with the nominal layout. Moving a packed record
carries the association to its new place. These operations erase.

`TokenStep.Call` is `[function, logical_arguments, permission_arguments,
result_names]`. It calls a checked free resource step with a
`token_contract`. This contract has `domains` for the dependent telescope
of logical inputs, `needs` entries with `name`, `mode` and `ty`, optional
`results` for the types of pure logical outputs, and a `gives` list of owned
token types. Each token type records the ordinary `carrier` and typed
`location` and `contribution` terms. Needs refer to logical inputs. Each
logical result type can refer to inputs and earlier logical results. Gives
can refer to the full input and output telescope.

An erased free resource step may list `shared_records` as pairs
`[name, permission_type]`. The call supplies one shared record operand
per pair after the primitive token operands. The checker reads the
logical fields from each actual checked record and appends them to the
input telescope in declaration order, after the explicit `domains`.
The callee receives a shared record with those exact indices and fields.
It can share or forward the record and may share its fields. The checker
rejects moving or unpacking it, an exclusive borrow of its fields, and
sharing an owner with an outstanding exclusive field loan.

`TokenStep.CallInstance` has the same arguments and results, with a free
`CallTarget.Function` in place of the name. Its ordinary type arguments
select the checked models and logical trait witnesses in declaration order.
For an erased `CallTarget.Function`, the optional `token_contract.index_inputs`
matches the function's `lparams`. The call target supplies those inputs
through its indices for selecting any declared evidence. For
`CallTarget.Member`, `token_contract.index_inputs` names
the telescope prefix corresponding to the declaration's erased trait or
implementation indices. A call supplies that prefix through the trait
application. Each index must name a live logical binder. The Core checker
uses its typed value directly. The remaining logical arguments are supplied
in the call's typed argument list. An overriding implementation currently
passes its own index binders in order to the trait. Renaming those binders
preserves the contract. The checker instantiates the ordinary carrier and
verifies the token's indices in the caller's kernel context.

`TokenStep.Return` is `[logical_values, token_names]`. It ends the helper
and checks each logical output and the types of the actual owned tokens.
With no logical results, `Ret` can name the owned tokens in signature
order. A call first checks its arguments and modes. Multiple shared
borrows may use one token. A move conflicts with any other use of that
token in the call. The call consumes moved inputs, binds fresh logical
results with the declared types, then binds tokens with indices instantiated
from those results. The call is included in the erased call graph. This
fragment supports by-value, shared and exclusive permission inputs.
Indexed calls in this fragment are erased. Runtime calls use the
separately checked `RuntimeCall` and `RuntimeCallInstance` operations.

A trait declaration may set `resource` to mark the program's `Resource`
interface. The checker requires the single carrier model binder `Self`
and a logical witness family convertible to the dependent layout for
`join`, `valid`, `empty` and their five laws. Implementations still
supply witnesses through ordinary kernel checking. `resource_location`
names the opaque type family used to bind each `Create` result. Both
checkers require a closed `Type -> Type` family with the supported
unbounded private representation, `Nat` or `Int`. A `Create` requires that
family. The carrier is the same checked model as the selected witness uses.

## Retained logical model identity

The optional `generics.permissions` list declares nominal erased
permission heads with a `name`, ordinary `parameters`, logical `indices`,
optional trait `bounds` and a `discard` class. Applications use
`Ty::Apply` and participate in ordinary evidence selection and
associated type normalization. Both checkers substitute the actual type
and index arguments into the declaration's bounds and require matching
evidence, as for other generic applications. The declaration
has no runtime layout, snapshot type or authority to issue a permission.
Neither runtime storage nor ordinary runtime generic instantiation can
materialize this type. An associated type selected through the head may
still normalize to a runtime type with its own layout.

Concrete struct and enum declarations may carry `model_origin`, an object with a source
`name` and `arguments` (closed typed-kernel model terms). Layout specialization
uses it to retain the original constructor and model arguments when assigning a
physical layout name. Generic struct/enum templates cannot override this metadata.
Every argument must check as `Sort 1`, including unused declarations. Omitting
it uses the concrete declaration's own name and no model arguments.

For represented nonrecursive structs, models are checked dependent products of
the actual field models, followed by a nominal marker. Origin metadata never
replaces field types, grants a proof or adds runtime storage. The marker retains
phantom model arguments as well. Nonrecursive enums use a tagged payload sum,
represented by nested Boolean-dependent products, then the same nominal marker.
Each variant's payload retains its actual field models; equal payloads in
different variants remain distinct. The empty enum has an empty model in Type,
without introducing a new kernel primitive. Recursive and indexed models remain
outside this representation. Both the ordinary and generic declaration exporters
preserve this field; the independent comparison decoder rejects unknown fields.

The checker prepares generic struct and enum applications with one shape per
declaration and ordinary type argument list. It keeps each application's
logical arguments on the type. Field and payload checks substitute these terms
for the shape's private binders. Shape binders are checker state and have no
serialized form. Indexed ordinary type arguments, indexed associated
projections and runtime fields dependent on sibling values remain outside
this part of the checker.

For runtime layouts whose field types, payload types and invariants are
independent of the index binders, both build profiles can erase the indices
after checking. Dependent shapes remain distinguishable in Core and still
need runtime lowering.

## Foreign metadata

Function, struct and enum declarations have optional `linkage`: `"Internal"`
(the default), `"C"` (private extern qualification), or
`{"Export":"PublicName"}` (unrestricted public extern publication).
Omitted metadata preserves the meaning of existing files. The Lean writer
omits defaults. Defined C functions are checked against the conservative
entry rule before erasure, even when unused. The checker inspects complete
struct types recursively when they occur in an entry signature. It does
not validate standalone type publication or unused type annotations.

Programs have optional `type_exports`, a list of `["PublicAlias", type]`
pairs with already-resolved targets. These publish typedefs, not new nominal
types or symbols; the targets must already be admitted extern values.
Publication metadata is not part of the core verdict. The backend validates
unused extern representation requests, published alias targets, and foreign
names (nonempty, unique across functions/structs/aliases, and available C
identifiers). Erasure retains type-class flags and whether fields were
removed so that publication cannot silently qualify a logical-field type.

Imported trusted declarations with no body remain distinct from checked
foreign entries: they cannot declare named exports. Core v0 has no C header
imports; ordinary function-pointer values are represented separately.
Source-to-core elaboration must preserve
entry obligations for the core checker and publication metadata for the backend.

## Differences between the two sides

- The Lean model has a binary `seq` and a `skip`. The writer flattens every
  chain of `seq` into one `Block`. An empty block and `Skip` mean the same.
- Both evaluators use unbounded logical naturals. The writer uses `BigNat`
  above 2^64-1; the compiler normalizes both encodings into the same value.
  The separate bounded `linear` procedure still declines oversized coefficients.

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

## Revised core fragment

`Integer` is `[width, signed, canonical_decimal_string]`. The string avoids
JSON number truncation, represents signed minima directly, and can carry
an out-of-range value for the checker to reject. `Nat` as a runtime operand
is retained as legacy u32 notation; logical `Nat` terms remain mathematical.
`SInt`, `Indexed`, `Array`, `Slice`, `FnPtr`, and `ExternFn` extend the types.
`TargetInt` is `[width, signed]`: resolved `usize` or `isize` with a concrete
32- or 64-bit width and distinct ordinary type identity. `TargetInteger`
has the same fields as `Integer`, but inhabits that source type. Neither
constructor adds a runtime tag. Erasure maps it to the corresponding fixed
integer representation after generic identity and applicability checks.

Struct declarations carry `linear` for an explicit enclosing !Discard
obligation, separately from field obligations. `invariants` contains the
propositions of erased proof fields in this model. They are required at
pack and available after unpacking a whole value. Their presence also
prevents foreign-layout admission. Source proof-field elaboration is not
implemented by this metadata.

Functions have `ret_mode` and `lresults`. Programs can have `scopes` pairs
and `statics`. `Hold`, `HoldCall`, `Release`, `Enter`, `Destruct`, and `Let`
are explicit statements. `Elem`/`Range` carry a `Root` (local or static) and
`Ix` (local or literal). `FnAddr`, `Array`, `Len`, and `CallPtr` preserve their
runtime operations. See `syntax.rs` for exact constructor arities.

This is a development format, not a compatibility promise for old checker
binaries. Legacy forms remain readable; revised programs require this
checker. In particular, an older reader must not ignore the new ownership
metadata and claim to have checked the revised program.

## Enum place cases

A `CasePlace` carries an access kind, the scrutinee place and the arms. `Shr`
and `Mut` inspect the tag and bind no payload. `MoveBound` checks the same
tag, then moves the place only in the selected arm if it has bindings. That
arm binds every field in declaration order. An empty binding list leaves
the original place whole, including on a variant with payload. Each
variant occurs exactly once. Ordinary move, hold and ownership checks apply
to each binding arm, including when its result rejoins other paths.

## Target metadata

Source-produced core includes `target` with `pointer_width` (`W32` or `W64`)
and `endian` (`Little` or `Big`). Integer types are already concrete: this
metadata records assumptions, not a request to reinterpret their widths.
Legacy target-independent core fixtures may omit it. Erasure retains it;
C emits target assertions and native emission rejects a different host.

## Typed logical definitions

`logical_definitions` is an optional ordered array of `{name, type, value,
opaqueBody}` records. Every definition has a body and every type and body is
checked before admission. `opaqueBody` defaults to false; true hides a body from
conversion only after it has been checked. These declarations have no runtime
entry. Both compilation profiles preserve them through validation and erase
them before runtime IR.

Their typed terms use the independent kernel format in `PROOF_KERNEL.md`,
with lower-camel tagged record constructors (`sort`, `bound`, `constant`, `app`,
`lam`, `pi`, `letE`, `nat`), de Bruijn binders, concrete universe levels and
natural literals as decimal strings. This is distinct from legacy core `Term`.
An old reader that ignores this field has not validated the program's laws.

## Typed runtime postconditions

A function may contain `typed_postcondition` with optional `models` (an array
of runtime types, empty by default) and `condition` and `proof`, both
using the explicit proof-term schema from `PROOF_KERNEL.md`. The condition is a
closed predicate of the entry parameter models, the final model of each mutable
parameter in declaration order, and the result model. At return the final
models are read from the current parameters. At a direct call the checker
captures the inputs, introduces fresh final models for the mutable actuals,
then assigns the result to its destination. A call with no guarantee also
invalidates the old value of each mutable actual.
The checker derives the exact certificate obligation from the actual body;
the frontend supplies no assumed verification condition. Boolean branch facts
and typed callee guarantees are bound in that obligation with fresh results.
Every typed callee is independently checked in the same program. This fragment
checks the runtime value models. A shared permission in `needs` travels through
the ordinary Core permission channel. The permission checker verifies its
carrier, mode and index independently of the typed proof obligation. Omission retains the existing legacy path. No certificate field has runtime
storage or changes the function-pointer eligibility rule.

An optional `requirement` is a closed predicate of the entry parameter models.
The certificate may assume it at entry. Each direct caller must prove the
predicate at its actual arguments before it can use the result guarantee.
Ordinary functions, free generic functions and trait members can declare this predicate.
The trait signature is checked even without a body or implementation. Calls through
a bound, a default or a selected implementation use that same requirement. It
shares the guarantee's model and evidence arguments, which are instantiated at
the selected call and discharged again before release specialization removes the
generic declarations. Unrelated declarations need no certificate. A function
implementing a typed requirement needs a checked internal body. In a loop, the caller
proves the requirement using values at that invocation, before introducing the result
or guarantee. The body may use a requirement on the original entry values. At a
loop backedge, a call taking a whole local by mutable reference counts as a write
to that local. At a return inside the loop, the certificate must establish the
postcondition using the latest mutable formal values. Scope hooks,
owned and mutable permission contracts, mutable projections and
accessor restoration still need certificates.
Executable entry points cannot require a proof from the host.

Ordinary generic certificates quantify abstract model types. `models` applies
the closed predicate/certificate to the corresponding models and is substituted
with ordinary type arguments during specialization. Each body obligation is
derived independently, including generic calls. Unknown model parameters and
unrepresented concrete model types reject; metadata never supplies an assumed
carrier or proof. Current concrete models are unsigned integers and Boolean.

## Finite integer primitives

`Prim` names `add_u8`, `sub_i64`, `shl_i16`, etc. carry an explicit fixed
width and sign. Supported bases are `add`, `sub`, `mul`, `div`, `mod`, `shl`,
`shr`, `band`, `bor`, `bxor`; suffixes are u/i followed by 8/16/32/64/128.
The tag must agree with the left operand's type (including resolved target
integers). Both operands share that type except shift counts, which are u32.
`eq`, `ne`, `lt` accept all represented integer types, with matching operands.
Legacy unsuffixed arithmetic/bit primitives and `shl32`/`shr32` retain their
u32 signatures; boolean bitwise operations also retain their old names.
Arithmetic is checked at runtime. Core proves nonzero divisors and bounded
counts; signed remainder additionally excludes the minimum/-1 pair.
