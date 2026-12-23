# What type checking does

This is a description of `proverb-types`. It checks the runtime code of
each function body: what type each expression has, and whether each value
is used as its type and its mode allow. Logical code, ownership and
contracts are later stages'. The accepted choices are recorded in
[issues/type-checking-choices.md](../../../issues/type-checking-choices.md);
this document distinguishes implemented checks from later-stage gaps.

When an expression must produce a concrete runtime value, the type checker
rejects a proof expression at that position. For example, a function returning
`u32` cannot return the equality proof from `unfold!(step(1))`. The check also
applies to proposed `assume!` sites inside trusted bodies. The logical checker
determines the precise proposition in proof contexts.

Signature checks include associated permission types in unconditional
`needs` and `gives` entries (`fn.contract.fungible`). The declaring
interface must imply `std::perm::Fungible` for that projection. The check
uses resolved bounds, including supertraits, and shares the answer across
uses of the member during one check. It runs even for a method without
a body. Conditional entries and types missing from the signature still
need representation.

The private trait query checks a direct `Logical` requirement on `Self`
when every candidate's receiver is logical by its type structure. This
includes `()`, used for `Iterator::Needs` by ranges. The query keeps
the associated bound and checks each implementation. Receivers requiring
additional evidence, such as an abstract type parameter, remain unsupported
in this query. Witness bodies are checked during elaboration.

## Input and output

The input is what name resolution made. The output is a list of errors
for each file, and, with `proverb check --types`, the type found for each
local.

`cargo xtask lean-compare types` compares this stage with a second
implementation, written in Lean from the specification and the choices
below (`lean/Reference/Types.lean` and `Check.lean`,
`design/lean-references.md`). It reads the compiler's resolution of the
same trees, and the two are compared on each function's signature, the
type of each expression and each local of a body, and the errors of the
codes the reference covers. Bodies with logical code in them are not
compared yet, and are counted. CI runs it.

Signatures are read first, once: the fields and variants of each struct,
enum and union, the type of each constant and static, the parameters,
modes and result of each function, and each `impl` block. Then each body
is checked against the signatures alone, never against another body
(`mod.check`). Bodies do not depend on each other, so they are checked in
parallel, and so are the files whose signatures are read.

A resident session keeps one decoded portable signature shard per
file after its first successful decode. A subsequent hit requires the
same file identity and signature inputs, the same answers to its
recorded queries, and the same current number for every file and item
in the portable name table. Number changes take the ordinary remapping
path. No older revision's identity index is retained. Class arguments
are checked again after copying the decoded shard. File merging and
all checks across declarations run on every request.

The item-to-function index belongs to the merged signatures. File
workers collect functions in declaration order. Once their numbers
are final, the merger looks up the item at each declaration node
in the current revision. This covers foreign and top-level functions.
Methods and block locals keep their own lookup rules. The standard
library prefix shares its identity table with its merged signatures.

A signature containing `unfold!` has a separate visibility check
(`logic.unfold.privacy`). Workers report the selected openings in signatures
and direct references to restricted fields and helpers in logic bodies.
The ordered collector checks one layer of these references against the
audience of the signature and its receiver. A replayed opening refers to
the current definition by identity, so a change in that definition can
invalidate the signature even when the caller's types are reused.

A `TypesPrefix` freezes the function and implementation tables after the
standard library's signatures and reports are complete. Each target appends
its own rows to the same immutable prefix. The ordinary signature passes
mutate only the appended rows. Folding a module spec can renumber
implementations and may detach the table. Numbered reads still record
the same dependencies. Serialization writes one sequence in declaration
order, independent of how it was assembled. The shared collection lives
in `proverb-layered`, so typing can use it independently of Core.

With a checked standard library, `check_for_export` checks and exports
client declarations together. An implementation checks and exports its
associated type values together. Each method has its own job. An aggregate
checks its fields before exporting their logical evidence. Statics, traits,
propositions and opaque permissions can proceed from sealed signatures.
`ExportRequests::check` lets a consumer receive each provisional tree. The
`indexed` callback sees the revision's declaration identities before
dispatch. A consumer can request a declaration by its RFC 0056 identity
and pass the same `proverb_work::Requests` to elaboration and Core
checking. The elaborator carries source identities in `FnOrigins` for
the mapping required by `BodySchedule`. A request raises
the priority of an existing job. Dropping the last ticket at that priority
withdraws the hint. Jobs already dispatched run to completion.

With a source cache, a pull uses the existing identity and replay indices
to locate the declaration. Portable replay, dependency queries and pulls
share one lazily built location table per declaration kind within the
typing pass. An ambiguous location cannot supply a cached reference.
A binary search of the sorted export jobs finds
its pending slot, even when the prefix or a filter excluded earlier jobs.
The scheduler checks the slot's identity before dispatch. Without a source
cache the scheduler searches pending jobs on demand.

A nested function or implementation can share its written name with
another declaration. Its exported path includes the full 32-byte identity
as hexadecimal. This path is used for linking and cache keys. A module
declaration keeps its path across moves between files when its head is
unique in the module.

After priority selection, the dispatcher can fill a publication slot
directly from a live export. This requires an unchanged numbered
namespace, matching declaration content and a valid read set. A hit
still delivers the provisional tree and all summaries for diagnostics.
A miss goes to the worker, as do portable decoding, storage access and
differential checking. Hits count against the same speculation limit as
worker results. The reducer can drain a full window of hits without
waiting for a worker message.

The namespace already covers each client file's selected tree shape,
spans, resolved bindings and trait imports. For the same declaration
identity at the same file and node, an exact comparison of the source
range covers the remaining input to its portable content fingerprint.
The live export holds the candidate that produced it. Before sharing
the tree the dispatcher validates that candidate's archive and every
recorded dependency against the current target. A miss takes the full
portable path. Differential checking recomputes the content fingerprint
and checks it against the candidate as well as comparing the trees.

Callbacks can enqueue more work. Waiting for that work inside a callback
could block the only worker. The ordered collector still checks the whole
target and reports errors in source order. The collector publishes trees in
batch order and clears the entire export on a typing error, including one
found after dispatch. A provisional tree carries no proof of acceptance.
Workers can prepare cached elaboration products. The reducer still validates
the declaration environment and term store before accepting them. Only
Core can admit the result.

Direct export releases each function's expression types, local maps and
implementation evidence once the worker has built its tree. The tree
itself retains the evidence for elaboration. Struct fields and associated
type values also release their temporary maps before delivery. Call sites and selected
callees still feed the checks for unused imports and calls to foreign
functions without a trust reason. Clients that need the original maps
can request a batch check with locals.

Block-local function signatures use the declaration index produced during
name resolution. Finding those declarations requires no additional walk of
function bodies in this stage.

For a direct call with unit entries in `needs`, a positional `#` list
must supply every entry. A written unit argument is checked like an
ordinary argument of type `()` in the declared borrow mode. A named
unit entry also introduces a local of type `()` in the callee. For an
omitted unit borrow, elaboration creates a distinct initialized place
that lasts through the call. A sparse named list can supply any subset
when all the function's `needs` entries are unit. Core checks the call
before the backends omit the zero-sized arguments from the ABI. An
omitted unit borrow can coexist with a typed proof requirement on a
direct runtime call. Explicit lists mixing unit and proof arguments,
and unit entries in erased permission-step-call signatures, still need support.

## Types

| Type | Written |
|---|---|
| the primitive types | `i8` .. `isize`, `u8` .. `usize`, `f32`, `f64`, `bool`, `char`, `str` |
| tuples, arrays, slices | `(A, B)`, `[T; 4]`, `[T]` |
| a struct, enum or union of the program | with its generic arguments |
| `Option`, `Result`, `Ptr` | the standard types with known variants |
| a generic parameter | of the function or its `impl` |

Anything else is a type this stage does not know: the standard types that
have no declaration yet (`Vec`, `Box`, the text types), logical types,
proofs and permissions, function pointers and closures. Such a type agrees
with every type, and nothing done with a value of it is checked here. A
type that could not be found, because an error was reported, agrees with
every type too, so that one mistake is reported once.

Inside a body, types are inferred: what an expression is expected to be
is passed down, and what it is found to be is unified with that. A number
without a suffix has the type its uses in the body give it, and is an
`i32` or an `f64` if nothing fixes one (`types.primitive`). A number
written directly under `as` takes the type it is converted to, as in Rust.

A range loop binds an integer of the type of its ends. An owned iterator
binds its declared `Iterator::Item`. An owned collection binds the item of
`Consume::IntoIter`. The checker selects the standard traits by declaration
identity and checks the bounds of the selected implementation. A missing
protocol on a represented head gives P0225. Borrowed heads and unsupported
generic queries still produce an unknown item type.

## What is checked

| Rule | Code |
|---|---|
| an expression has the type its place requires | P0200 |
| a call has an argument for each parameter; a variant, a value for each it holds; a type, its generic arguments | P0201 |
| an argument is written with its parameter's mode; an accessor's result is borrowed as it returns it (`values.modes.call-site`) | P0202 |
| a field or method exists on the type | P0203 |
| a field or method is used where its visibility reaches (`mod.vis.fields`) | P0204 |
| a struct is built with every declared field once, including logical fields; a struct pattern names every field or ends with `..` | P0205 |
| an operator is defined on its operands' type; a shift amount is a `u32` (`ops.int.bits`, `ops.int.convert`) | P0206, P0200 |
| an integer literal is a value of its type (`types.primitive`) | P0207 |
| a name used as a value is a value, and one used as a type is a type | P0209 |
| a place is assigned or borrowed by `&mut` only through `mut` or `&mut` (`values.local`) | P0210 |
| a borrow is not used as a value (`values.second-class`) | P0211 |
| `break` and `continue` are inside a loop; only `loop` has a value (`ops.loop`) | P0212 |
| runtime code has no operator of the logic (`logic.eq`) | P0213 |
| a `match` has an arm for every value | P0214 |
| every part of a `Copy` type is `Copy` (`types.class.copy`) | P0215 |
| a type with a linear part declares `!Discard` or implements `Drop`, not both (`types.class.discard.fields`) | P0216 |
| no type contains `&` or `&mut` (`values.modes.syntax`) | P0217 |
| no type alias is defined in terms of itself | P0218 |
| duplicate ordinary own methods and ambiguous short method calls (`mod.method.clash`); distinct trait applications retain identity | P0219 |
| only a place is assigned, borrowed, or named by `let x = &..` (`values.place`) | P0220 |
| a represented closed associated-definition cycle fails size-change validation (`core.check.impl.founded`) | P0236 |

A function whose declaration has a syntax error in it is not checked: its
tree may be the parser's guess.

## Structural implementation overlap

P0235 checks unused as well as used implementation declarations, from
original resolved trait/type identities (aliases preserve them). It unifies
the receiver and ordinary trait arguments with variables scoped separately
per implementation, retaining repeated parameters and an occurs check.
Logical positions in declared user types and traits are omitted. Bounds and
associated outputs do not distinguish heads. Nominal receiver roots index
candidates once per declaration environment; generic roots compare against
all candidates of their trait. There is no per-call scan or runtime check.

The independent Lean frontend extracts heads from the resolved trees and
uses the substitution-based `Proverb.GenericHead` reference. Rust instead
uses a variable-binding environment. The comparison includes P0235 at both
target widths and reports unsupported head constructs explicitly. Neither
comparison nor these executable definitions are a proof of preservation.

Supported head structure includes user nominal types, primitive types,
tuples, fixed-length arrays, slices and parameters. Associated projections,
permission/function-pointer types, all const-generic argument positions and undeclared
standard types are not covered. Core declarations independently check coherence,
instance applicability, classes and exact member contracts after elaboration.
Frontend exact-signature diagnostics and indexed applicability are still incomplete.

Known receiver shapes filter incompatible dot-method candidates. Abstract
receivers use declared trait evidence, concrete calls expose the trait's public
signature, and defaults retain their checked declaration. Qualified calls and
associated paths preserve the full ordinary trait application. Short paths use
one unambiguous declared application. Concrete parameter-free nominal and
primitive receivers also search indexed implementation heads in the current
module, before signatures are read, preserving imported and transparent alias
identities. The desired output never chooses between traits. Parameterized,
indexed and cross-module concrete short lookup remain incomplete; potentially
matching unsupported heads are not dropped to select another candidate.

Concrete associated outputs normalize through a validated private query model.
It retains source primitive identity, includes every implementation candidate
in the relevant component, and checks coherence, termination and declaration
requirements before querying. Conditional `Wrap<T>` implementations can reduce
to `T` while retaining their prerequisites. Expressions normalize before field,
index and operator checking as well as unification. Successful queries are
cached per body after inference variables are resolved. Unrepresented metadata
(such as logical indices or `where` predicates) cannot be silently omitted to
make a query succeed. Unsupported components still require later elaboration
diagnostics; failed normalization alone is not an applicability diagnostic.

Before bodies are checked, declaration fragments are extracted once and
unsupported metadata propagates to dependent queries. Coherent represented
components undergo size-change validation. For a rejected component, a separate
diagnostic graph identifies closed associated-definition cycles, including
projections in receivers or arguments that reduce to a closed application.
P0236 names one cycle per strongly connected component, anchored on its first
cyclic definition; an earlier acyclic implementation is not blamed. Dependent
body mismatches are suppressed throughout the invalid trait component, which
can also suppress independent errors on its acyclic outputs. Generic or
class-only cycle provenance is not yet represented by this diagnostic graph.
Some finite nested projections also exceed the core size-change analysis's
current precision; absence of a concrete cycle diagnostic does not establish
their admissibility. The graph does not replace core size-change validation.

Generic calls retain obligations until inference and numeric defaulting finish.
P0225 checks ordinary argument well-formedness, declared Copy/Discard classes,
and instantiated trait bounds, with or without retained body metadata. A missing
requirement is diagnosed only after the complete query component validates.
Logical indices, `where` predicates and custom Drop evidence remain explicitly
unrepresented; they require later elaboration diagnostics. Associated arguments
of declared bounds can normalize without changing the provenance of that evidence
or exposing the output of an abstract declared trait application.

The member check reports missing associated types and required methods at
the implementation header (P0225), with labels on their declarations. It
runs even for unused implementations. Explicitly elided item lists in
examples leave completeness to later checks. A default in the trait
satisfies this presence check. Lowering default associated types is
still incomplete.

The Lean frontend independently reads CST metadata into its query model. Its
comparisons remain differential tests, not a source-to-core preservation proof.

## Not checked yet

- Complete generic applicability, logical-index agreement and source
  implementation-signature diagnostics. Deferred generic conversions
  (`truncate`, `try_from`, `narrow`) still have no checked call machinery.
- Whether a trait's methods are callable where the call is
  (`mod.method.outside`): a method of a trait implemented in another
  module is called as if it were imported.
- Bodies of closures, `logic fn`s, and bodies elided as
  `{ .. }`; contracts, proofs and every other piece of logical code.
- Whether a generic parameter's bounds give the operators and methods
  used on it: on a value of a generic type, bound-dependent operations remain incomplete; direct abstract field access is rejected.
- Exhaustiveness below the top level of a pattern.
- Full agreement between a trait and its implementation, including logical contracts.

## Messages

A mismatch names both types, and points at what made the expected one
expected: the parameter, the field, the annotation, the result, the first
branch or arm, the first `break`, the other operand. Where a declaration
is in another file, its line is shown. Between integer types the message
says whether `as` can abort, and a literal's suffix is offered to be
changed. A wrong mode at a call offers the mode of the parameter. A local
that cannot be changed through says how to make it changeable, by what
declared it: a `let`, a parameter, `self`, an alias, a `match` on a
borrow.

## Accepted type and numeric checks

Runtime equality and ordering check components for tuples of up to 12
items, arrays and slices. Option/Result comparisons require their
components' comparison support even for None or a payloadless variant.
The library has explicit conditional implementations. User aggregates
require implementations of the resolved standard comparison trait. A
local declaration with the same name does not count. Source checking
admits boolean and same-type pointer ordering. Pointer address semantics
are outside this availability check.

For an abstract type parameter, logical `==` and `!=` require comparison
evidence even on an explicit `ModelOf<T>` or inside a chain. A standard
`PartialEq` bound supplies that evidence, including through a supertrait.
The check follows tuple and standard aggregate components, including
the payload of an empty variant. Tuple models have equivalence only
through arity 12. `===` and `!==` need no bound or arity limit.
This checks availability only. Elaboration still has to distinguish the relation from sameness on nonprimitive models.

Every struct-literal field is explicit, including logical values, proofs
and permissions. This stage checks presence, duplicates and visibility;
proof-hole solving and lawful permission transfer remain later-stage work.
Non-tail block statements without a semicolon must have unit type; a
semicolon does not establish that a linear value may be discarded.

Integer literals and cast diagnostics use `Checked.sigs.target`, including
32/64-bit size-type bounds. Source size types stay nominally distinct from
fixed-width types. Elaboration resolves them before core validation, and
core/erased artifacts retain target assumptions. Integer casts retain the
existing baseline; char-to-u32 is the one extra admitted pair. Unsigned
negation rejects even negative zero after inference settles.

Concrete integer instance and declared associated calls use the selected library declarations,
including argument modes/counts/types, visibility and result types. Removed
saturating shifts report P0203. Unknown/inference-variable receivers and
general generic conversion calls retain the unsupported boundary. Universal
place methods (`lend`, `lend_mut`) and static acquisition/release also
remain unchecked when no concrete declaration exists. These
must not be described as complete integer method elaboration.

The independent Lean comparison runs separately at both target widths and
includes P0205/P0207. It reports omitted constant/static initializer checks,
logical type-index identity, generic comparison bounds and conversion calls.
A body-only omission retains signature comparison; an explicitly unsupported
signature has its own reported skip flag. Agreement is regression evidence,
not proof of source-to-core preservation.

## Constants and immutable statics

Chapter 13 checks initializers even for unused declarations. An integer,
boolean or character literal can initialize an immutable scalar static,
including via a chain of literal constants. Constants become typed literals
at their uses. A static gets its own typed declaration. A read or borrow
keeps the canonical path of the place. Initializer evaluation cannot
follow an alias into static storage. Computed initializers, aggregates
and mutable storage are outside this export path.

## Defined extern traits

`foreign` checks the conservative rule from `trust.abi`: every defined
extern, including private and unused callbacks, uses admitted by-value
inputs and results, with no generic or logical inputs, nonempty needs or
permission outputs. A by-value receiver is checked like any other input.
Unit may be a void result; pure gives propositions remain checked by later
stages. Extern type declarations are checked even when unused, recursively
from their complete fields. Arithmetic scalars qualify intrinsically;
nonempty Copy/Discard structs require explicit qualification. Enums, unions,
logical types and unadmitted representations produce P0222. Transparent
aliases retain their target's qualification. No runtime checks are inserted.
Nominal eligibility is computed once before parallel body checking; extern
alias targets are resolved once and retained for elaboration/publication.
The Lean type-checking reference compares P0221 and P0222 as well.


## Accepted name-binding integration

Type uses consume the resolver's namespace-specific declaration identities;
imports do not reconstruct them from aliases. Ordinary methods retain file
visibility by default. Trait implementations inherit the trait's
visibility and its defining file/module/package, independently of the file
containing the implementation. The independent Lean reference checks field,
constructor-pattern and method privacy as P0204.

Noncapturing block-local function signatures are collected before bodies,
keyed by declaration token rather than spelling, and passed to elaboration.
A call of a known scalar value is rejected as P0209 without retrying an
outer function. General closure, function-pointer and logical checking
retains the unsupported boundaries described above.

Short `T::member` and abstract `Self::member` calls use the same declared-bound
candidates as dot calls. Member-owned type arguments remain explicit; arguments
on an already-bound receiver are rejected. Duplicate identical bounds count
once; argument and expected-result types never break a trait-application tie.


Typed logical elaboration queries the same validated source declaration and
scope engine for Copy/Discard evidence. An evidence-only generic call still
checks its declared class bounds; omitting a runtime carrier does not waive
Discard. Logical body typing remains in typed elaboration and core admission,
not in this crate's runtime-body checker or its Lean frontend comparison.

Chapter 13 typed export preserves the distinction between checked class
attributes, the default structural Model, and requests for a generated
trait implementation. Until expansion and checking of generated impls
are available, the latter stop export at the derive with P0900. The
resolver's identity determines which case applies, including for aliases.
This stop gives no verdict on whether the fields implement the trait.
