# 21. Module interfaces (proposed)

This entire chapter is proposed by [RFC 0007](../design/rfcs/0007-module-interfaces.md),
on top of proposed RFC 0006. It is not implemented or accepted. The scoped
exceptions below apply only to explicitly interface-declared modules; ordinary
modules retain their rules. Interface checking, implementation checking and
artifact generation are distinct judgments.

## Declaration and membership

r[iface.declaration]
`interface mod name { items }`, with ordinary module visibility, declares one
child module and its authoritative interface. `impl mod name { items }` completes
that same module, not a second namespace or a trait instance. The target is a
simple name in the same enclosing module. There are no module parameters, module
values, cross-crate providers or qualified-path implementation targets.

r[iface.single]
After configuration selection a module has exactly one interface block and at
most one implementation block. If any obligation remains, its implementation
block is required. Neither block can be additively reopened; the implementation
contains all completions and may contain private helpers. An already complete
interface needs no implementation block.

r[iface.inline]
Interface and module-implementation declarations require inline braces. There
is no semicolon/file-loading form, path attribute, companion filename, fragment
registration or search for providers. The enclosing ordinary module can live
in a file under the existing module rules. An ordinary `mod` declaration cannot
redeclare an interface module.

r[iface.contents]
An interface contains declarations: functions/accessors, logical functions and
lemmas, types, constants/statics, traits, inherent/trait implementation
declarations, imports/reexports and inline child interfaces. A permitted
definition may have its checked body in the interface. Expressions occur only
in their usual declaration positions (types, indices, attributes, contracts,
initializers and permitted bodies); loose statements or startup actions are
not declarations. Existing restrictions on constant and logical expressions
remain. No new trusted or foreign declaration form is introduced.

r[iface.names]
The interface environment contains its own declarations/imports and ordinary
accessible dependencies, never implementation-only bindings. Forward references
have the ordinary scope and cycle restrictions. The implementation inherits
interface bindings and adds private ones; imports and helpers cannot collide
with or change interface binding identities. Corresponding completions are
the sole duplicate-declaration exception. Each contract is resolved in its
declaration environment before checking the matching completion.

r[iface.visibility]
Visibility of a completed declaration comes only from the interface. Its
completion has no visibility modifier, including an explicit private modifier;
repeating even the same modifier is an error. This applies to module members,
inherent members and fields whose visibility is already declared. Trait members
continue to inherit trait visibility. Implementation representation fields and
additional direct module/inherent declarations are private.

r[iface.private]
Additional implementation declarations have ordinary module-and-descendant
privacy. They cannot introduce public/restricted exports or reexports outside
the implementation subtree. Helpers inside a private child module may use
ordinary restricted visibility for access within that subtree; they cannot
launder implementation-only declarations into an interface-visible path.

r[iface.nested]
An exposed child module is declared as an inline child interface, or is a
reexport of an already declared module. Its completion occurs as `impl mod child`
inside the parent's implementation. This is the same logical parent even
though the child interface appeared in the parent's interface block. Each child
has the same uniqueness/completeness rules. Implementation-only child modules
use ordinary `mod` forms and privacy; an unlisted exposed child is an error.

## Definitions and matching

r[iface.signature]
A function completion repeats its full kind, generic parameters and bounds,
receiver/parameter/result types and modes, result binders, `needs` and `gives`.
Matching uses resolved declaration identities, alpha-renaming of bound names,
and ordinary transparent-alias/type normalization in the interface view. Clause
order and dependency order are retained. It does not use implementation-hidden
type/constant equalities, inferred postconditions, arbitrary logical equivalence
or subtyping. Named contract entries retain their interface call-site names;
renaming a local binder cannot change named permission argument selection.

r[iface.fixed]
A body, initializer, type equation or complete nominal declaration written in
the interface is the single fixed definition of that member. Its implementation
must omit it; even an identical duplicate is an error. A body fixed in a
particular declared trait instance is equally final. Trait declaration defaults
are governed separately by iface.defaults.

r[iface.body]
Every supplied body is checked against its interface contract, including
permission flow, linear cleanup and accessor origin/restoration. Extra caller
requirements or missing guarantees are not allowed. Calls use declared contracts
even within the implementation; private helpers and local proofs may establish
additional facts without strengthening the public contract. The implementation
may use its permitted representation equations inside bodies after matching.

## Types, values and associated items

r[iface.type.member]
A module member `type E;`, optionally bounded like an associated type, is a
deferred abstract type slot; `type E = T;` completes it. Slots follow associated
type parameter restrictions (logical parameters allowed, no type parameters)
and the existing Discard requirement, including proposed gen.assoc.discard when
used. Bounds and permission uses constrain the selected type under the ordinary
associated-type rules. A fixed `type E = T;` in the interface is transparent.
Missing definitions, cycles and completions violating bounds are errors.

r[iface.type.abstract]
Outside the defining module and its privileged implementation descendants, a
deferred type slot is an abstract projection identified by its declaring module
and member, with only its interface bounds and equations. Its chosen type is
not exported as an equality and implies no extra classes or instances. Two slots
need not be unequal, even if their paths differ. A slot is not a fresh nominal
ownership anchor: declared bounds select existing checked instances for its
completion; a new impl head cannot target an unresolved slot. A module-owned
instance requires a nominal type, not ownership laundered through a type alias.

r[iface.type.kind]
Every logical function's pure-versus-resource-step classification must follow
from the interface signature and public bounds before completion. A Logical
bound alone does not exclude permissions; Logical + Copy does. If a deferred
slot could change that classification, the signature is rejected in this version
rather than treating the function as pure provisionally. A visibly resource-step
signature remains a resource step regardless of a slot's choice. Completion
must satisfy the declared kind constraints; it cannot turn an exported pure
term into a permission-processing action. Ordinary logical/permission uses and
contract well-formedness still constrain slots as in gen.trait.perm.

r[iface.type.nominal]
`struct S;`, `enum E;` and `union U;` in an interface are opaque sized nominal
runtime declarations, not empty/unit definitions. Each carries its full generic
parameters and class declarations and is completed by exactly one declaration
of the same nominal kind and parameters in the implementation. The identity is
the interface identity; a type alias cannot complete it. Completion fields and
variants are private. Unsized foreign types and opaque nominal logical or
permission declarations are not introduced by these forms.

r[iface.type.concrete]
A nominal type with a body in the interface is already fully defined: field and
variant sets, types, order, visibility, class/derive annotations and model
declarations cannot be changed or extended in the implementation. Private fields
can appear in such a declaration, and ordinary fully declared logical/resource
wrappers can be used without an opaque nominal form.

r[iface.type.classes]
Opaque nominal types have the interface's explicit class/derive profile and
ordinary defaults (move-only and Discard unless declared otherwise). Completions
repeat no class/derive annotations and must satisfy that profile. A non-Copy
field invalidates a promised Copy type. Discard is validated under the ordinary
field and Drop rules: linear fields require an interface-declared checked Drop
instance that consumes them, or the type must instead be declared !Discard;
!Discard and Drop remain incompatible. Hidden representation properties cannot add public Copy, Discard,
derived traits or methods. A requested derive is checked against the completed
representation, not trusted.

r[iface.type.model]
An opaque nominal type's structural ModelOf identity is exposed opaquely, with
no hidden fields, shape conversions or inferred comparison instances available
to ordinary clients. A custom Model instance and any public model equations,
operations or laws must be declared in the interface and checked against the
completion. Interface-fixed semantic definitions cannot be replaced. A deferred
predicate is constrained only by its signature and exported laws, never by an
unstated intended interpretation.

r[iface.constant]
An interface constant may omit its initializer as `const N: T;`; its completion
repeats the type and supplies one ordinary constant expression. Plain-data,
copyability and evaluation restrictions remain, and an initializer with an
overflow or other forbidden operation is rejected. This adds no const function,
permission-valued constant or new constant-evaluation expression.

r[iface.constant.abstract]
A deferred constant is a symbolic constant of its declared type in the outside
interface view, even after completion is known to the compiler. It can be used
in ordinary value, logical and const-index positions, with the usual required
proofs, but its hidden value cannot justify outside type equalities, branch
refinements or proofs. An interface initializer or exported checked lemma can
publish the needed equality. Constant evaluation may instantiate the symbol
for artifacts only after semantic checking against the interface view. Opacity
is transitive: an ordinary constant alias or expression containing a deferred
constant retains symbolic leaves in proofs. The same applies to size_of and
align_of of an opaque type. Unfolding an outside constant exposes that symbolic
expression, never the compiler's completed numeric artifact value. Ordinary
symbolic reasoning and branch-local facts from an explicit runtime comparison
remain allowed; using the hidden value to skip semantic checking of a branch
is not allowed.

r[iface.associated]
Traits may declare plain-data associated constants `const N: T;` as well as
associated types and methods. Associated constants have no parameters in this
version, inherit trait visibility, and do not select instances. They have no
trait-level default initializer in this version. A concrete instance declared
in a module interface lists its associated items: a fixed type equation or
constant initializer is public; an omitted definition is supplied by that
instance's completion and is abstract outside the module. All values satisfy
their declared types/bounds and constant rules. Required items of a trait with
no declared concrete instance remain obligations of future trait implementers,
not of the enclosing module. Qualified access uses the selected ordinary trait
instance; no reverse instance search is added.

r[iface.associated.lookup]
`T::N` reads an associated constant only when ordinary visible instance/bound
lookup supplies one unambiguous member. `<T as Trait<Args>>::N` explicitly names
the trait application; it still requires its instance or generic bound and the
member's visibility. Neither spelling searches from an expected constant value
or associated output. Multiple same-named associated constants in distinct
traits may coexist; ambiguous short access is rejected rather than selecting
by source order. In a generic body the result is symbolic unless its public
constraints establish its value.

r[iface.defaults]
A body in a trait declaration remains an overridable default under
gen.trait.default.override, not a fixed definition of a concrete instance.
A concrete instance in the interface accounts for every method: a declaration reserves
an override completion, a body fixes that override, and omission selects an
available trait default. An omitted required method is an incomplete instance
declaration. The implementation cannot replace a selected default unless the
interface reserved an override. All overrides repeat and satisfy the inherited
trait signature/contract; associated type defaults are not added.

## Instances, checking and compilation

r[iface.instance]
Every trait instance for an interface nominal type and every externally usable
inherent member of it must be declared by its owning module interface. The
owning implementation may add private inherent helpers under iface.private.
No descendant or other module can add an unlisted instance or inherent member
in the defining crate, and no implementation may add an unlisted trait instance. Each declared instance's head, bounds and associated declarations are
fixed; its completion resides in the owning module implementation. This closes
the owning crate's extension surface without granting private/scoped instances.
A lawful downstream impl of a downstream-owned trait remains subject to ordinary
orphan/coherence rules and is part of that downstream module's interface.

r[iface.instance.private]
An implementation-only helper type may have ordinary trait instances when the
type is wholly private, is not the completion of an interface nominal type,
and is not exposed through a public type equation or instance head. Their
coherence remains global, not lexical. Instances involving externally nameable
types, including imported types with an interface-owned trait, require an
interface declaration. An abstract slot's promised bounds may use checked
instances of a hidden helper without exposing its representation or extra
instances; this does not clone an instance or grant nominal ownership.

r[iface.coherence]
An interface-declared instance and its completion occupy one declaration-index
entry, not two. The head, bounds and public associated equations are indexed
before bodies. Global ownership and overlap checks still apply to all instances,
including private helper instances and all representation equalities required
for checking the completed crate. Sealing cannot hide a duplicate, create a new
orphan anchor, permit specialization or use associated outputs to select an impl.

r[iface.privacy]
Ordinary descendant privacy remains: implementation descendants may access
ancestor-private representations, helpers and hidden type/constant equations,
recording those implementation dependencies. Their own exposed interfaces may
not leak inaccessible names or equalities. Interface text is always checked in
the interface environment, not with privileged implementation knowledge. Logical
unfolding remains limited to the defining module, not descendants merely allowed
to name its private declarations.

r[iface.cfg]
Whole-declaration cfg is applied before interface matching and completeness.
Each active implementation must have an active matching interface; duplicates,
missing obligations and mismatches are checked in the selected program. Module
functions inside impl mod are module declarations, not trait impl members;
existing restrictions on member/field/inline cfg remain. Inactive inline text
still parses. No proof of equivalence of cfg predicates across all selections
is required; each checked artifact records its exact configuration.

r[iface.complete]
A complete checked crate discharges every active deferred module and concrete
instance obligation, even if unused. Only explicitly admitted foreign/trusted
declarations use existing exemptions; a semicolon adds no trust. Provisional
client checking may record unresolved interface obligations, but cannot produce
a complete checked artifact until their definitions and relevant coherence
checks succeed. An unimplemented trait requirement without a concrete instance
is not a missing module definition.

r[iface.logic]
Deferred logical definitions and lemmas must pass ordinary proof and termination
checking. A signature is not an admitted axiom; proofs may not close a dependency
cycle through unfinished lemmas or their own signature. Ordinary allowed runtime
recursion is unchanged. Interface-fixed logical bodies retain normal unfolding
opacity, and proofs which unfold a definition record it as a dependency.

r[iface.storage]
An interface may declare `static N: T;` or `static mut N: T;` with its normal
visibility and mutability; the implementation supplies exactly one initializer
with the same type/mutability. Initializers remain constant expressions and
static class, access and authority rules remain. No module startup code or new
ambient permission is introduced. An initializer already in the interface is
fixed and cannot be repeated.

r[iface.layout]
Outside type/proof checking uses only the interface view. By-value codegen,
layouts, constant instantiation and ABI generation require checked completion
metadata or an already validated artifact; symbolic type checking alone does
not suffice. Representation/layout changes invalidate codegen dependencies,
unfolded definitions invalidate proof dependencies, and specialization/inlining
record body dependencies. Artifact keys include configuration, completed layout,
selected instances and relevant hidden constant/type values; unchanged interface
text is not sufficient evidence for reusing such artifacts. No stable ABI or
public by-value C layout is inferred from an opaque declaration.
