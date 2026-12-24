# 17. Generic declarations

[RFC 0007](../design/rfcs/0007-generic-declarations.md) reconciles the
accepted G1-G11 and G7a decisions. Implementation remains tracked in
[core-generics-reconciliation](../issues/core-generics-reconciliation.md).
The owner selected size-change analysis for the conservative termination
criterion. Its implementation must validate the guarantee in Lean; recording
the criterion does not claim an implemented termination proof.

## Abstract checking and instances

r[types.param.copy]
A parameter bounded `T: Copy` accepts only Copy types and permits repeated
by-value uses of its values. Without Copy evidence, a by-value use moves
the value under the ordinary ownership rules; a later use requires
reinitialization. Concrete callers do not add facts to a generic body.
Copy is the compiler-validated class, not a handwritten implementation,
an implicit clone or a runtime test.

r[core.check.generic]
Generic declarations are checked with their parameters abstract, using
only declared bounds and known type equalities. An abstract type exposes
no fields, variants or elements and grants no plain representation.
Its Copy and Discard guarantees follow its declaration or known equality;
no concrete call site supplies additional guarantees to its body.

r[core.check.instance]
A use supplies all the declaration's type and logical arguments in the
core. Substitution must preserve kind, well-formedness, position, class
and trait-bound requirements, including permission ownership and logical
index agreement. The resulting signature or fields are those of the
declaration under that substitution. Erasure does not waive a requirement.

## Implementations and associated types

r[core.check.impl]
The core independently checks every implementation in its declaration
environment, including unused ones. For each trait, receiver and ordinary
trait-argument patterns of distinct implementations must have no common
instance when logical indices are disregarded. Different bounds and
associated outputs do not distinguish overlapping heads. Application of
the unique structural candidate then checks all its bounds and index
constraints under the existing equality and explicit-rewrite rules; a
failed constraint does not select an alternative implementation. Members,
including logical members and laws, have the trait's exact signatures
under substitution and consistent parameter renaming. Defaults are
checked bodies, not assumptions. Each required associated definition and
member is supplied exactly once, except that a checked default may supply
an omitted member. The full implementation head and declared evidence must
determine the substitution needed by its members, results and bounds;
associated outputs are not used to guess implementation parameters.

r[core.ty.assoc]
An associated type is identified by its trait declaration, receiver,
ordinary and logical trait arguments, associated member declaration and
that member's own logical arguments. Write it in core as
`I::N<T, U..; u..; t..>`. A matching implementation determines its type
by substitution. Under an abstract bound it remains abstract unless a
known type equality determines it. Equality obeys the existing logical
rewrite rules; erasing an index or sharing a layout does not establish
it. Distinct applications need not have distinct outputs, but one output
cannot be used to infer which application was intended.

r[gen.assoc.copy]
An abstract associated type is Copy only when its declared bounds or a
known type equality establish Copy. An implementation must satisfy those
bounds. A concrete implementation's choice of a Copy type supplies no
additional guarantee to a body checked with the associated type abstract.

r[gen.member.qualified]
`<S as Family<u32>>::Out` names the associated type of that full trait
application; the same qualifier names a runtime or logical member call.
A short form is admitted only when receiver information, visible
declarations and declared bounds identify one trait application, or one
trait whose arguments the call's arguments find (`mod.method.clash`). The
desired associated result is not used to select it. Qualification
preserves visibility, coherence, bounds and logical-index obligations.

## Recursive dependencies

r[gen.recursion]
A program is rejected if it needs a generic function at a type that nests more
than 128 deep.

An *instance* is a runtime function with a type for each type parameter of the
function and of its implementation. It needs other instances:

- of each function that its body calls, also by an operator, `for` or `?`, and
  of each function whose address it takes;
- of the `drop` of each type of which its body ends a value, and of the types
  of that value's fields;
- where it makes a trait value, of what the value's member tables and type
  record hold (`gen.any.compile`).

Whether that code can run makes no difference. The types are those that the
body gives, with the instance's own types in place of the type parameters and
with each associated type replaced by its definition. Logical arguments are
erased and take no part.

A type without parts, such as `u32`, *nests* 1 deep. Any other type nests one
deeper than the deepest of its type arguments, elements, target, parameters
or result: `Wrap<u32>` and `(u32, bool)` nest 2 deep. A closure's type has as
its type arguments all type parameters in scope where the closure is written,
the types of closure parameters among them.

The program needs an instance of every function, used or not, in which each
type parameter stands for itself as a type that nests 1 deep. It also needs
one of every default method for each implementation that inherits it. In these,
an associated type of a type parameter is another unknown type that nests 1
deep, and so is a type introduced by taking a trait value apart. A call of a
method of an unknown type needs nothing there. What it needs counts where the
type is known.

So a function that leads back to itself at ever larger types is rejected. A
runtime counter that would end the calls makes no difference. Recursion is
allowed where the types stay the same, repeat, or stop growing.

The limit is part of the language: checking, development builds and release
builds reject the same programs. The check reads the bodies of the functions
called, also in other modules and packages, although a call is otherwise
checked against the signature alone (`mod.check`). An implementation may also
give up, with an error, on a program that needs one function with more than a
million different lists of types.

A declared type may not lead back to itself at larger type arguments, whether
it is used or not.

r[core.check.impl.founded]
Bound resolution and associated-type normalization must satisfy a static
structural termination check covering their combined dependencies,
including supertraits, associated bounds and nested projections. It admits
unchanged arguments when a cycle establishes well-founded descent: in
particular resolving `ConvertTo<u32>` for `Wrap<T>` may depend on the same
trait at `T` and unchanged `u32`. A decrease on one edge does not suffice
if a later edge restores it. Direct or mutual self-definition without
progress is rejected. A resolution depth limit is not the acceptance rule.
The check uses size-change analysis: every infinite dependency path must
have a thread with infinitely many strict decreases. Thus `(Wrap<T>, D) -> (T, Wrap<D>)`
is admitted when the complete cycle preserves receiver descent. Unknown
projection sizes provide no relation without a justified bound; reject when
the remaining analysis cannot establish termination.

r[core.check.generic-logic]
Logical trait members, laws, defaults and generic logical helpers obey the
ordinary kernel and logical-totality rules. An implementation's law cannot be assumed already proved to justify a
non-well-founded cycle through dispatch, a default or a helper.
Checked structural/measure recursion retains `logic.fn.total`. Proof
checking follows these dependencies rather than treating a witness
still being checked as an already proved assumption. Finite runtime
instantiation alone does not establish logical totality.

## Compilation

r[elab.generic.identity]
Both generic compilation strategies retain source declaration and ordinary
type identity until checking is complete. Joint abstraction of opaque
indices preserves repeated-index relationships, constants, ties to the
declaration's own logical parameters and the equality evidence under which
the use checked. Generalization cannot turn a conditional equality into an
unconditional fact. Proofs and indices erase; they are not runtime identity
storage. Shared layouts do not merge ordinary types or permissions.

r[elab.dictionary]
Development builds compile generic bodies with dictionaries carrying the
runtime operations and layout information their declared bounds require.
Logical members, laws and contracts are checked before erasure, not trusted
because a dictionary supplies a method. A fully supplied generic function
address must still obey `fn.pointer.from` and the one-pointer representation;
a typed entry adapter may supply fixed dictionary arguments, but a hidden
environment cannot change a function pointer into a closure pair.

r[elab.specialize]
Release builds specialize reachable checked generic declarations at their
arguments, starting from executable/exported entries and function addresses.
Member resolution uses the checked unique implementation and associated
types normalize under its checked definitions. Index abstraction preserves
`elab.generic.identity`; rechecking the result does not authorize dropping
proof obligations or changing contracts. Specialization and development
dictionaries preserve the common meaning and ABI of `gen.compile`.

r[core.check.intrinsic]
A binding to a runtime primitive is explicit declaration metadata validated
against that primitive's authorized signature, contract and trust rule.
Aliases, dictionary entries, specialization, erasure and backends preserve
the validated declaration identity and its type/layout arguments. An
ordinary name such as `alloc` has no intrinsic meaning. Metadata does not
authorize new trusted behavior; explicitly trusted assumptions without
such a binding retain the trust rules applicable to those declarations.
