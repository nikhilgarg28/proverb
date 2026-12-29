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
an omitted member and `gen.trait.omission` allows an impossible method
to have no implementation. No evidence for that method is introduced.
The full implementation head and declared evidence must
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

An *instance* is a runtime function with a type for each type parameter and a
number for each const parameter that its body may use: its own, those of its
implementation, and `Self` in a default method. A closure is a function of its
own here. The parameters that its body may use are those of the function it is
written in, the types of that function's closure parameters among them, and
those of the method that it implements. An instance needs other instances:

- of each function that its body calls, also by an operator, `for` or `?`, and
  of each function whose address it takes;
- of `drop` for each type that implements `Drop`, among the types of the values
  that its body ends and of all that such values can hold;
- where it makes a trait value, or calls a method with type parameters of its
  own through one, of all functions that the member tables and type records it
  passes hold or lead to (`gen.any.compile`).

Whether that code can run, and whether a value is there, makes no difference.
The types are those that the body gives, with the instance's own types in place
of the type parameters and with each associated type replaced by its
definition. Logical arguments are erased and take no part.

A type with parts *nests* one deeper than the deepest of them: its type
arguments, its elements, what it points to, or its parameters and result. The
parts of a trait-value type include the types that its bounds name. The type
arguments of a closure's type are the type parameters that its body may use.
Any other type nests 1 deep. So `u32`, `()` and a struct without type
parameters nest 1 deep, and `Wrap<u32>` and `(u32, bool)` nest 2 deep. The
limit also holds for the types whose member tables and type records an instance
passes.

The program needs an instance of every function, used or not, in which each
type parameter stands for an *unknown type* of its own and each const parameter
for an unknown number. It also needs one of every default method for each
implementation that inherits it, if the implementation meets the method's own
bounds whatever its type parameters are. Unknown types nest 1 deep. There are
three more kinds:

- An associated type that has no definition here, such as one of an unknown
  type, unless a bound says which type it is. All of these count as the same
  unknown type.
- A type that is introduced by taking a trait value apart. One place in the
  source introduces the same unknown type in every instance.
- A type parameter of a method in a trait value's member table, which holds one
  body for all of them.

A method call needs nothing if only a bound says that there is an
implementation, and ending a value of an unknown type needs nothing. What they
need counts where the type is known.

So a function that leads back to itself at ever larger types is rejected. A
runtime counter that would end the calls makes no difference. Recursion is
allowed where the types stay the same, repeat, or stop growing.

A const argument or an array length that is computed from a const parameter, as
in `up<{ N + 1 }>`, is rejected, because its numbers could grow without end.

The limit is part of the language: checking, development builds and release
builds reject the same programs. The check reads the bodies of the functions
called, also in other modules and packages, although a call is otherwise
checked against the signature alone (`mod.check`). An implementation may also
give up, with an error, on a program that needs one function with more than a
million different lists of types and numbers.

A declared type may not lead back to itself, through the types written in its
fields, at ever larger type arguments, as
`struct Grow<T> { next: Ptr<Grow<(T, T)>> }` does. Types that are type
arguments or parts of a function type count too, and an associated type counts
as larger than its arguments. This is checked on the declarations alone,
whether the type is used or not, and without a limit.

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
