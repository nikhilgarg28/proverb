# 13. The core calculus

The surface language of chapters 2 to 11 is defined by elaboration
(chapter 14) into the core calculus of this chapter. The core has no
implicit behaviour: every move, copy, drop, proof, permission, hold,
opening and closing of a place is written out. Soundness is stated for the core.

## Design of the core

r[core.shape]
The core is a first-order, block-structured language over a store of
places, in which every logical value is an explicit term.

- **Runtime data lives in places.** A local is a place; fields and elements
  are sub-places. Mutation is assignment to a place.
- **Logical values are immutable.** Proofs, permissions and snapshots are
  bound once and never assigned.
- **Terms and permission steps are separate.** A pure logical value is a term
  of the logic, checked by the kernel. A permission is never produced by a
  term: it changes hands only in a permission step, which the core checks as
  a transition of the ownership context.
- **The checker runs a symbolic store.** For each place it tracks a logical
  term describing the place's current content. A write replaces the term.
  This is what "version" means in the surface language.
- **Control flow that merges goes through join points.** A join point and a
  loop head declare logical parameters. A fact that survives a merge or an
  iteration is one of those parameters.
- **Borrows are holds.** A place is borrowed for longer than one call only
  by a hold, which begins at `hold` and ends at `release`. Aliases,
  accessor calls and scopes are holds. There are no references in the
  core.

## Syntax

r[core.syntax.types]

```
T ::= int(w, sign, size) | bool | char | float(w)   primitive; w is a concrete supported bit width
    | Ptr T                                   non-null pointer
    | static T                                the address of a value of type T in the program's data
    | [T; n]                                  array; n a literal or const parameter
    | [T] | str                               slice, text: unsized (core.ctx.unsized)
    | (T, ..)                                 tuple
    | S<T..; t..>                             struct, enum or union applied to types and logical indices
    | fn(M T, ..) -> T                        a function pointer
    | extern fn(T, ..) -> T                   a pointer to a function with the C ABI
    | I::N<T, U..; u..; t..>                  full associated type application (core.ty.assoc)
    | !                                       empty
    | a                                       type parameter
    | Any<|S: I + .., a: A, ..| T>           a trait value type (core.any.type)
    | A                                       a logical type (in a field or parameter position)

A ::= Int | Prop | @P | Snap T | K<T..>(t..)  | ..     the logic's types; K ranges over permission types
    | held T                                  an entry of a type not yet known (core.entry.held)
    | N<T..>(t..)                             a logical type declared in D, opaque ones included

M ::= val | & | &mut                          modes
```

`usize` and `isize` reach the core with the selected target's concrete
width. The core and its proofs do not defer a `size` width to a backend.
Source declaration/instance identities are retained wherever needed
independently of shared numeric representation: `int(w, sign, size)` marks
whether it is `usize`/`isize`, so `isize` and `i64` on a 64-bit target are
distinct types (each may have its own implementation of a trait) with one
layout and the same operations. An integer constant carries the same mark. `char` is a Unicode scalar
value whose snapshot is that value, a `Nat`, with the proof that it is at
most `0x10FFFF` and either at most `0xD7FF` or at least `0xE000`.
A character constant carries a decided proof of both conditions. Its model is the value,
the snapshot's first part. `Lifetime`, `Asset` and `Addr` are logical types
declared in `D` like any other.

`static T` is the `Static<T>` of [chapter 52](52-proposed-static-data.md). `T` may also be `[U]`
or `str`, and the value is then the address with the length. `Snap (static T)` is `Snap T`, so the
logic has the value and nothing of its address. What tells a handle in memory from its value is the
exact type in the record of its cell ([mach.type](166-proposed-exact-types.md)). The layout of a
`static T` is in [mach.value.size](82-proposed-machine-model.md).

r[core.level]
`D` marks each type parameter and each associated type that takes types of any
level. The variables of the logic that a marked one brings
([core.check.trait](13-core.md)), its snapshot type and its model type, are each
of a sort `Type p` with a level parameter `p` of its own. Those of an unmarked
one are of `Type 0`. A declaration's level parameters are those of its type
parameters, and of the associated types that its bounds bring, in that order; an
associated type that a bound fixes brings none. The logical types, interfaces,
witnesses and definitions that Core makes from a declaration, and the context in
which a body is checked, take them as parameters. A use of the declaration puts in
the levels of the types it is used at. The mark of a type parameter of a trait's
member, or of a hidden type of a trait value, is an error. No other mark is an error
by itself. A wrong one on a declaration whose body is checked makes a check of
[core.level.check](13-core.md) or of the kernel fail. On a trusted
declaration it is part of what is trusted.

r[core.level.check]
Wherever Core puts types in for type parameters or associated types (a call, the
address of a function, a type's arguments, evidence, an implementation's
associated types, the types that a trait value hides), the snapshot type and the
model type of each type put in for an unmarked one are of `Type 0` under the
context of the use, and those put in for a marked one are of `Type l` for some
level `l`. A proof type counts as one of `Type 0`.

r[core.kernel.level]
A definition, an inductive type and the constructors, projections and recursors
of one take a fixed number of level parameters. A constant is used with that many
levels. A level is a number, a level parameter of the declaration being checked,
a level plus one, or the larger of two. The parameters of a declaration stand for
`Type 0` and what is above it, never for `Prop`, and `Prop` is not put in for one.
Two levels are equal when they have the same value for all values of the
parameters; there is no other way from a type of one level to one of another. The
type of a constant, and what it unfolds to, are its declaration's with the levels put
in. A field of an inductive type, other than a proposition, has at most the type's
level for all values of the parameters. The types of one declaration have one level.
A declaration is admitted once, with its parameters open. The recursor of a type
that is no proposition takes the level of its result as one parameter more. For that
one, and for the levels of the kernel's built-in constants, `Prop` may be put in,
as today. `funext` takes one level for the argument's type and one for the result's.

r[core.syntax.terms]
Logical terms `t`, propositions `P` and proof terms are those of the logic
(chapter 5). The core does not define them; it uses one judgement from the
kernel, `L |- t : A`, where `L` is a logical context. A term never has a
permission type and never mentions a permission variable, except to read
its snapshot. Definitions, inductive types, recursors and the polymorphic
constants of the prelude may have level parameters (`core.kernel.level`).

Two terms are the core's own, because they read the snapshot encoding.
`cases t : R {a1, .., an}` eliminates `t`, a snapshot of an enum, into
`R`, a function of the enum's snapshots to types: each arm `ai`, in
variant order, is a function of the variant's payload components to `R`
at the snapshot made of them, and the case analysis is of type `R t`. A
result of one type for every value is `fun _ => A`; a proof by cases on a
run-time value is one where `R` is a proposition about it. `model t : R` is the structural model
([types.logical.model.structural](02-types.md)) of `t`, a snapshot of a
struct or enum, as a value of `R`, an inductive type whose constructors
are the variants in order (one for a struct), each taking the models of
the variant's fields: an integer's or character's value, any other scalar itself, a
nested struct or enum's model at the constructor's field type. Elaboration
declares that inductive type for each struct and enum whose model it
represents. The shape of `t` is read from `L`, or for a variable the term
binds, from the binder's snapshot type.

r[core.syntax.steps]
A permission step `g` is one of: the share rules; the construction or
taking apart of a logical struct or enum that contains a permission; the
construction of a logical trait value (core.any.construct); `cast`
on a permission; or a logic fn whose signature mentions a permission. A
step is checked by the rule `core.check.step`, not by the kernel.

r[core.syntax.places]

```
p ::= x                                       a local, or a name bound by `hold`
    | static X                                a static
    | p.f                                     a field or tuple component
    | (p, ..)                                 a tuple of places, retaining component modes
    | p[o; t]                                 an element of an array or slice; t proves o is in bounds
    | p[o..o; t]                              a range of an array or slice, itself a slice; t proves it is in bounds
    | p@V                                     the payload of variant V (valid where the variant is known)
    | p@any                                   the payload of an open trait value place (core.any.open)

o ::= copy p | move p | c                     operands; c a constant
    | fn g<T..; t..>                          the address of a function
    | &static p                               the address of a place in a static (core.check.static-addr)

arg ::= o | &p | &mut p                     arguments

a ::= t                                       logical arguments: a term,
    | k | &k | &mut k                         a permission variable, by value or borrowed,
    | &p | &mut p                             or a permission held in a place, borrowed
```

An integer constant is `integer(n, int(w, sign))`: its mathematical value
and its fully resolved integer type. Logical integers remain terms of the
logic; they are not runtime constants with an inferred width.

r[core.syntax.statements]

```
s ::= var x: T; s                             declare a place, uninitialized
    | p := r; s                               initialize a moved-out place
    | let x.. := t; s                         bind pure logical values: a term of the logic
    | step x.. := g<T..; t..>(a..); s         a permission step: takes and gives permissions, may bind fresh names
    | take k := p; s                          move the permission held in the place p into the logical context
    | put p := k; s                           move the permission k into the moved-out place p
    | unpack p; s                             open a struct place
    | destruct p; s                           open and consume the enclosing struct obligation
    | pack p using (t..); s                   close it; t.. prove the dependent fields' index equalities;
                                              or close an open trait value place (core.any.close)
    | open p: T as <S.., a..> { s }           open a trait value place of type T for a block (core.any.open)
    | case o of { V(x..) => s | .. }          branch on an enum tag or a bool, by value
    | case M p of { V => s | .. }             branch on the tag of a place; payload is p@V in each arm
    | select p as V using t; s                fix the variant of a union place; t proves it
    | select o as V(x..) using t as h; s      move a union whose variant t proves; x.. take its payload
    | join J[p -> v, ..](y: A, ..) = s in s   a join point
    | jump J(t..)
    | loop L[p -> v, ..](y: A := t, ..)
          exit [p -> w, ..](z: A, ..) { s }; s  a loop with logical parameters and an exit signature
    | continue L(t..) | break L(t..)
    | return (o..; t..)                       return an owned result
    | return places (p..; t..)                 yield accessor components without moving them
    | abort &k                                end the process; k is a permission of type Abort
    | absurd t                                t proves False; no run reaches this point
    | end x; s                                the local x leaves scope; it must be moved-out or plain
    | hold x = M p apart (t..); s             hold the place p by mode M; x names it until released
    | hold x = f(arg..; a..) -> (y..) apart (t..); s
                                              hold the place an accessor call yields; y.. are its facts on entry
    | release x -> (z..); s                   end the hold x; z.. are the `final` facts of a `&mut` accessor
    | enter v := f(M x) -> (y..); s           enter the scope of the held place x; M is & or &mut (core.check.enter)

r ::= o                                       a moved or copied value, or a constant
    | op(o..; t..)                            a primitive operation; t.. are its proof arguments
    | f(arg..; a..) -> (x..) apart (t..)      a call; logical results are bound to x..; t.. prove its parts apart
    | call o(arg..)                           a call through a function pointer
    | S { f = o, .. ; f = t, .. }             a struct value; runtime and logical fields
    | S::V(o..; t..)                          an enum or union value
    | (o, ..)                                 a tuple value
    | Any<|..| T>[C..; t..](o)                a trait value with its witnesses (core.any.construct)
    | [o, ..] | [o; n]                        an array value: its elements, or n copies of one
    | replace(&mut p, o)                      the value at p, which o then replaces (core.check.replace, RFC 0067)
    | |x: M T, ..; y: A, ..| s                a closure

f ::= g<T..; t..>                             a declared function
    | I::m<T..; t..>                          a member of trait I, for the type arguments given
```

A call statement binds its logical results; its runtime result is the value
assigned. A function with no runtime result is called as `() := f(..) -> (x..)`.
`apart ()` is written as nothing, and so is `-> ()` after `release`.

r[core.syntax.functions]

```
R ::= val T | & T | &mut T | (B T, ..)      result: owned or one/more places
B ::= & | &mut                              mode of each accessor component
fn f<a: I + .., y: A..>(x: M T, ..; z: A, ..) -> (R; w: A, ..) { s }
```

An owned tuple result is `val (T, ..)`. A tuple of accessor results has
only borrowed components, each with its declared mode; an owned component
mixed with borrowed components is not admitted. This result description is
not a value type containing references.

The first logical group `y: A` is generic (it may appear in types). A type
parameter lists the traits that bound it, each as `I<U..>` with the
trait's arguments after the receiver, which may name the parameter and the
others in scope; a trait's supertraits are written the same way over `Self`
and the trait's parameters. The
group after the semicolon is the `needs` block; a permission there has a
mode. The result's logical group is the `gives` block, whose types may
mention the parameters, the result, and `final x` for each `&mut x`. A
signature binds each name once: its type and logical parameters, its
parameters, its `needs`, its result and its `gives` have names apart, and so
do a trait's parameters and those of its members.

Each part of a signature may name only what the signature declares before it:

| Part | What it may name |
|---|---|
| a generic logical parameter's type | the generic ones before it |
| a bound of a type parameter | all generic logical parameters |
| a parameter's type | those, and the parameters before it |
| a `needs` entry | those, all parameters, and the `needs` entries before it |
| a logical result's type, and the result type `R` | those, all `needs` entries, `final x` for each `&mut x`, and the logical results before it |
| any other `gives` entry | all of those, the result, `final` of a result that is a place, and the `gives` entries before it |

Each part may also name the signature's type parameters and what belongs to
them, such as a parameter's model type. In a trait's member, the trait's own
parameters come first. Terms and evidence inside a type follow the same rule,
and a trait value type's binders are in scope inside that type: each logical
one in the types of those after it, and all of them in its bounds and body.
Any other name is an error at the signature, whether or not anything calls the
function. Otherwise the name could mean one thing in the body and another at a
call.

A name that belongs to a type is never bound again. No signature or other
declaration binds a name such as `T::Flag`, and a body opens no type by one.
Nor does a body give a value the name of a type in scope, or one that belongs to
it: `T` or `T::Flag`, where `T` is a type or const parameter of its function or
a type that it opens.

A function with no body is a trusted declaration: its contract is assumed,
and the trust model lists it ([design/TRUST.md](../design/TRUST.md)).
RFC 0011 distinguishes a checked body bearing a trust reason. A proof may
use an explicit assumption site within that body under `trust.assume.local`.
The check is required equally for elaborated and serialized Core input.

r[core.entry.held]
A `needs` entry may be declared over a runtime type `T` rather than a
logical type: `z: M T`, the entry a source `needs(&T)` declares. What it is
follows `T` once the signature's type parameters are replaced
(`core.check.call`, `core.check.trait`), with `T` normalized
(`core.ty.assoc`):

- if `T` is a permission type (`K<T..>(t..)` or a root permission type in
  type position), the entry is a permission of that type, taken by `M`;
- if `T` has no type parameter or associated type left, the entry is a
  logical value of `T`'s model type
  ([types.logical.model.structural](02-types.md)), passed as a term;
- otherwise the entry is opaque, of type `held T`. An opaque entry is
  checked as a permission is: it is passed only as a variable or place whose
  type is the same `held T`, by the entry's mode, and a `val` one is
  consumed. Its snapshot is a value of `T`'s model type, which the logic may
  read. No rule makes or duplicates an opaque entry.

So a trait member's `&Self::N` entry is compared with an implementation's
own entry after `Self` and `N` are replaced: with `N = Abort` it is the
permission `Abort`, and with `N = ()` the unit value.

A `gives` entry may be declared over a runtime type in the same way, and
settles the same way once the type parameters are replaced: `Scope::enter`
gives `Self::Held<k>`, which is `Alive(k)` for `Lending<T>` and a tuple of
what the components hold for a tuple of scopes
([perm.tuple](08-permissions.md)). An opaque `gives` entry is a new
`held T` in `L`, consumed as an opaque `needs` entry is.

r[core.syntax.decls]
`D` holds the declarations of a program: structs, enums and unions;
functions and trusted declarations; logic functions, logical types and
declared propositions;
traits, each with its members' declarations; implementations, each
naming the trait, the type and the function or term for each member;
and statics. The kernel admits the logical types and definitions in
order before anything else is checked, so a program with one it does not
admit is rejected at that declaration. Each function body is checked on its
own against `D`, so the bodies of a library already checked with its own
declarations (the standard library, checked when the compiler is built)
are not checked again in a program that adds declarations to it; the
program's own bodies, its implementations against every implementation in
`D`, and the admission of every logical declaration still are.

The types of a declaration name only what it declares before them, as those of
a signature do ([core.syntax.functions](#syntax)). Each may name the
declaration's type parameters and its logical indices. Beyond those, a struct
field's type may name the fields before it, and an associated type's
definition the logical parameters that it binds itself. In a trait, the type
of an associated type's logical parameter may name the ones before it of the
same associated type, and a bound on an associated type may name all of them:
`type At<n: Nat>: Tagged<n>`. The payloads of an enum or a union, the
supertraits and other bounds of a trait, and the receiver, arguments, indices
and evidence of an implementation name nothing more. The evidence for a bound
on an associated type may name what that type's definition may. A static's type
names no variable at all.

A trait or an implementation binds each name once: its type parameters, its
logical indices and, for each associated type, that type's own logical
parameters. Two associated types may use the same name.

```
trait I<a..>: I' + .. { type N; fn m..; logic fn l..; }
impl<a..> I<T..> for T { type N = U; m = f<..>; l = h<..>; }
static X: T = t;                              t a constant term
static mut X: T = t;
```

Where `t` has a part of type `static U`, that part is `&static Y`, with `Y` a static that a handle may
lead to ([core.check.static-addr](#checking-statements)). Statics may stand in any order, but none leads
back to itself through such parts. The type of `Y` is `U`, or `[V; n]` where `U` is `[V]`. The part's
snapshot is that of `Y`'s initializer, or for a slice that of the range `Y[0..n]`. A static that a text constant is placed in has the type `str`.

r[core.check.bound]
Some declarations of the prelude have a readable declaration in `std`,
bound to the prelude's by language item: the logical types `List`
(language item `list`, the twin of array and slice contents) and `Asset`
(`asset`), the proposition `Or` (`or`, the twin of the prelude's
disjunction), the trait `Charter` (`charter`) with its interface, and the
trusted share rules (`share.create` and the others). `D` records each such
declaration, as written, with the name of the prelude declaration it is
bound to. Each must be the prelude's declaration of that name, or the
program is rejected at it. "Be" means the same terms, compared as written:
binders are by position, so the names of bound variables do not matter,
and universe levels, constructor names and their order must match, except
that a proposition's arms are the prelude's constructors by position. A
logical type has the same parameters, type and constructors; a proposition
has the same parameters and, arm by arm, the same witnesses and condition;
a trusted
rule has the same signature, its logical arguments, `needs` and `gives`
renamed in order; a trait has the same interface, parameters, indices,
associated types, supertraits and members. Every use names the prelude's
declaration; the library's is its source, and nothing of it is trusted.
Only `std` declares language items (RFC 0018), so only `std` is bound.

r[core.check.reserved]
Some prelude inductive types are reserved to the prelude: `Asset`, which
only the share rules supply. A program may name such a type, but no term or
definition of the program names its constructors or its recursor; the
kernel admits them for the prelude and refuses them in a program. So no
term outside the prelude builds a value of the type or takes one apart.

r[core.syntax.none]
The core has no methods, no operators with implicit
obligations, no holes, no implicit drop, no `while` or `for`, no `?`, no
implicit search for permissions, and no assignment to an initialized place.
It knows no lifetime, reference or lending, and no `assert`: those are
declarations of `std` ([life.rules](10-lifetimes.md), [ops.assert](06-operations.md)),
checked against their contracts as any function is.

The core has trait value types, constructed with their witnesses written
out and opened by `open` ([core.any.open](25-core-trait-values.md)); it has
no other trait values.

## Contexts

r[core.ctx]
Checking uses four contexts.

| Context | Maps | Notes |
|---|---|---|
| `D` | Names to global declarations | Types, functions with signatures, logic declarations, traits, implementations, statics |
| `G` | Locals and held names to a type and a *content*; the holds in force | The symbolic store |
| `L` | Logical variables to logical types, some also to a value | With usage: a permission variable is used at most once, a linear one exactly once |
| `J` | Join points and loops to their signatures | |

A logical variable that `L` maps to a value as well, written `v : A := t`,
is *defined*: the kernel checks every judgement under `L` with `v` standing
for `t` (a `let`, which it unfolds by zeta reduction), so a term that
mentions `v` is convertible to the same term with `t` in its place. The
checker adds one for each primitive operation's result
([core.check.prim](#checking-statements)), so that later terms and proofs
name the result instead of restating its value, and the size of a term
stays linear in the number of operations it depends on.
It adds one for each `let x := t; s` as well: `x : A := t` in `s`, so that
a term elaboration names once (where a loop started, a value read before a
call) keeps its value for the proofs after it.

r[core.ctx.content]
The content of a place is one of:

```
c ::= t                 whole: t is a term of type Snap T describing the value
    | { f -> c, .. }    open: one content per field
    | _|_               moved-out
    | lent(M)           a parameter place held by & or &mut, with its own content beneath
```

`G` also records each hold in force: its name, the place or the accessor
arguments it holds, and the mode ([core.check.hold](#checking-statements)).
For a hold a scope was entered through it records the `exit` function and
its key, and whether that function has been called
([core.check.enter.pinned](#checking-statements)).

A place is *whole* when its content is a term.

r[core.ctx.initialized]
A whole value contains every initialized component required by its type
and active variant. Assignment, construction, calls, returns and `pack`
preserve this invariant. It concerns the value itself, not padding,
inactive variant storage, pointed-to memory or uninitialized spare capacity
owned by a container. A whole operand therefore meets `init`'s value
initialization obligation without a runtime check or zero fill.

r[core.ctx.own]
A permission is always in exactly one of four homes: a variable in `L`, a
whole place in `G`, an initialized cell of the heap, or a `static mut` that
has its permission ([core.check.static-mut](#checking-statements)). A whole place of
type `T` is the home of everything `Held<T>` lists
([types.logical.held](02-types.md)), and so is an initialized cell that
stores a `T`. Its content term
describes the value and grants nothing
([types.logical.snapshot.perm](02-types.md)); the permissions come from the
place being whole, not from the term. An open place retains its enclosing
`!Discard` obligation until explicit consumption; each whole field is the
home of its own holdings. A moved-out place is the home
of nothing. A permission moves between homes only by `take`, `put`, a call
that passes or returns it, `replace` (proposed, RFC 0067: the old value's
holdings go to the target of its `:=`, the operand's into the place), and
the loss of a place that `end` or `move` accounts for.

r[core.ctx.own.cell]
The permission for a cell and what the cell's value holds are different
things in different homes. `PointsTo<T>(a, f)` is the right to reach the
cell at `a`; it is in `L` or in a place like any share. What the stored
value holds is in the cell. `init` moves it there from the value passed in;
`take` moves it out with the value returned; `abandon` moves it into the
`Held` returned. Splitting and joining fractions of `PointsTo` move
nothing: the stored value's holdings stay in the cell, and a fraction gives
`&` access to the value and so to what it holds. `move_range` moves each
cell's holdings to the cell it is copied to. The place that `cell_ref`,
`cell_mut`, `range_at` or `range_at_mut` yields is the cell.

A type is *plain* when a
value of it may be discarded with no action: a primitive, a pointer, a
handle `static T`, a function pointer, or a struct, enum, tuple or array of plain types that is not declared `!Discard`,
does not implement `Drop`, and contains no permission. A union is plain
only if every payload is. A type parameter is plain only when it is bounded
`Copy`.

A type is *Copy* when a value of it may be copied: a primitive, a pointer,
a handle `static T`, a function pointer, a proof or logical value other than a permission, which
holds nothing, a tuple or array of Copy types, a type parameter
bounded `Copy`, or a struct or enum declared `Copy` whose fields or
payloads are Copy at its arguments. A Copy type has no cleanup: a program
that declares a struct or enum `Copy` and `!Discard`, or `Copy` with a
`Drop` implementation, or a type parameter both `Copy` and `?Discard`, is
rejected (`core.check.copy`).

r[core.ctx.drop]
`drop<T>(move p)` is a primitive that ends a whole value. It exists for a
type `T` that is `Discard` and not plain: for a type that implements
`Drop` it is the call elaboration describes
([elab.table](14-elaboration.md)), and for a type parameter not marked
`?Discard` it is a call of the drop that the parameter's class provides,
resolved when the program is compiled as any trait member is
([elab.dict](14-elaboration.md)). No
`drop` exists for a type declared `!Discard`, for a type that is linear at
this instantiation ([types.class.discard.param](02-types.md)), or for a
parameter marked `?Discard`. A value of such a type leaves a function only
by being moved: into a call, into a result, or apart by a pattern.

r[core.ctx.read]
The surface notion "the model or snapshot of `x` at this point" is the
content term of `x` in `G`. A proposition mentions content terms, never
places, so it is unaffected by later writes.

r[core.ctx.unsized]
A place of type `[T]` or `str` is never declared by `var`, is never the
operand of `move` or `copy`, the target of `:=`, a field, or an argument
by value. It is a parameter held by `&` or `&mut`, a name bound by a hold,
a static that holds a text, or a range `p[o1..o2; t]` of an array or slice place. Its content is a
sequence whose length is the same in every version of it
([types.slice](02-types.md)). A `str` place has no element or range
places: its bytes are reached through library functions that keep the text
valid ([text.mut](15-text.md)).

## Checking statements

The judgement is `D; J; G; L |- s : R`, read "statement `s` is well formed
and every path through it ends by returning `R`, jumping, or aborting."
Rules are given for the forms that carry the design.

r[core.check.move]

```
G(p) = t        T not Copy
----------------------------------------------
move p  has value t, and leaves  G[p -> _|_]
```

Moving a field of a whole struct place requires `unpack` first. An element
or range place and a static are never moved ([core.check.element](#checking-statements),
[core.check.static](#checking-statements)).

r[core.check.copy]

```
G(p) = t        T is Copy
----------------------------------------------
copy p  has value t, and leaves G unchanged
```

r[core.check.assign]

```
G(p) = _|_      r has type T and value t under G, L, leaving G1, L1
D; J; G1[p -> t]; L1 |- s : R
----------------------------------------------
D; J; G; L |- p := r; s : R
```

Assignment never drops. Elaboration takes the old value out of `p` before
the write and drops it after ([mach.assign](82-proposed-machine-model.md)).

r[core.check.unpack]

An uninitialized struct destination may instead be opened with every field
moved-out for field-by-field construction. It has no completed enclosing
value to consume, but every field installed in it has its own holdings.

```
G(p) = t        p : S<..>  with fields f1: T1, .., fn: Tn
----------------------------------------------
unpack p   leaves  G[p -> { fi -> t.fi }]
```

For a struct with dependent fields, the type of field `fi` in the open
place is `Ti` with each sibling `fj` replaced by `t.fj`: the values at the
moment of opening. Writing a sibling afterwards does not change it.

`unpack` divides what the place held among its fields: afterwards each
field is whole and is the home of its own part of `Held<S>`. Nothing enters
or leaves `L`.

r[core.check.construct]
A struct containing permissions is constructed in an open destination
whose fields are initially moved-out. Runtime fields are initialized by
`:=`, pure logical fields by their checked terms, and permission fields
by `put`; `pack` completes the value. A struct literal is not a pure term
that creates permissions. Every installed field's holdings must be
accounted for if construction exits normally.

r[core.check.destruct]
`destruct p` requires a whole owned struct and permission to take apart its
fields. It opens the fields as `unpack` does and consumes the enclosing
struct's explicit `!Discard` obligation. Each field's obligation remains.
`unpack`, including opening for a field mutation, never consumes that
enclosing obligation. Reassembling consumed fields constructs a new value
with its own enclosing obligation.

r[core.check.take]

```
G(p) = t        p : A,  A a permission type or a logical type that contains one
k fresh
----------------------------------------------
take k := p   leaves  G[p -> _|_]  and  L, k : A        the snapshot of k is t
```

r[core.check.put]

```
G(p) = _|_      L(k) = A        p is an open field, or its declared type equals A
----------------------------------------------
put p := k   leaves  G[p -> the snapshot of k]  and  L without k
```

In `take` and `put`, and in the ban below, a logical trait value type
counts as a permission type ([core.any.held](25-core-trait-values.md)).
`take` and `put` are the only ways a permission moves between a place and
`L`. A place whose type is a permission type is never the operand of `move`
or the target of `:=`.

For a field of an open struct, `put` records the actual type of the
transferred permission. Compatibility with the declared sibling-dependent
type is checked at `pack`, not at `put`; a standalone permission local
still checks its declared type at `put`. No use of an open field may assume
its declared type in place of the actual type recorded for it.

r[core.check.pack]

```
G(p) = { fi -> ti }     no ti is _|_
for each field fi: its content's type equals Ti[fj := tj], given proofs t..
----------------------------------------------
pack p using (t..)   leaves  G[p -> S { fi = ti }]
```

`pack` gathers the fields' holdings back into the place. It is the inverse
of `unpack`, so opening a struct, taking a share out, putting it back and
packing leaves exactly the permissions there were at the start.

`pack` is the only place where the index equalities of
[perm.index-eq](08-permissions.md) are checked for fields. A stale field is
a `pack` whose equalities have no proof.

r[core.check.call]
For a call `p0 := f(args; ts) -> (xs) apart (us)`:

- `f` is a declared function or a trait member
  ([core.check.trait](#checking-statements)); its declaration gives the
  signature, with type and logical parameters replaced by the arguments.
- Each `val` argument is a move or copy as above.
- Each `&p` argument needs `G(p)` whole, with term `t`. `G` is unchanged.
- Each `&mut p` argument needs `G(p)` whole, with term `t`. After the call,
  `G(p)` is a fresh logical variable `v` of type `Snap T`
  ([core.check.call.part](#checking-statements) when `p` is a part of a
  whole place).
- No two arguments overlap unless both are `&` or `us` proves them apart
  ([core.check.apart](#checking-statements)), and no argument is used
  against a hold in force ([core.check.hold](#checking-statements)).
- Each proof in the `needs` arguments is a term, checked by the kernel
  against the declared type with parameters replaced by argument terms.
- Each permission in the `needs` arguments is checked as in
  [core.check.step](#checking-statements), not by the kernel: its type must
  equal the declared type given the proofs in scope. A variable passed by
  value is removed from `L`. A variable or a whole place passed by `&` is
  unchanged. One passed by `&mut` is given a fresh snapshot afterwards.
- The `gives` entries are added to `L` under the names `xs`, with
  parameters replaced by argument terms, each `final x` replaced by the
  fresh variable for that argument, and the result replaced by the new
  content of `p0`.
- A function that implements `enter` or `exit` of `Scope` or `ScopeMut` is not called
  this way, except as [core.check.enter.pinned](#checking-statements) allows
  for `exit`.

A function's first `gives` entries may be its *logical results*: logical
values it gives ahead of its result, as `begin_shared` gives the fresh
`key` of the reference it returns. A call binds them first, and the result's
type and the later entries may name them. Any function may have them,
trusted or with a body ([fn.result.logical](04-functions.md)). They come
before every other `gives` entry, none is a permission, and an accessor
has none.

Elaboration makes the first parts of a result list the logical results: the
longest run of parts whose type is logical and is neither a permission nor
a proof, the last part always excepted. An implementation's method has as many as its trait's
declaration, whatever types it chooses.

r[core.check.call.part]
A part of a whole place `r` is a field `r.f`, an element `r[o; t]`, a range
`r[o1..o2; t]`, or a part of one of these. Passing a part `q` by `&mut`
leaves `r` whole. Afterwards the content of `r` is its old content with the
part replaced by the fresh variable `v`: `t{f := v}` for a field,
`t.update(i, v)` for an element at `i`, `t.splice(lo, hi, v)` for a range,
composed along the path. For a range that covers an array
([core.check.element](#checking-statements)) and is the whole of `q`, `v`
has type `Snap [T; n]` and replaces that array's content, and the final
content of the argument is the content the range has at `v`. Where, at any
level of the path, the field the path goes through is mentioned by the type
of a sibling field at that level, the part is not passed so: the struct at that level is opened first
([values.open.dependent](03-values-and-places.md)). Facts stated before the
call keep their meaning: they mention the old content, which is the version
they are about ([core.ctx.read](#contexts)), and nothing about the new
content follows from them.

r[core.check.apart]
Two places overlap when one's path is a prefix of the other's, or when
their paths first differ at an element or range of one array or slice.
They do not overlap when their paths first differ at two fields. Where two
arguments of a call, or a new hold and a hold in force, overlap and are
not both `&`, the call or hold carries in `apart` a proof for that pair, in
the order of the pairs: `@(i !== j)` for elements at `i` and `j`,
`@(i < lo || hi <= i)` for an element and a range, and
`@(hi1 <= lo2 || hi2 <= lo1)` for two ranges. A place and its own part are
never apart.

r[core.check.element]
An element place `p[o; t]` needs `p` of type `[T; n]` or `[T]` and
`t : @(o < len)`, where `len` is `n` for an array and the length of `p`'s
content for a slice. Its content is the element of `p`'s content at `o`. A
range place `p[o1..o2; t]` needs `t : @(o1 <= o2 && o2 <= len)`; its type is
`[T]` and its content is the subsequence from `o1` to `o2`. A range
*covers* an array when the content term of `o1` is the literal 0 and that of
`o2` is the literal `n` or the const parameter `n`. Neither term is computed
further, and no proof is used. The content of a range that covers `p` is the
element list of `p`'s content itself. An element or range place is copied, passed or held by `&` or `&mut`, or branched on by
`case &` or `case &mut`. It is never the operand of `move`, the target of
`:=`, opened by `unpack`, or the place of a `take` or `put`. Its whole
changes only by [core.check.call.part](#checking-statements) or
[core.check.replace](#checking-statements).

r[core.check.len]
`len(&p)` is a primitive for `p` of type `[T]` or `str`, and its result's
content is the length of `p`'s content. A slice's content carries the proof
that its length fits `usize` ([types.slice](02-types.md)), so that length
is a `usize` value; a range's length is at most its upper bound, which is
an unsigned value and so fits. The length of an array is its type's `n`.

r[core.check.replace]
`replace(&mut p, o)` writes a whole value into a place that holds one. It
evaluates `o` first, then the index operands on `p`'s path, so `p` names
the position they have after `o`. Then `p` must be whole and of a sized
type `T` that is not logical (neither a permission nor a logical trait
value), and `p` must be writable: rooted in an owned local, a parameter or
hold name of mode `&mut`, or an exclusive component an accessor yielded,
not rooted in a static, and not used against a hold in force
([core.check.hold](13-core.md)). `o`'s type converts to `T`.

Its value is `p`'s content at that point. It leaves the state that a call
passing `p` by `&mut` leaves when the callee gives back `o`'s value
(`Writes`, [core.check.call.part](13-core.md)): a payload that `case &mut`
fixed, or a union payload that `select` made usable, first makes its
enclosing place whole with the arm's value; the write is refused through a
field that a sibling's type depends on; and the variant facts of every
place `p` may meet are forgotten ([core.check.case](13-core.md)). It never
drops: the old value, with everything `Held<T>` lists of it, is the result,
owned by the target of the `:=` ([core.ctx.own](13-core.md)).

Elaboration writes a place that holds a value this way, and drops the old
value it yields afterwards ([mach.assign](82-proposed-machine-model.md)).
An element, a place under an element and a payload are written in no other
way. A local or a field path of one is assigned with `:=`
([core.check.assign](13-core.md)) when it is moved-out, when its old value
is plain and so has no drop, or when some of its fields are moved out: the
fields still in it are then moved to temporaries first.

```
o has type T' and value t under G, L, leaving G1, L1     T' converts to T
G1(p) = t0      p : T, sized, not logical, writable
Writes(G1, p, t) = G2
----------------------------------------------
replace(&mut p, o)  has type T and value t0, and leaves  G2
```

r[core.check.hold]
`hold x = M p apart (us)` needs `p` whole and not used against a hold in
force. It binds `x` as a name for `p`, of `p`'s type and mode `M`, with
`p`'s content, and records the hold. While it is in force, a place that
overlaps `p` is not used except through `x` if `M` is `&mut`, and is only
read (copied, passed or held by `&`, branched on by `case &`) if `M` is `&`.
A use that this forbids is a use *against* the hold. Through a hold of mode `&`, `x` is only read; through one of mode `&mut`,
`x` is used as a parameter held by `&mut` is, and its content changes as
that parameter's would. A path `p` is fixed at the hold: each index in it is
an operand evaluated there.

r[core.check.accessor]
`hold x = f(args; ts) -> (ys) apart (us)` calls the accessor `f` as
[core.check.call](#checking-statements) does, except that its arguments
stay held, each by its mode, until `release x`. `x` names the place the
accessor yields, of its result type and mode, with a fresh content
variable `e`. For a tuple result, `x` is a tuple place whose components
have the signature's individual modes and fresh contents. One parent hold
covers them all and the retained remainder. The entries of the accessor's `gives` block that do not
mention `final` are bound to `ys`, with the result replaced by `e`.

r[core.check.alias]
An alias of a place, `let x = &p;` or `let x = &mut p;`, is a hold of the
path `p` from the binding to the end of the alias's block; an alias of an
accessor's result is a hold of the accessor call. Each index in the path is
an immutable temporary that elaboration evaluated at the binding, so a
later change to the variables the index was computed from does not change
the place. An alias of a range that covers an array is a hold of the array, and each use of the alias as a slice is the range of
the held name that covers it.

r[core.check.release]
`release x -> (zs)` ends the parent hold `x` and all its yielded names;
none is used afterwards. Every hold derived from `x` or a component has
ended first, and every exclusive yielded component is whole. For a hold
of a path `p` by `&mut`, `p`'s content becomes the held content, applying
[core.check.call.part](#checking-statements) to a part. For an accessor
call, each argument passed by `&mut` gets a fresh final-content variable.
The checked restoration accounts for all final yielded contents and
retained remainder and establishes the parents' types and invariants as
[fn.accessor.restore](04-functions.md) requires. Each shared result keeps
its yielded content; each mutable result supplies its final content.
Only then are the `gives` entries mentioning `final` bound to `zs`, with
those component contents and argument variables substituted. A single
component cannot release the parent or establish its final facts. A hold
that was entered has been exited
([core.check.enter.pinned](#checking-statements)).

r[core.check.hold.exit]
At a `return`, no hold is in force, except as
[core.check.accessor.pass](#checking-statements) allows. The holds in force,
with everything `G` records of each, are part of the state that must agree across the jumps to one join point
and the `continue`s of one loop ([core.check.join](#checking-statements)):
a hold may span a merge or an iteration, and is released on every path.

r[core.check.accessor.pass]
When an accessor returns one or more held places, each is checked against
its corresponding declared result mode and origin. The necessary holds
pass to the caller with their complete restoration obligations, including
retained remainder; no parent is released piecemeal. For each mutable
returned component, its eventual content is the enclosing result's `final`,
not the current content at the return. Shared components keep their
contents. The enclosing `gives` and restoration are checked symbolically
with those final contents, and the caller releases the transferred holds
by [core.check.release](#checking-statements).

r[core.check.enter]
`enter v := f(&x) -> (ys)` calls `f`, which must be the function an
implementation of the trait `Scope` ([ops.using](06-operations.md))
names for `enter`, for the type of `x`; for the trait `ScopeMut` it is
written `f(&mut x)` ([core.check.enter.exclusive](#checking-statements)).
`x` must be a name bound by a hold of mode `&`, or `&mut` for `ScopeMut`,
and the hold must not have been entered before. `x` is used as an argument
of that mode is: no hold in force may conflict with it
([core.check.hold](#checking-statements)), so a hold of `x`, or of a place
that overlaps it, taken before the entry must have been released. `v` is bound to
the runtime result, and `ys` to the key and the share, as for a call. A
function that implements `enter` of either trait is called only by `enter`. That the
key is new on every entry is a promise of the implementation's contract
([life.rules](10-lifetimes.md) for lending), not of the names `ys`. The
built-in implementation for tuples ([gen.scope.tuple](07-generics.md)) is
checked by `core.check.enter.tuple`.

r[core.check.enter.exclusive]
`enter v := f(&mut x) -> (ys)`, with `f` an implementation's
`ScopeMut::enter`, passes `x` by `&mut`: its content becomes a fresh
variable, which is the `final` value the entry's `gives` may mention
([core.check.call](#checking-statements)). From the entry to the exit, `x`
is itself held by `&mut`, so no statement reads, writes, holds or enters
it or a place that overlaps it. The exit is called with `&mut x`, which
gives `x` another fresh content: the scope may have written the place at
any time before. `release x` then gives the held place that content, as
for any hold of mode `&mut`.

r[core.check.enter.tuple]
The implementation of [gen.scope.tuple](07-generics.md) is built in: its
`enter` and `exit` have no core body. `enter v := f(&x) -> (ys)` with `f`
its `enter` is checked as the `enter` of each component of `x`, in order,
on the component places of the hold `x`; `v` is the tuple of their results
and `ys` the tuple of their keys, the tuple of what they hold, and the
facts each component's `enter` gives, in order, which together are the
tuple's `entered` ([gen.scope.tuple](07-generics.md)). Its `exit`
is checked as each component's `exit`, in reverse order, each with the
component of the permission it is passed. When types are known, elaboration may emit
the components' enters and exits directly, which this rule makes
equivalent. A `using` head that mixes `Scope` and `ScopeMut` is no tuple
scope, and is always emitted that way: one hold for each component, then
one entry through each hold.

r[core.check.enter.pinned]
An entry records in the hold `x` the function the same implementation names
for `exit`, at the key that `enter` returned. A function implementing
`exit` of `Scope` or `ScopeMut` is called only as `exit(&x, o)`, or
`exit(&mut x, o)` where the entry was exclusive, for a hold `x` that was
entered and has not been exited, and only when it is the function that `x`
recorded, at the same key. `o` is passed by value, moved or, where its type
is `Copy`, copied, so its type is the permission `Held` at that key
([core.check.call](#checking-statements)). The call marks `x` as exited, and
`release x` requires that.

The permission that `enter` gives is otherwise an ordinary value: it may be
moved, stored, joined and passed to calls. The core does not require that
`exit` is passed the very permission that `enter` gave. `Held` is
`Fungible` for every scope ([ops.using](06-operations.md)), so no contract
can tell two permissions of its type apart. The core does not know what the
permission is; for a lending scope it is `Alive(k)`
([ops.using.deed](06-operations.md)).

r[core.check.case]

```
G(p) = t        p : enum with variants V1..Vk
for each i:  D; J; G[p@Vi -> ti.payload]; L, h: @(t === Vi(..)) |- si : R
----------------------------------------------
D; J; G; L |- case M p of { Vi => si } : R
```

By value, the scrutinee operand is moved only in arms that bind a payload
field by value.

`p@Vi` stays usable in an arm until the arm writes a place that `p` may be
part of. Two paths may meet where they take equal steps up to a step that
is an element or range step in both, whatever the two index terms are,
since two indices not proved apart may name one position. Any write to a
place that may meet `p` at or below `p` ends `p@Vi` (proposed, RFC 0067).

r[core.check.select]

```
G(p) = t        p : union        L |- t' : @(t === V(..))
----------------------------------------------
select p as V using t'   makes  p@V  usable in the rest of the statement
```

By value, `select o as V(x..) using t as h; s` moves the union operand
`o` whole, as an arm of a `case` by value with a binder list does: its
runtime payload fields become the new locals `x..`, and `s` is checked as
that arm's body, with the payload's logical names and
`h: @(o === V(y..))`. Nothing of the union is left to drop.

There is no `case` on a union: a union has no tag to branch on.

r[core.check.join]
A join point `join J[p1 -> v1, ..](y: A, ..) = s1 in s2` declares, for each
place its predecessors may have written, a logical variable naming that
place's content at the join, and then its logical parameters, whose types
may mention those variables. A listed place is a local `x` or a field below
one, `x.f` or `x.f.g`. A field that the type of a sibling mentions is not
listed, nor one below it, as neither is written on its own
([core.check.call.part](#checking-statements)): the struct at that level is
listed instead. `s1` is checked with every listed place whole
at its variable and every other place as at the `join` statement. A
`jump J(t..)` requires each listed place to be whole, binds its variable to
the place's current content, and checks `t..` against the parameter types.
The states of all places must agree across the jumps to one join point:
this is [values.open.join](03-values-and-places.md), including its exception
for an owned, unborrowed plain local. When its jumps leave it in different
shapes, whether whole, partly moved, or moved-out, it merges as unavailable.
It supplies no content variable or fact and cannot be one of the join's
listed whole places until initialized on every path. A local that every
jump leaves partly moved in one shape (the same fields opened, moved-out in
the same places and whole in the same places) enters `s1` in that shape.
The checker infers the shape from the jumps. The statement does not
write it.

Choose each component's type and term together in declaration order.
Use the resulting terms of earlier siblings. For each whole component,
choose its type by the first applicable rule.

1. If every sibling named by the declared type is whole and the actual
   type at every jump is structurally the declared type instantiated
   with that jump's sibling terms, instantiate the declared type with
   the resulting sibling terms.
2. Otherwise, if every jump supplies the same actual type structurally
   and all its free names are in scope at the statement, keep that type.
   It may describe an earlier value of a sibling.
3. Otherwise a component of a logical type becomes unavailable as if
   moved out. It supplies no term. For any other type reject the merge.
   In particular, a permission cannot disappear this way.

For a component still whole, follow its field path in the state at
the `join` statement, projecting from a whole ancestor where necessary.
Keep its term exactly when it exists there, every jump supplies that
same term at that path, and the chosen type is structurally identical
to the type of that term at the statement. Compare terms structurally
with the same bindings for their free variables. A proof of equality
does not suffice. Otherwise use a fresh logical variable of the chosen
snapshot type, with no fact about its value.

A moved-out component has no term. For a field already moved out at
every jump, use the declared type at the resulting sibling terms if
all named siblings are whole. Otherwise use a common type in scope as
in rule 2 if possible, and the declaration itself as a last resort.
The checker still checks the field types at `pack`.

No fact local to a jump enters `s1` by this rule. Apply the same tests
at a loop exit ([core.check.loop](#checking-statements)).

Where fields of a local are listed and not the local itself, the local has
the same type and access at each jump as at the `join` statement, and each
of its fields that is not listed holds there what it held at the statement.
A field with a listed field below it is compared in the same way, field by
field. So in `s1` an unlisted field has its content from the statement, and
the facts about it still hold.

r[core.check.loop]
A loop is a join point that its own body may jump to. On entry and at each
`continue L(t..)`, the listed places are whole and the arguments are checked
against the parameter types at the places' current contents. The body is
checked with fresh variables for the listed places and with the parameters
in `L`. Nothing else about a listed place is known at the top of the body.
A field that is not listed holds at each `continue` what it held on entry,
as at any join point.
The loop's exit is a join point with its own signature. `break L(t..)`
requires the exit's listed places to be whole, binds their variables to the
current contents, and checks `t..` against the exit's parameter types. The
checker merges the states at the breaks targeting this exit by
[core.check.join](#checking-statements), even for a single break. A local
left partly moved in the same shape on every break retains that shape
after the loop. Compare each whole component on every break with its
term at the loop statement, as in [core.check.join](#checking-statements).
Moved components remain unavailable. The checker infers this shape
from the breaks. Differing shapes must satisfy the ordinary join rules.
Neither entry nor a `continue` participates in the exit merge. The head
requirements above are unchanged. The same exit check applies to the
single-pass loop for a `try` block.
The statement after the loop may use the exit's parameters. A
fact that holds at one `break` and not at another is not available after
the loop unless every `break` passes it.

r[core.check.step]
For `step x.. := g<..>(a..); s`: a permission argument passed by value is
a variable in `L` and is removed from it. One passed by `&` is a variable
in `L` or a whole place, and is unchanged. One passed by `&mut` is a
variable in `L`, replaced by a fresh variable of the type the step gives
back, or a whole place, whose content becomes a fresh term. A permission in
a place is passed by value only after `take`. The pure arguments are
checked by the kernel. Each result is
bound to a fresh variable `x`: a permission result enters `L` as a
permission, and a logical-value result enters as a variable about which
only the step's `gives` propositions are known. A step is never unfolded
and two steps are never identified.

r[core.check.accessor-def]
In the definition of an accessor, `return places (p..; t..)` yields the
places corresponding to its declared borrowed result components. Each
returned place must be rooted as [fn.accessor.origin](04-functions.md)
requires: in a parameter held by `&` or `&mut`, in a static, in the place that `static_get` yields, in a name
bound by a hold of a place or an accessor call so rooted, or in storage
reached through a permission held by `&` or `&mut`. A `&mut` result needs a
`&mut` root, and a static is never one. A local, including a by-value
parameter, is not a root. A trusted declaration has no body, and this rule
does not apply to it. It does apply to a trusted function that has one
([mod.std.trusted.checked](16-modules.md)). The rule applies to every yielded component, and two
yielded components of which one is exclusive are apart
([fn.accessor.one](04-functions.md)). The
body additionally proves [fn.accessor.restore](04-functions.md) for the
final mutations allowed by the result modes/types, including restoration
of dependent parent fields and permissions. Its signature, not a hidden
obligation at each caller, justifies that restoration.

r[core.check.return]
`return (o; t..)` checks the owned result against its declared type and
requires every `&mut` parameter place to be whole, every local, including
each parameter taken by value, to be in a state that `end` accepts
([core.check.end](#checking-statements)), every linear variable in `L` to
be used, and no hold to be in force. The `self` of a `drop` is not such a
local; [core.check.drop-def](#checking-statements) says what a return needs
of it. The `t..` check against `gives` with each `final x` replaced by the
current content of `x`.
When the function has logical results, the first of `t..` are terms for
them, in order, which elaboration writes: each is checked at its type with
the earlier ones in place, and the result's type and the later entries are
checked with all of them in place.
`return places (p..; t..)` is only for an accessor. It checks the declared
component modes, origins and complete restoration by
[core.check.accessor-def](#checking-statements) and
[core.check.accessor.pass](#checking-statements), rather than moving or
copying a yielded place. Holds and obligations needed for that restoration
pass to the caller; all other locals, linear variables and holds satisfy
the same return conditions. Its `gives` use the symbolic eventual contents
required by the accessor-pass rule, so a parent kept open by a transferred
hold must be restored before its owner can resume access.

r[core.check.drop-def]
The `drop` method of a `Drop` implementation is written with `&mut self`
for the type at its own type parameters, each with the bounds the type
declares and no others, and checked as a function that takes `self` by value. At each return the
place `self` is open or whole; elaboration then drops every field that is
still whole, in declaration order, and a field of a linear type must
already be moved-out. The return rule for `&mut` parameters does not apply
to `self` here. An open place whose every field is moved-out is
moved-out only after any explicit enclosing `!Discard` obligation has been
consumed. After that consumption, plain remaining fields may be ended
without runtime cleanup; nonplain fields retain their obligations. Neither
holds for an open place other than `self` whose type implements `Drop`:
that one does not end ([core.check.end](#checking-statements)).

r[core.check.abort]
`abort &k` requires a permission `k` in `L` of the root type `Abort`
(`perm.root`, `ops.abort.authority`), not held by `&mut`. It borrows `k`
and does not consume it.

r[core.check.absurd]
`absurd t` requires `t : @False` by the kernel. It ends the path as a
result of type `!` does; nothing is compiled for it. A loop that no
`break` leaves declares an exit parameter `@False`, which no `break` can
supply, so the statement after it is `absurd` of that parameter. Source
`unreachable(p)` (`logic.unreachable`) lowers to `absurd p`.

r[core.check.end]
`end x` requires `G(x)` to be moved-out, or `x` to be plain, and no hold in
force on `x` or a part of it. It also accepts an open place whose enclosing
obligation was explicitly consumed and whose remaining fields are plain
or moved-out. An outstanding enclosing linear obligation always rejects.
So does an open place, `x` or one inside it, whose type implements `Drop`:
its `drop` takes the whole value (`values.open.owned`), so the place must
be made whole and then dropped or moved out.

r[core.check.prim]
Each primitive operation has a signature in `D` like a function. No
primitive tests at run time or aborts (`ops.no-test`). A proved operation
has a proof parameter (`div(o1, o2; t)` with `t : @(o2 !== 0)`), and its
result's value is the mathematical result. A wrapping operation has none
and gives the result modulo `2^W`; an overflowing one has none and gives
that result with a `bool` that says whether it differs from the
mathematical one. `+`, `-`, `*`, `<<`, negation and a conversion take each
mode; division and remainder are only proved, since a zero divisor has no
wrapped result; `&`, `|`, `^` and `>>` are only wrapping, which for them is
exact. A comparison's result's value is its decider applied to the
operands' models (a `char`'s scalar value), a `Bool` that is `true` exactly when the comparison
holds (`Nat.ble (a + 1) b` for `a < b` on unsigned operands, `Int.blt a b`
on signed ones, `Bool.not` of the equality decider for `!=`), and `!` on a
`bool` is `Bool.not` of its operand, and `&`, `|` and `^` on `bool` are
`Bool.and`, `Bool.or` and the prelude's `Bool.xor` of theirs; a comparison of two
`bool`s, with `false` below `true`, is `Bool.not (Bool.xor a b)` for `==`,
`Bool.xor a b` for `!=`, `Bool.and (Bool.not a) b` for `<` and
`Bool.or (Bool.not a) b` for `<=` (`>` and `>=` swap the operands), so each arm of a `case` on the result
knows the comparison's outcome; the prelude's reflection lemmas turn such a
fact into the comparison or its negation. The prelude's lemmas are checked
definitions like any other: some are written as terms, and others are
proved with Lean's tactics and exported with the library definitions they
use, so both kernels check every term and no axiom enters. A proved `+`, `*` or `<<` on
unsigned operands gives the snapshot of its exact result, whose fit in the
type follows from the operation's proof parameter. A wrapping `+`, `-`, `*`
or `<<` on unsigned operands gives the snapshot of the result modulo `2^W`
(`x - y` as `(x + 2^W) - y`), whose fit follows from the prelude's
`Nat.mod_lt`; an overflowing one gives that snapshot paired with whether it
differs from the mathematical result (`2^W <= x + y`, or `x < y` for `-`).
A proved signed `/` or `%` gives the snapshot of the prelude's `Int.tdiv`
or `Int.tmod` of its operands (truncating toward zero), and a proved `-x`
that of `Int.neg x`: each keeps the bound the operand's snapshot meets,
by the prelude's `Int.tdiv_fits`, `Int.tmod_fits` and `Int.neg_fits`,
except `MIN / -1` and `-MIN`, which their proof parameters rule out. A
conversion between integer types that cannot fail (to a type whose range
holds every value of the source's, signed to unsigned excluded) gives the
snapshot of the same value, `Int.ofNat x` from unsigned to signed, whose
fit follows from the source's bound, decided against the target's; a
proved narrowing conversion from unsigned, or from signed to signed, does
too, its fit following from its proof parameter. The separate `char_code` primitive takes a `char` and returns a
`u32` with the same scalar value. Its fit follows from the upper bound in
the snapshot. The inverse `char_from` takes a `u32` and a proof of both
scalar conditions and returns the character with that value. Any other wrapping
conversion keeps the low `W` bits of the source's two's complement, read
in the target's signedness: to an unsigned type, the source's bits at the
wider of the two widths (the prelude's `Int.toBits` for a signed source)
modulo `2^W`, which fits by `Nat.mod_lt`; to a signed type, the source's
`Int` value wrapped as a wrapping signed `+` is, which fits by
`Int.wrap_fits`.
A primitive operation's declaration has no `gives`: what it gives is this
value. Its result's content is a fresh variable `r`, defined in `L` as that
value (`r : Snap T := t`, [core.ctx](#contexts)): the value mentions the
operands' contents, and the next operation mentions `r`, never the value
again. The results of other operations are fresh variables for now.

The type of a proved operation's proof parameter is the obligation the
core states for the operation from its operand types, the proposition of
`ops.by.prop` over the operands' models, up to the kernel's conversion: a
proof of anything else is rejected. A `<` on `Nat` is stated as
`Nat.le (Nat.succ a) b` and `!p` as `p -> False`. Over a signed type,
order and arithmetic are the kernel prelude's computing definitions
`Int.le`, `Int.lt`, `Int.add`, `Int.sub` and `Int.mul`, and a result `r`
fits width `W` as `Int.le MIN r && Int.lt r (Int.ofNat 2^(W-1))`, with
`MIN` the numeral `Int.negSucc (2^(W-1) - 1)`. A shift's amount `n` is
unsigned, and `2^n` is the prelude's `pow2 n`: an unsigned `a << n` owes
`Nat.mul a (pow2 n) < 2^W` and a signed one owes that
`Int.mul a (Int.ofNat (pow2 n))` fits. A conversion from a signed type
owes `Int.le 0 x` to an unsigned type at least as wide, that and
`Int.lt x (Int.ofNat 2^Wt)` to a narrower unsigned one, and that `x` fits
`Wt` to a narrower signed one. A conversion that cannot fail owes nothing
and is never proved.

The bit and byte operations of [ops.int.bit-methods](06-operations.md),
[ops.int.rotate](06-operations.md) and [ops.int.bytes](06-operations.md)
are total, have no mode and no proof parameter, and act on the `W` bits
of their integer operand, signed or not. `count_ones`, `count_zeros`,
`leading_zeros` and `trailing_zeros` take one integer and give a `u32`;
`rotate_left` and `rotate_right` take an integer and a `u32` count and give
the integer's type; `swap_bytes` gives its operand's type. `to_le_bytes`
and `to_be_bytes` take an integer of width `W` and give `[u8; W/8]`, and
`from_le_bytes` and `from_be_bytes` take `[u8; W/8]` and give an integer
of width `W`.
A count's result's value is the prelude's count on the `W`-bit unsigned
value `u` of the operand's bits (the operand's model when unsigned,
`Int.toBits 2^W x` when signed): `count_ones` is `Nat.countOnes W u`,
`count_zeros` is `W - Nat.countOnes W u`, `leading_zeros` is
`W - Nat.bitLength W u` and `trailing_zeros` is `Nat.trailingZeros W u`,
each a recursion on the width, so `trailing_zeros` of `0` is `W`. Each fits
`u32` as it is at most `W` (`Nat.countOnes_le`, `Nat.bitLength_le` with
`Nat.sub_le`, `Nat.trailingZeros_le`). The rotations, `swap_bytes` and the
byte conversions state no value yet.

r[core.check.foreign]
The core checker validates every defined C-ABI function against the
conservative entry rules before erasure, including functions never called
by the program. It checks complete input and result types, by-value modes,
absence of logical parameters and nonempty `needs`, and that `gives`
contains only pure propositions. A foreign entry has a checked body;
imported trusted declarations are separate. Erasure preserves the entry
classification. Header publication, published alias targets, export names
and unused type representation requests are checked by the backend, not
by the core checker. The backend has access to the complete type properties
needed for these checks; erased fields cannot make a type eligible.

r[core.check.closure]
A closure is checked as a function body in the context where it appears. It
may mention enclosing places; each one it mentions is treated as an
argument of the call the closure is passed to, with the mode of its use. A
closure value may only be an argument of a call or be called.

r[core.check.fn-address]
`fn g<T..; t..>` is the address of the function `g`. `g` has no `needs` and
no `gives` block, returns a value, and has every type, const and logical
parameter given ([fn.pointer.from](04-functions.md)). Its type is
`fn(M T, ..) -> T`, read off `g`'s declaration, or `extern fn(T, ..) -> T`
for an `extern fn` or an imported C function. A function pointer is `Copy`
and plain. Its content grants nothing and no proposition can examine it
([fn.pointer.limits](04-functions.md)).

r[core.check.call-pointer]
`call o(args)` needs `o : fn(M1 T1, .., Mn Tn) -> R`. Each argument is
checked against `Mi Ti` as for a call, and no two overlap unless both are
`&`. Nothing is passed in a `needs` block and nothing is given: the result's
content is a fresh variable about which nothing is known
([fn.pointer.call](04-functions.md)). There is no call through a value of
an `extern fn` type ([trust.abi.call](11-trust-and-c.md)).

r[core.check.trait]
A call `I::m<T, U..; t..>` is checked against the full trait application
and the member's declaration with Self and trait arguments substituted.
A declared bound, including a supertrait, takes precedence when it
proves the full requirement. Otherwise the unique implementation must
supply checked evidence for all its bounds and logical-index constraints.
At an abstract receiver only a blanket implementation can supply such
named evidence (`core.check.evidence`). The member's
own generic arguments are checked too. Runtime members, logical members,
laws and defaults share this selection. An implementation `impl<a..>`
applies to a receiver and arguments its head matches, with each of `a..`
taking the type it matches and each of their bounds holding there; every
`a` occurs in the head. Two implementations of one trait whose heads unify,
with their parameters renamed apart, are rejected, so at most one applies.
Each function an implementation names takes `a..` first, as declared, and
then the member's own parameters. The names of its parameters, logical ones
included, and of its results are its own: its signature is compared with the
member's with the member's names replaced by them, all at once, in types, `needs`
and `gives` alike. It has as many logical results as the member. What is put
in for `Self`, a parameter or an associated type belongs to the place that
gives it: a name in it is never taken for one that the member's signature
binds, though they be spelled the same. A trait may take logical indices
(`I<U..; t..>`), and so may an implementation (`impl<a..; i..>`); a call
names the trait's indices with the trait (`I<T, U..; t..>::m`). An
implementation is selected by types alone: its head's indices take no part
in matching or in the overlap test. Each of `i..` occurs alone at an index
position of its head, receiver, arguments or the trait's indices, and takes
the term at the first such position where the head stands; every other index
position of the head must then be that same term, or the implementation
does not apply. A bound's indices are the trait's indices it brings; a
receiver that is a type parameter implements `I` only at the indices of a
bound it has. Each function an implementation names takes `i..` first among
its logical parameters. A trait's supertraits are implemented for every type
that implements it: an implementation of `I` for `T` is accepted only where
each supertrait of `I` holds for `T` under the implementation's own
parameters and bounds, and no trait is its own supertrait. A trait
lists which of its associated types are Copy: a projection of one is
Copy, and an implementation's type for it must be Copy (gen.assoc.copy). A member with a
default body names in the trait the function that is the body, over `Self: I`
and the trait's parameters and then the member's own; `Self` there may be
linear, since any type may implement the trait, so the body never drops a
`Self` value; an implementation that
names no function for the member uses it at its receiver and arguments.
A trait's logical members are its interface, a family of types over the
receiver's model type, the model types of the trait's arguments and of its
associated types, in that order: in logic a run-time value is its model
([types.logical.model.structural](02-types.md)), so an integer is seen as
`Nat` or `Int`, a character to its scalar value in `Nat`, any other scalar and a logical type as themselves, and a
struct or enum as the inductive type its declaration names as its model
(the one `model t : R` reads into, at its type arguments' models). A type
parameter `a`, and an associated type of one, brings three logical
variables: its snapshot type `a`, its model type `a::model`, and the model
function `a::model_of : a -> a::model`; logic reads a value of `a` as
`a::model_of` of its snapshot. An associated type with logical parameters
of its own (`type Inside<k: Self::Key>`) is a family over them: each of its
three variables is a function of its indices, and an index is a logical
value, of its type's model type, as the interface takes it and as a
logical result of that type is bound; an implementation's type for it is
checked as the same family. Instantiating `a` at `T` replaces them by
`T`'s snapshot type, model type and `fun x => model x : M` (the identity
where the two types agree), so that at `u32` the model of a value is its
`Nat`. A logical field of a struct may have the model type `a::model` of
one of its type parameters (`ModelOf<a>`); at type arguments it has the
argument's model type. A struct or enum whose declaration names no model,
or a type that holds one, is seen by its snapshot type. A struct whose declaration gives
its own model, from its `Model` implementation
([types.logical.model.replace](02-types.md)), is seen instead as that
model type, a type over its type parameters' snapshot and model types, at
its type arguments; its model function is the model definition the
declaration names, at its type arguments' three variables and then the
snapshot. The program is rejected unless that definition reads a snapshot
of the struct into the model type under its type parameters' variables.
An implementation's function has
its member's signature with `Self` and the trait's parameters replaced:
its parameter and result types are the same, and each of its generic
parameters, `needs` and `gives` entries converts to the member's under the
entries before it, so an implementation may state its contract with logic
fns unfolded ([gen.trait.contract](07-generics.md)). An associated type whose
receiver is another associated type (`<<a as I>::N as J>::M`) has no such
variables, so nothing is known of its model: a bound or a proof that names
that model is not in the kernel's logic, and no proof uses it. The same goes
for every other type whose model type the core doesn't have, such as a
function or a tuple that holds one: no other type stands in for it. Such a
type may implement a trait or be a trait's argument as long as the interface
says nothing about it: where a parameter of an inductive type is nowhere in the
types of that type and its constructors, but as such a parameter, any type may
be the argument. A bound
brings a variable of the interface at the bounded parameter, and an
implementation gives a witness, which is checked to have the interface at
its receiver, arguments and associated types. A generic implementation's
witness may mention its type parameters' model types, their associated
types and the interfaces its bounds bring; selecting the implementation at
types instantiates the witness with them, as it instantiates the
implementation's signatures, so the witness checked once serves every
selection. The trait's indices are not
among the interface's arguments: a logical member whose type mentions them
takes them as its first arguments, so a witness serves every index of its
uses. A generic implementation's witness may also mention each of its indices
that an index of its receiver or of the trait's type arguments fixes.
Selecting the implementation at types instantiates the witness with their
indices. An index that only the trait's indices fix is not known where the
implementation is selected, and a witness that mentions one is rejected. The
kernel checks logical calls
against their declarations and checks their definitions under the ordinary
totality rules; an implementation is not evidence for its own unproved law.
The interface and its witnesses exist only in the core: a program never
names them, and no diagnostic mentions them.

r[core.check.static]
`static X` is a place of the static's type whose content is the term of its
initializer. It may be copied, passed or held by `&`, branched on by
`case &`, be the root of an accessor's result, and have its address taken by `&static`. It is never the operand
of `move`, the target of `:=`, opened, passed or held by `&mut`, the place
of a `take` or `put`, or ended. A static holds no permission
([static.class](03-values-and-places.md)).

r[core.check.static-addr]
`&static p` is an operand of type `static T`, where `p` is a whole place of type `T` whose root is
a static that is neither a `static mut` nor a shared one ([static.shared](134-proposed-threads.md)), and `T` is
not logical. Its snapshot is the content of `p`. The
trusted function `static_get<T>(h: static T) -> &T` yields the place that `h` is the address of,
with content `h`. It takes no permission, and the place
borrows neither `h` nor anything else, so an accessor may return it. A handle is also part of a
static's initializer ([core.syntax.decls](#syntax)) and of a constant's
([core.syntax.const.item](138-proposed-constants.md)). Nothing else forms a `static T`. Only
`static_get` and the `as_ptr` of a text or a slice ([types.static.read](52-proposed-static-data.md)) take
one apart.

r[core.check.static-mut]
A `static mut X: T` declares in `D` the logical constant `X.addr : Addr`
and two trusted declarations, `X::acquire` and `X::release`, with the
contracts of [static.mut](03-values-and-places.md). It is not a place. The
permission `PointsTo<T>(X.addr, 1)` is with the static until `acquire`
gives it out, and again once `release` has taken it back.

r[core.check.literal]
An integer constant carries a supported resolved integer type and a value
in that type's representable range. The core validates both independently
of the source type checker, rejecting malformed direct core input. An
out-of-range constant emitted by elaboration is a compiler defect. The
annotation requires no runtime conversion or metadata.

## Run-time semantics

r[core.dyn.state]
A machine state is a heap, a stack of frames, and a statement. The heap maps
block identifiers to blocks; a block is a sequence of cells; a cell holds a
primitive value, a pointer (a block identifier and an offset), an address
with a length (a handle to a slice or a text), a list of
types (the type witnesses of a trait value,
[core.any.dyn](25-core-trait-values.md)), or nothing. A local is a block,
and so is a static. A frame maps locals and the names bound by holds to
block identifiers and offsets, and type parameters and opened type names to
types. A call binds the callee's type parameters to its type arguments,
with the caller's frame substituted; a trait member called at a type name
runs the impl selected for the type the frame binds it to.

r[core.dyn.erasure]
Logical terms, logical fields, `let` of logical values, `unpack`, `pack`,
`select`, `release`, the bounds of type parameters, the proofs in element
and range places and in `apart`, and the logical parameters of join points,
loops, calls and returns, the construction step and `open` of a logical
trait value, and the logical witnesses of a trait value have no run-time
effect. The erased program is the
program run.

`destruct` and ownership accounting also erase. A move reads storage
without invalidating it: invalid ownership use is rejected by checking,
even when executing the unchecked program would not get stuck.

r[core.dyn.steps]
The remaining forms step as follows.

| Form | Step |
|---|---|
| `var x: T` | Allocate a block of the size of `T`, all cells empty |
| `p := r` | Evaluate `r`; store the result's cells at `p` |
| `move p`, `copy p` | Read the cells at `p`. Neither changes the heap |
| `case` | Read the tag cell and continue with the matching arm |
| `jump`, `continue`, `break` | Transfer control |
| A call | Push a frame; bind `val` parameters to fresh blocks holding the argument values and `&`/`&mut` parameters to the argument places' addresses |
| `hold x = M p` | Bind `x` to the address of `p` |
| `hold x = f(..)` | Call the accessor; bind `x` to the address it returns |
| `enter v := f(&x)`, `enter v := f(&mut x)` | A call |
| `p[o; t]`, `p[o1..o2; t]` | The address of `p` plus `o` (or `o1`) times the size of the element; a range also has the length `o2 - o1` |
| `&p` or `&mut p` of a place of type `[T]` or `str` | Pass its address and its length |
| `len(&p)` | The length passed with `p` |
| `replace(&mut p, o)` | Read the cells at `p`, then store `o`'s cells there |
| `fn g` | The address of `g` |
| `&static p` | The address of `p`, with its length where `p` has type `[T]` or `str` |
| `call o(..)` | Call the function whose address `o` holds |
| `[o, ..]`, `[o; n]`, `(o, ..)` | Evaluate the operands; store their cells in order |
| `return` | Pop the frame; deliver the result |
| `end x` | Free the block of `x` |
| A primitive | Compute: a proved one the mathematical result, a wrapping one the result modulo `2^W`, an overflowing one that and whether it differs |
| `abort &k` | Go to the abort state |
| `Any<..>[C..; t..](o)` | Evaluate `o`; store the witness cell holding `C..` (frame substituted), then its cells |
| `open p: T as <..> { s }` | Bind the opened type names to the types in the witness cell at `p`; continue with `s` |

r[core.dyn.stuck]
A state is *stuck* when no step applies and it is neither a return from the
entry function nor the abort state. Reading an empty cell, addressing
outside a block, using a freed block, and branching on a value that is not
a tag are stuck. Stuck states are Proverb's undefined behaviour.

r[core.dyn.static]
At the start of a run the heap holds a block for each static and each
`static mut`, holding its initializer's value, and no other block. A constant
that a program places by `types.static.form` is a static with no name in the source. The
ledger is valid and agrees with the heap, and the permission of each
`static mut` is with the static.

## Ghost state

r[core.ghost]
To state soundness the semantics is extended with a ledger that maps each
asset to the join of all share values that exist for it. The share rules
of [perm.rules](08-permissions.md) are its only transitions. The ledger is
not part of the run-time state.

r[core.ghost.linear]
The extended semantics also accounts for every move-only and linear
obligation, including a declared `!Discard` value with no permission or
payload. A move transfers its obligation; explicit destruction consumes
the enclosing obligation and transfers its fields' obligations. No
obligation is duplicated. Snapshots and stale storage contents grant no
ownership. This accounting belongs to checking and the soundness model
and introduces no runtime ownership flags.

r[core.ghost.homes]
The shares that exist are exactly those in the homes of
[core.ctx.own](#contexts), over all frames, all initialized cells and all
`static mut`s, each counted once. The ledger's heap value records, for each initialized cell,
what its stored value holds. Checking
preserves this: `unpack`, `pack`, `take`, `put` and `replace` (proposed,
RFC 0067) move shares between homes without creating or losing any.

r[core.ghost.heap]
One asset holds the heap charter. Its ledger value determines, for each
allocated cell, the cell's content and whether its block is live. The
*heap agreement* invariant says the ledger's heap value and the machine's
heap agree on every allocated cell.

## Soundness

r[core.sound.statement]
**Soundness.** Suppose every function in `D` checks, and every trusted
declaration and trusted C declaration satisfies its contract in the
extended semantics. For a checked body with assumptions, suppose also that
each admitted proposition holds for every instantiation and valuation of
the captured inputs and place versions satisfying the context at its site,
including during erased logical reasoning. Then, from a state in which the ledger is valid and agrees with
the heap:

1. *No undefined behaviour.* Execution never reaches a stuck state. It
   runs forever, aborts, or returns.
2. *Contracts hold.* When a call returns, its `gives` block holds of the
   resulting state.
3. *The invariants are preserved.* The ledger stays valid and stays in
   agreement with the heap.
4. *Ownership.* No move-only or linear obligation is duplicated. On every
   normal return, each linear obligation is consumed or transferred,
   including through returned aggregates. This promises neither
   termination nor cleanup after abort.
5. *Erasure.* The erased program takes the same run-time steps.

r[core.sound.trusted]
The proof obligations for the trusted parts are separate and finite: each
of the share rules preserves validity; each memory primitive of
[mem.trusted](09-memory.md) preserves heap agreement and satisfies its
contract; `acquire` and `release` of each `static mut` give out its
permission at most once at a time; and each trusted declaration of the
lifetime library ([life.rules](10-lifetimes.md)) satisfies its contract in
a model of lifetimes over the ledger, given that a hold lasts until its
`release` and that a scope's `exit` is passed a permission of the type its
`enter` gave before then ([core.check.enter.pinned](#checking-statements)). Among
those contracts, *New* and the lending scopes' `enter` must give a lifetime
distinct from every existing one on each run of the call.

r[core.sound.kernel]
Soundness depends on the kernel only through `L |- t : A`. Holes,
procedures and stored proofs produce terms that the kernel checks; none is
trusted. Permission steps are checked by `core.check.step`, and the only
steps whose effect is assumed are the share rules and the trusted
declarations.
