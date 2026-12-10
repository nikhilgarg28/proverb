# 21. Proposed: macros (RFC 0016)

**Every rule in this chapter is proposed by
[RFC 0016](../design/rfcs/0016-macros.md). None is accepted and none is
implemented.** The chapter uses `Literal`, `Structural` and `Static<T>` of
[RFC 0052](../design/rfcs/0052-static-data.md), which is also proposed.

## Macro functions

r[macro.fn]
`macro fn` declares a macro: a function the compiler runs while it
compiles a program. Outside backticks its body is ordinary code. Code
between backticks is a template: code the macro generates. A macro is not
a value. It is used in the forms of `macro.use.call` and
`macro.use.attribute`, and the ordinary code of another macro may call it
as a function. Such a call gives the macro's result as a value and adds
nothing to the program by itself; the `require`s it states are obligations
of the use being evaluated, and an `Err` it returns is a value its caller
handles or returns. A macro has no address, is not called at run time and
leaves nothing in the compiled program but the code it generated. The
types a macro works with (`Struct`, `Expr`, `Var`, `ConstArray` and the
others of this chapter) are declared in the module `std::macros`.

r[macro.fn.code]
The ordinary code of a macro, and every function it calls, is evaluated by
the compiler. It may use integers, `bool`, `Static<str>`, arrays, options,
structs, enums, closures, local mutation and the values of this chapter.
It may not perform input or output, call a `trusted` or foreign function,
or take or hold a permission. A function called from a macro may be
declared in any package. `std::macros::concat(a, b)` gives the text of `a`
followed by `b` as a `Static<str>`; it is how a macro computes a name.
Evaluation is bounded; a use whose evaluation exceeds the bound is
rejected at that use.

r[macro.fn.no-macro]
A macro does not declare a macro. `macro fn` is not permitted inside a
function body or inside a template.

r[macro.fn.tier]
A macro whose result is a declaration value or `Items`, or a `Result` of
one, is a *declaring* macro: its uses add declarations to the program.
Every other macro is an *expression* macro: its result is an `Expr`, a
`Type` or a `Pat`, or it changes a function's body (`macro.use.subject-mut`).
The ordinary code of a declaring macro, its templates, and the functions
and macros that code calls may name only declarations written in the
program and declarations of other packages. They may not name a
declaration a macro generates in the same package; doing so is rejected
where the macro is declared. An expression macro may name any declaration.
The compiler checks declaring macros and evaluates their uses before it
checks expression macros; the result of a use does not depend on the order
in which uses are evaluated.

## Values

r[macro.value.decl]
A declaration value describes an item of the program: `Struct<S>`,
`Enum<S>`, and `Decl<S>`, which is either; `Fn`, a function; and
`TraitImpl<S, X>` and `Impl<S>`, implementations a template declares. Its
fields give the item's name, its parts in declaration order (`Field<S>`,
`Variant<S>`, `Param`), its attributes and its visibility. A tuple
struct's fields are named `"0"`, `"1"` and so on. A declaration value is
read-only except as `macro.use.subject-mut` states. A parameter's `&` or
`&mut` is its `mode`; its `ty` is the type alone. `v.bind()` on a variant
gives a pattern for it, `pat`, and one expression for each field it binds,
`fields`, each of that field's type.

r[macro.value.code]
`Expr<T>` is an expression of type `T`, `Pat<T>` a pattern for values of
type `T`, and `Type<T>` the type `T`. A proposition is an `Expr<Prop>` and
a proof of `P` an `Expr<@P>`. Each can be placed in a template
(`macro.template.splice`). An `Expr` that is an argument of a use gives
its `source` text. Nothing else about code can be read: not its structure,
and not its type.

r[macro.value.any]
The index `Any` on a value means its type is one the compiler knows and
the macro has not named. It is the default index, so `Expr` is
`Expr<Any>`. A value indexed by a type converts implicitly to the same
value indexed by `Any`. There is no conversion back. `Any` is only an
index: no value has it as its type.

r[macro.value.identity]
A value placed in a template keeps its identity. A `Field` or `Variant`
placed where a member or constructor is expected is that member of its own
type, not a name looked up again. A name written in a template refers to
what it means where the macro is declared. A variable a template declares
is a new variable: code passed in as an argument cannot refer to it, and
it does not hide a variable of the same name where the macro is used.

r[macro.value.var]
`Var<T>` is a variable a macro creates for its templates, of type `T`.
`Var::new(n)` creates one that only the macro's templates can refer to;
`n` is its name in messages and in printed expansions. `Var::receiver()`
creates the receiver of a method. Placed in a binding position, a variable
is declared there, with its type; placed elsewhere, it refers to that
declaration. A `Var<Any>` takes its type from the position that declares
it. A variable placed where it is not declared is rejected.

r[macro.value.generated]
A template that declares an item gives a declaration value for it. Its
parts can be read. A type it declares is named through the value: `b.ty`.
A generated declaration takes effect when a declaring macro returns it
(`macro.use.attribute`, `macro.use.call`).

r[macro.value.type]
A `Type` is placed in a template and passed to `require`
(`macro.require`). It cannot be matched on, compared with another type or
asked for its size, and it gives no declaration. So nothing a macro
generates depends on what a type is.

r[macro.value.array]
`ConstArray<T>` is the sequence of macro code: immutable, with value
semantics, of values of this chapter. `s.fields`, `e.variants`, `f.params`
and a variadic parameter are `ConstArray`s. It has `len`, `is_empty`,
indexing, iteration, `rev`, `map`, `filter`, `zip` and `concat`; each gives
a new array. It exists only in macro code.

## Templates

r[macro.template]
A template is code between backticks. It is an expression of the ordinary
code around it. It is parsed as an expression, a pattern, a type, a
declaration or a fragment (`macro.template.fragment`), whichever the type
expected of it names, and its value is of that type. A template of which
no type is expected is rejected; a `let` that binds one states its type. A
template that does not parse in its category is rejected where the macro
is declared.

r[macro.template.splice]
`$( e )` in a template evaluates the ordinary code `e` when the macro runs
and places its value there. `$x`, where `x` is an identifier, abbreviates
`$(x)`; anything longer is written with parentheses. A `Static<str>`
placed where a name is expected is that name, and must be an identifier; a
value of a `Literal` type placed where an expression is expected is the
literal that builds it; a `Field` or `Variant` placed where a member or
constructor is expected is that member; a `Type` is that type; an `Expr`
or `Pat` is itself; a `Var` is that variable; a fragment sequence is its
fragments in order; a declaration value placed where an item is expected
is that declaration; a `Fn` placed where an expression is expected refers
to it. Any other placement is rejected where the macro is declared.

r[macro.template.fragment]
A fragment is a template for one entry of a repeated position of the
grammar: a field of a struct, a field of a struct expression, a variant, a
match arm, a statement, an item, an element of an array or tuple, a
parameter, an argument, a generic parameter or argument, or a `where`
bound. The sequence types for these positions are, in that order,
`Fields`, `Inits`, `Variants`, `Arms`, `Stmts`, `Items`, `Elems`,
`Params`, `Args`, `Generics` and `Bounds`. An empty template of that type
is the empty sequence, and `q += t` appends the fragment `t`. A fragment
includes its separator. A fragment is checked where it is written, and a
sequence placed in a position of its kind gives its fragments there in
order.

r[macro.template.scope]
Code that mentions a variable a template declares, or a `Var` declared in
a template, is placed only within the scope of that declaration. A macro
is rejected where it is declared when such code is bound to a variable
declared outside that scope, or returned from a function, so that it could
be placed outside it. A use at which such code is placed outside its scope
is rejected. A compiler need not check placements at a use for a macro of
which the first check shows that no such code can leave its scope.

r[macro.template.proof]
The declarations a declaring macro generates leave no proof to be found.
Each obligation of a generated declaration is met in one of two ways: it
does not depend on the subject or the arguments, and is proved where the
macro is declared; or a template writes its proof, as an expression of
proof type. A written proof may call logic functions, which are checked
where they are declared, and may be built up by the macro's ordinary code
as any `Expr` is. At a use the compiler checks the proof the macro
assembled. It finds no proof there, except that a proposition written
exactly as a fact in scope states it is met by that fact. A use at which the assembled proof
does not check is rejected and reported as a fault of the macro, as an
abort is (`macro.error`). In the code an expression macro generates, an
obligation that mentions an argument's code is met at the use, as it
would be for the same code written there.

## Uses

r[macro.use.params]
Each parameter of a macro after its subject has as its type `Expr<T>`, a
type that is `Literal` and `Structural`, or a `ConstArray` of either. The
last parameter may instead be the options of `macro.use.options`. A macro
with another parameter type is rejected where it is declared.

r[macro.use.call]
`name!( args )` uses a macro that has no subject. The position of the use
must be the one its result names: an expression or a statement for
`Expr`, a type for `Type`, a pattern for `Pat`, a module's items for
`Items` or a declaration value. Every positional argument is parsed as an
expression. An argument for an `Expr` parameter is code; an argument for
a `Literal` parameter is a constant expression, evaluated where the macro
is used. A macro whose result is `Expr<T>` is checked at a use as a
generic function with that signature would be: the expected type of the
use determines `T`, and `T` is the expected type of each `Expr<T>`
argument. A macro's result names its type: a result of `Expr`, which is
`Expr<Any>`, is rejected where the macro is declared.

r[macro.use.attribute]
A macro with a subject is used by one of two attributes, and by no other.
`#[derive(m)]` or `#[derive(m(args))]` on a struct or enum uses the
declaring macro `m`, whose first parameter is `Struct<S>`, `Enum<S>` or
`Decl<S>`; the item must be of that kind and is the first argument. The
declarations the macro returns are added to the module beside the item.
An entry of a derive list that names a trait uses the trait's derive
macro (`macro.derive`). `#[wrap(m)]` or `#[wrap(m(args))]` on a function
uses the macro `m` of `macro.use.subject-mut`. Attributes on one item are
applied in the order written. An attribute on a field, variant or
parameter is never a macro (`macro.attr`).

r[macro.use.subject-mut]
A macro used by `wrap` has the first parameter `f: &mut Fn` and the result
`()` or `Result<(), Error>`. It may assign the function's `body`, and
nothing else: the function's name, signature and contract are not
assignable, and the macro adds no declaration. `f.body` is the body as
written, an `Expr` of the function's result type; it mentions the
function's parameters, so by `macro.template.scope` it is placed only
within the new body. No other declaration type is taken by `&mut`.

r[macro.use.variadic]
A macro's last positional parameter may be written `..xs: ConstArray<X>`.
It takes the remaining positional arguments of a use, of which there may
be none. With `X` an `Expr<T>` they share the type `T`; with `X` an `Expr`
each has its own.

r[macro.use.options]
A macro's last parameter is its options when its type is a struct. The
type must be `Literal` and `Structural`. In a use, the options are given
by `key = value` arguments after all positional ones, each key a field of
the struct and each value a constant expression evaluated where the macro
is used. A field not given takes its value from the struct's `Default`
implementation; a struct without one must have every field given. Options
are never given positionally. Options come after a variadic parameter. In
the arguments of a use, `name = e` at the top level is always an option;
an assignment passed as an expression is written in braces. The arguments
written after a macro's name in `derive` or `wrap` are its options and
nothing else.

r[macro.use.expansion]
A use of a macro means the code it generates, placed where the use is. The
use is accepted exactly when that code is accepted there, and the program
behaves as that code behaves. An argument is evaluated once for each place
it appears in the generated code, in the order of those places. A compiler
may reuse checking done where the macro is declared and check less at a
use, provided that each use checks the actual arguments and every
obligation arising from their interaction with the template, and that
what it checks in place of the expansion preserves the typing, binding,
ownership, permission, control-flow and logical dependencies an argument
can affect or observe. The core generated for a use is checked as any
other core is.

## Derives and data attributes

r[macro.derive]
`derive X using m;` makes the macro `m` the derive macro of the trait `X`.
It is written in the package that declares `X`, and a trait has at most
one. The first parameter of `m` is `Struct<S>`, `Enum<S>` or `Decl<S>` and
its result is `TraitImpl<S, X>` or `Result<TraitImpl<S, X>, Error>`.
`#[derive(X)]` on an item uses `m` on it, and is rejected for a trait with
no derive macro. The classes and `Model`, which the compiler derives, are
not traits with derive macros and are unaffected. Which macro derives a
trait is known from declarations alone. There is no other way to make a
trait derivable.

r[macro.attr]
`#[attr(v)]` on a field, variant, parameter, static or function attaches
the constant `v`, whose type is a declared struct or enum that is
`Literal` and `Structural`. `x.attrs.has<A>()` says whether a value of
type `A` is attached and `x.attrs.get<A>()` gives it. An item may carry at
most one value of a type. `attr` has no other effect.

## Obligations and errors

r[macro.require]
`t.require(X)`, on a `Type` `t`, states that `t` implements the trait or
belongs to the class `X`; `t.require(X, m)` adds the message `m` to the
error if it does not. It gives no value. A use at which a stated condition
does not hold is rejected, at the field or argument whose type it is,
naming the macro. A macro has no way to learn whether a type implements a
trait.

r[macro.require.bounds]
The bounds of a generated implementation for a generic type are those
written in its template. A `require` adds none; it is checked under them.

r[macro.error]
A macro's ordinary code is typed as any function's is. A macro that can
report an error declares the result `Result<T, Error>`, returns `Ok` or
`Err` on every path, and may use `?`. `Error::at(v, m)` is an error with
the message `m` about the value `v`, which is the subject, a part of it,
an attribute or an argument. A use whose macro returns `Err` is rejected;
the compiler reports the error at `v`'s place in the program with `m`, the
macro's name and the use. A macro whose result is not a `Result` does not
return `Err`. An abort while a macro is evaluated is reported as a fault
of the macro.

r[macro.error.atomic]
A use that is rejected has no effect on the program. A declaration its
macro built is not added, and a change its macro made to its subject is
not kept, whether the macro returned `Err`, a requirement failed or
evaluation aborted.

## Names

r[macro.collision]
A name a macro generates must not be the name of an item or member written
in the program or generated by another use, in the same scope. This is
checked for a package after every use of a declaring macro has been
evaluated. The item whose macro generated the name is rejected.

## Rules of the earlier draft that are withdrawn

| Rule | Why |
|---|---|
| `macro.value.sig` | No macro declares a function beside its subject, so a signature is never copied |
| `macro.literal` | The class is `types.class.literal` with `types.class.structural` (RFC 0052) |
| `macro.use.needs` | A macro has no `needs` clause; what generated code needs is checked where it is placed |
| `macro.stage` | Macro code can ask nothing about a type or a body (`macro.value.type`, `macro.use.subject-mut`), so there is nothing left for the rule to forbid |
| `macro.ready` | Replaced by the two kinds of `macro.fn.tier`; there are no rounds |

## Existing rules this chapter would revise

| Rule | Revision |
|---|---|
| `gen.derive` | "It is not a macro and runs no code when the program is compiled" becomes: a derivable trait is one with a derive macro (`macro.derive`). The classes and `Model` are derived by the compiler |
| `gen.derive.impl` | Withdrawn. `derive impl` is not a form of the language |
| `gen.derive.shape`, `gen.derive.shape.borrowed`, `gen.derive.shape.no-mut` | Withdrawn with it: nothing uses the shape types |
| `types.class.derive.compiler` | "no `derive impl` gives one" becomes "no derive macro gives one" |
| `logic.forms` | The sentence "Proverb has no macros" is removed |
| `overview.non-goals` | Macros leave the list |
