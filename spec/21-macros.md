# 19. Macros (proposed)

These rules are proposed by [RFC 0016](../design/rfcs/0016-macros.md). They are
not accepted or implemented. The design, its evidence and an order of work are
in that RFC.

## Macro functions

r[macro.fn]
`macro fn` declares a macro: a function the compiler runs while it compiles a
program. Outside backticks its body is ordinary code. Code between backticks
is a template: code the macro generates. A macro is not a value. It is used in
the forms of `macro.use.call`, `macro.use.attribute` and `macro.derive`, and
the ordinary code of another macro may call it as a function. Such a call
gives the macro's result as a value and adds nothing to the program by itself;
the `require`s it states are obligations of the use being evaluated, and an
`Err` it returns is a value its caller handles or returns. A macro has no
address, is not called at run time and leaves nothing in the compiled program
but the code it generated. The types a macro works with (`Struct`, `Expr`,
`Var`, `ConstArray` and the others of this chapter) are declared by the
compiler in the module `macros`.

r[macro.fn.code]
The ordinary code of a macro, and every function it calls, is evaluated by the
compiler. It may use integers, `bool`, `str`, `ConstArray`, options, structs,
enums, closures, local mutation and the values of this chapter. It may not
perform input or output, call a `trusted` or foreign function, or take or hold
a permission. A function called from a macro may be declared in any package.
Evaluation is bounded; a use whose evaluation exceeds the bound is rejected at
that use.

r[macro.fn.no-macro]
A macro does not declare a macro. `macro fn` is not permitted inside a
function body or inside a template.

## Values

r[macro.value.decl]
A declaration value describes an item of the program: `Struct`, `Enum`, `Fn`,
`Trait`, `Impl`, `TraitImpl` or `Static`, and `Decl`, which is any of them.
Its fields give the item's name, its parts in declaration order (`Field`,
`Variant`, `Param`), its attributes and its visibility. A tuple struct's
fields are named `"0"`, `"1"` and so on. A declaration value is read-only
except as `macro.use.subject-mut` and `macro.value.generated` state. A
parameter's `&` or `&mut` is its `mode`; its `ty` is the type alone.
`v.bind()` on a variant gives a pattern for it, `pat`, and one expression for
each field it binds, `fields`, each of that field's type.

r[macro.value.code]
`Expr<T>` is an expression of type `T`, `Pat<T>` a pattern for values of type
`T`, `Type<T>` the type `T`, and `Prop` a proposition. Each can be placed in a
template (`macro.template.splice`). An `Expr` gives its `source` text and its
type, `ty`; a `Pat` its `source`. Nothing else about the structure of code can
be read.

r[macro.value.any]
The index `Any` on a value means its type is one the compiler knows and the
macro has not named. It is the default index, so `Expr` is `Expr<Any>`. A
value indexed by a type converts implicitly to the same value indexed by
`Any`. `v.typed<T>()` converts back, giving `None` when the type is not `T`.
`Any` is only an index: no value has it as its type.

r[macro.value.identity]
A value placed in a template keeps its identity. A `Field` or `Variant` placed
where a member or constructor is expected is that member of its own type, not
a name looked up again. A name written in a template refers to what it means
where the macro is declared. A variable a template declares is a new variable:
code passed in as an argument cannot refer to it, and it does not hide a
variable of the same name where the macro is used, except as `macro.value.var`
states for an exposed variable.

r[macro.value.var]
`Var<T>` is a variable a macro creates for its templates, of type `T`.
`Var::new(n)` creates one that only the macro's templates can refer to; `n` is
its name in messages and in printed expansions. `Var::exposed(n)` creates one
that argument code placed within its scope can also refer to by the name `n`;
a name in such code is resolved to an exposed variable in scope where the code
is placed before it is resolved where the macro is used. `Var::receiver()`
creates the receiver of a method. Placed in a binding position, a variable is
declared there, with its type; placed elsewhere, it refers to that
declaration. A `Var<Any>` takes its type from the position that declares it. A
variable placed where it is not declared is rejected.

r[macro.value.generated]
A template that declares an item gives a declaration value for it. Its parts
can be read. A type it declares is named through the value: `b.ty`.
`b.add_impl(i)` attaches the implementation `i`, whose self type must be
`b.ty`. A generated declaration takes effect when the macro returns it
(`macro.use.attribute`).

r[macro.value.sig]
`f.sig` is the whole signature of the function `f`: its name, generic
parameters, parameters with their modes, result with its mode, and `needs` and
`gives` with their names and modes. It is opaque. Placed after `fn` in a
template it declares a function with that signature. `f.sig.named(n)` is the
same signature under the name `n`, with new parameter variables, `params`;
`s.args()` places those variables as the arguments of a call, each with its
mode. A function's `body` mentions its own parameters, so by
`macro.template.scope` it is placed only within that function.

r[macro.value.type]
A `Type` cannot be matched on and gives no declaration. Code that decides
which items or members a macro generates, their names or their signatures can
ask nothing about a type. Code that generates the inside of a function body
may compare two types for equality and ask a type's size, when neither type
has an open type parameter. The size is that of the compilation target.

r[macro.value.array]
`ConstArray<T>` is the sequence of macro code: immutable, with value
semantics, of any value of this chapter. `s.fields`, `e.variants`, `f.params`
and a variadic parameter are `ConstArray`s. It has `len`, `is_empty`,
indexing, iteration, `map`, `filter`, `zip`, `concat` and `sum`; each gives a
new array. It exists only in macro code.

r[macro.literal]
`Literal` is a class of types. Its members are `bool`, the integer types,
`str`, `()`, tuples, `Option` and `ConstArray` of members, and a struct or
enum that declares `Literal` in its `#[derive(..)]` and whose fields are all
members. Equality of a `Literal` value is structural. A value of a `Literal`
type can be written as a literal, and is placed as one in a template. A type
with a field of another type, a floating-point type, a permission or a linear
type is not `Literal`; declaring it so is rejected. The compiler derives the
class and checks its fields, as `types.class.derive.compiler` states.

## Templates

r[macro.template]
A template is code between backticks. It is an expression of the ordinary code
around it. It is parsed as an expression, a pattern, a type, a proposition, a
declaration or a fragment (`macro.template.fragment`), whichever the type
expected of it names, and its value is of that type. A template of which no
type is expected is rejected; a `let` that binds one states its type. A
template that does not parse in its category is rejected where the macro is
declared.

r[macro.template.splice]
`$( e )` in a template evaluates the ordinary code `e` when the macro runs and
places its value there. `$x`, where `x` is an identifier, abbreviates `$(x)`;
anything longer is written with parentheses. A `str` placed where a name is
expected is that name, and must be an identifier; a value of a `Literal` type
placed where an expression is expected is the literal that builds it; a
`Field` or `Variant` placed where a member or constructor is expected is that
member; a `Type` is that type; an `Expr`, `Pat` or `Prop` is itself; a `Var`
is that variable; a fragment sequence is its fragments in order; a `Fn` or
`Static` placed where an expression is expected refers to it; a `Trait` in a
trait position refers to it. Any other placement is rejected where the macro
is declared.

r[macro.template.fragment]
A fragment is a template for one entry of a repeated position of the grammar:
a field of a struct, a field of a struct expression, a variant, a match arm, a
statement, an item, an element of an array or tuple, a parameter, an argument,
a generic parameter or argument, or a `where` bound. The sequence types for
these positions are, in that order, `Fields`, `Inits`, `Variants`, `Arms`,
`Stmts`, `Items`, `Elems`, `Params`, `Args`, `Generics` and `Bounds`. An empty
template of that type is the empty sequence, and `q += t` appends the fragment
`t`. A fragment includes its separator. A fragment is checked where it is
written, and a sequence placed in a position of its kind gives its fragments
there in order.

r[macro.template.scope]
Code that mentions a variable a template declares, or a `Var` declared in a
template, is placed only within the scope of that declaration. A macro is
rejected where it is declared when such code is bound to a variable declared
outside that scope, or returned from a function, so that it could be placed
outside it. A use at which such code is placed outside its scope is rejected.
A compiler need not check placements at a use for a macro of which the first
check shows that no such code can leave its scope.

## Uses

r[macro.use.params]
Each parameter of a macro after its subject has as its type a code value
(`Expr<T>`, `Pat<T>`, `Type<T>` or `Prop`), a `Literal` type, or a
`ConstArray` of either. The last parameter may instead be the options of
`macro.use.options`. A macro with another parameter type is rejected where it
is declared.

r[macro.use.call]
`name!( args )` uses a macro that has no declaration parameter. The position
of the use must be the one its result names: an expression for `Expr`, a type
for `Type`, a pattern for `Pat`, a module's items for declarations. Each
positional argument is parsed by its parameter's type: an expression for
`Expr`, a pattern for `Pat`, a type for `Type`, a proposition for `Prop`, and
a constant expression, evaluated where the macro is used, for a `Literal`
type. A macro whose result is `Expr<T>` is checked at a use as a generic
function with that signature would be: the expected type of the use determines
`T`, and `T` is the expected type of each `Expr<T>` argument. A macro's result
names its type: a result of `Expr`, which is `Expr<Any>`, is rejected where
the macro is declared.

r[macro.use.attribute]
`#[name( args )]` on an item uses a macro whose first parameter is a
declaration type; the item must be of that kind, and is the first argument.
The declarations the macro returns are added to the module beside the item.
Attributes on one item are applied in the order written. An attribute on a
field, variant or parameter is never a macro (`macro.attr`).

r[macro.use.subject-mut]
A macro whose first parameter is `&mut Fn` may assign the function's `body`.
The function's name, signature and contract are not assignable. No other
declaration type is taken by `&mut`. Macros that do not take their subject by
`&mut` give the same result in any order.

r[macro.use.variadic]
A macro's last positional parameter may be written `..xs: ConstArray<X>`. It
takes the remaining positional arguments of a use, of which there may be none.
With `X` an `Expr<T>` they share the type `T`; with `X` an `Expr` each has its
own.

r[macro.use.options]
A macro's last parameter is its options when its type is a struct. The type
must be `Literal`. In a use, the options are given by `key = value` arguments
after all positional ones, each key a field of the struct and each value a
constant expression evaluated where the macro is used. A field not given takes
its value from the struct's `Default` implementation; a struct without one
must have every field given. Options are never given positionally. Options
come after a variadic parameter. In the arguments of a use, `name = e` at the
top level is always an option; an assignment passed as an expression is
written in braces.

r[macro.use.needs]
A macro's `needs` clause names what the code it generates takes from the scope
of each use. A use is rejected where those are not available, as a call to a
function with that clause would be.

r[macro.use.expansion]
A use of a macro means the code it generates, placed where the use is. The use
is accepted exactly when that code is accepted there, and the program behaves
as that code behaves. An argument is evaluated once for each place it appears
in the generated code, in the order of those places. A compiler may reuse
checking done where the macro is declared and check less at a use, provided
that each use checks the actual arguments and every obligation arising from
their interaction with the template, that what it checks in place of the
expansion conservatively preserves the typing, binding, ownership, permission,
control-flow and logical dependencies an argument can affect or observe, and
that any use it cannot so summarize it checks by expansion. The core generated
for a use is checked as any other core is.

## Derives and data attributes

r[macro.derive]
`derive X using m;` makes the macro `m` the derive macro of the trait `X`. It
is written in the package that declares `X`, and a trait has at most one. The
first parameter of `m` is `Struct<S>`, `Enum<S>` or `Decl<S>` and its result
is `TraitImpl<S, X>` or `Result<TraitImpl<S, X>, Error>`. `#[derive(X)]` on an
item uses `m` on it, and is rejected for a trait with no derive macro. The
classes and `Model`, which the compiler derives, are not traits with derive
macros and are unaffected. Which macro derives a trait is known from
declarations alone.

r[macro.attr]
`#[attr(v)]` on a field, variant, parameter, static or function attaches the
constant `v`, whose type is a declared struct or enum. `x.attrs.has<A>()` says
whether a value of type `A` is attached and `x.attrs.get<A>()` gives it. An
item may carry at most one value of a type. `attr` has no other effect.

## Obligations and errors

r[macro.require]
`t.require(X)`, on a `Type` `t`, states that `t` implements the trait or
belongs to the class `X`; `t.require(X, m)` adds the message `m` to the error
if it does not. It gives no value. A use at which a stated condition does not
hold is rejected, at the field or argument whose type it is, naming the macro.
A macro has no way to learn whether a type implements a trait.

r[macro.require.bounds]
The bounds of a generated implementation for a generic type are those written
in its template. A `require` adds none; it is checked under them.

r[macro.error]
A macro's ordinary code is typed as any function's is. A macro that can report
an error declares the result `Result<T, Error>`, returns `Ok` or `Err` on
every path, and may use `?`. `Error::at(v, m)` is an error with the message
`m` about the value `v`, which is the subject, a part of it, an attribute or
an argument. A use whose macro returns `Err` is rejected; the compiler reports
the error at `v`'s place in the program with `m`, the macro's name and the
use. A macro whose result is not a `Result` does not return `Err`. An abort
while a macro is evaluated is reported as a fault of the macro.

r[macro.error.atomic]
A use that is rejected has no effect on the program. A declaration its macro
built is not added, and a change its macro made to its subject is not kept,
whether the macro returned `Err`, a requirement failed or evaluation aborted.

## Generation, order and names

r[macro.stage]
Which items and members a use of a macro generates, their names, their
signatures and the heads of generated implementations depend only on the item
the macro is applied to, as written, the arguments of the use, and the
ordinary code evaluated. They do not depend on the resolution of any type, on
the body or source text of any function, on whether a trait is implemented, or
on any other item. A use of a macro in which they would is rejected.

r[macro.ready]
A macro may be used in the module and package that declare it. Its ordinary
code, and the functions that code calls, are checked before the uses of the
macro are. A macro whose ordinary code mentions only names written in the
program can run. A macro whose ordinary code mentions a generated name can run
once an item all of whose macros can run generates that name. A use of a macro
that cannot run is rejected.

r[macro.collision]
A name a macro generates must not be the name of an item or member written in
the program or generated by another use, in the same scope. This is checked
for a package after every macro that can run has run, and it is checked
whether or not a macro could run. The item whose macro generated the name is
rejected.
