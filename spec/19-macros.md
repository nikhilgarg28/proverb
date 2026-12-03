# 19. Macros (proposed)

These rules are proposed by [RFC 0006](../design/rfcs/0006-macros.md). They are
not accepted or implemented. The design, its evidence and an order of work are
in that RFC. Spellings marked there as open (M13) may change.

## Macro functions

r[macro.fn]
`macro fn` declares a macro: a function the compiler runs while it compiles a
program. Outside backticks its body is ordinary code. Code between backticks
is a template: code the macro generates. A macro is not a value. It is used
only in the forms of `macro.use.call`, `macro.use.attribute` and
`macro.derive`; it has no address, is not called at run time and leaves
nothing in the compiled program but the code it generated.

r[macro.fn.code]
The ordinary code of a macro, and every function it calls, is evaluated by the
compiler. It may use integers, `bool`, `str`, lists, options, structs, enums,
closures, local mutation and the values of this chapter. It may not perform
input or output, call a `trusted` or foreign function, or take or hold a
permission. A function called from a macro may be declared in any package.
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
`Variant`, `Param`), its attributes, visibility and span. A tuple struct's
fields are named `"0"`, `"1"` and so on. A declaration value is read-only
except as `macro.use.subject-mut` and `macro.value.generated` state. A
parameter's and a contract entry's `&` or `&mut` is its `mode`; its `ty` is
the type alone.

r[macro.value.code]
`Expr<T>` is an expression of type `T`, `Pat<T>` a pattern for values of type
`T`, and `Type<T>` the type `T`. Each can be placed in a template
(`macro.template.splice`). An `Expr` or `Pat` gives its `span` and its
`source` text. Nothing else about its structure can be read.

r[macro.value.any]
The index `Any` on a value means its type is one the compiler knows and the
macro has not named. It is the default index, so `Expr` is `Expr<Any>`. A
value indexed by a type converts implicitly to the same value indexed by
`Any`. `v.typed<T>()` converts back, giving `None` when the type is not `T`.
`Any` is only an index: no value has it as its type.

r[macro.value.identity]
A value placed in a template keeps its identity. A `Field` or `Variant` is
that member, not a name to be looked up again. A name written in a template
refers to what it means where the macro is declared. A variable a template
declares is a new variable: code passed in as an argument cannot refer to it,
and it does not hide a variable of the same name where the macro is used.

r[macro.value.generated]
A template that declares an item gives a declaration value for it. Its parts
can be read. A type it declares is named through the value: `b.ty`.
`b.add_impl(i)` attaches the implementation `i`, whose self type must be
`b.ty`. Two types declared by templates are different types whatever their
names. A generated declaration takes effect when the macro returns it
(`macro.use.attribute`).

r[macro.value.sig]
`f.sig` is the whole signature of the function `f`: its name, generic
parameters, parameters with their modes, result with its mode, and `needs` and
`gives` with their names and modes. It is opaque. Placed after `fn` in a
template it declares a function with that signature. `f.sig.named(n)` is the
same signature under the name `n`. The fields of `Fn` and `Param` are a
summary for reading; a signature is not built from them.

r[macro.value.type]
A `Type` cannot be matched on and gives no declaration. Code that decides
which items or members a macro generates, their names or their signatures can
ask nothing about a type. Code that generates the inside of a function body
may compare two types for equality and ask a type's size, when neither type
has an open type parameter. The size is that of the compilation target.

## Templates

r[macro.template]
A template is code between backticks. It is an expression of the ordinary code
around it. It is parsed as an expression, a pattern, a type or a declaration,
whichever the type expected of it names, and its value is the corresponding
`Expr`, `Pat`, `Type` or declaration value. A template of which no type is
expected is rejected; a `let` that binds one states its type. A template that
does not parse in its category is rejected where the macro is declared.

r[macro.template.splice]
`$( e )` in a template evaluates the ordinary code `e` when the macro runs and
places its value there. `$name` and `$name.field` abbreviate `$(name)` and
`$(name.field)`. A `str` placed where a name is expected is that name, and
must be an identifier; a constant placed where an expression is expected is a
literal; a `Field` or `Variant` is that member; a `Type` is that type; an
`Expr` or `Pat` is itself; a `Fn` or `Static` placed where an expression is
expected refers to it; a `Trait` in a trait position refers to it. Any other
placement is rejected where the macro is declared.

r[macro.template.for]
A `for` written directly inside `$( .. )` gives the values of its body in
order, one for each element, and they are placed in sequence. An `if` without
`else` written there gives nothing when its condition is false.

r[macro.template.part]
A template for part of a construct (a field of a declaration, an arm of a
`match`, a statement, an entry of a literal) is written only inside the `$( ..
)` whose position gives its category. It is not bound to a variable, stored,
passed or returned.

r[macro.template.scope]
An `Expr` or `Pat` that mentions a variable declared by a template is placed
only within the scope of that declaration. A macro in which it can be placed
elsewhere is rejected where it is declared; a use at which it is placed
elsewhere is rejected.

## Uses

r[macro.use.call]
`name!( args )` uses a macro that has no declaration parameter. The position
of the use must be the one its result names: an expression for `Expr`, a type
for `Type`, a pattern for `Pat`, a module's items for declarations. Each
argument is parsed by its parameter's type: an expression for `Expr`, a
pattern for `Pat`, a type for `Type`, and a constant expression, evaluated
where the macro is used, for any other type. A macro whose result is `Expr<T>`
is checked at a use as a generic function with that signature would be: the
expected type of the use determines `T`, and `T` is the expected type of each
`Expr<T>` argument.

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
A macro's last parameter may be written `..xs: List<X>`. It takes the
remaining arguments of a use, of which there may be none. With `X` an
`Expr<T>` they share the type `T`; with `X` an `Expr` each has its own.

r[macro.use.options]
A parameter of a struct type may be filled, in a use, by `key = value`
arguments naming its fields. A field not named takes the value the struct's
`Default` implementation gives it. A key that is not a field of the struct is
rejected.

r[macro.use.needs]
A macro's `needs` clause names what the code it generates takes from the scope
of each use. A use is rejected where those are not available, as a call to a
function with that clause would be.

r[macro.use.expansion]
A use of a macro means the code it generates, placed where the use is. The use
is accepted exactly when that code is accepted there, and the program behaves
as that code behaves. An argument is evaluated once for each place it appears
in the generated code, in the order of those places. A compiler may establish
part of this when the macro is declared and check less at a use, provided
every use it accepts is one whose generated code is accepted. The core
generated for a use is checked as any other core is.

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
`t.require(X)` on a `Type`, `e.require(X)` on an `Expr`, `d.require_fields(X)`
on a declaration and `fs.require_all(X)` on a list of fields state that the
type, the expression's type, the type of every field, or the type of each
listed field implements the trait or belongs to the class `X`. Each gives no
value. A use at which a stated condition does not hold is rejected, at the
field or argument concerned. A macro has no way to learn whether a type
implements a trait.

r[macro.require.bounds]
The bounds of a generated implementation for a generic type are those written
in its template. A `require` adds none; it is checked under them.

r[macro.error]
A macro's ordinary code is typed as any function's is. A macro that can report
an error declares the result `Result<T, Error>`, returns `Ok` or `Err` on
every path, and may use `?`. A use whose macro returns `Err(e)` is rejected
with `e`'s message at `e`'s span. A macro whose result is not a `Result` does
not return `Err`. An abort while a macro is evaluated is reported as a fault
of the macro.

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
on any other item. A macro in which they could is rejected where it is
declared, or at the use.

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
for a package after every macro that can run has run. The item whose macro
generated the name is rejected.
