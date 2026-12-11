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

Only a macro is code of this kind. A template, and every item of
`std::macros`, may be written or named only in the signature and body of
a `macro fn`; a `use` that imports them is allowed in any module. A helper that needs them is itself a `macro fn`, and a
`macro fn` is called as a function only from the ordinary code of a
`macro fn`. So no code that runs when the program runs can reach them.

```
macro fn setter(name: Static<str>) -> Static<str> { concat("with_", name) }   // accept
fn setter(name: Static<str>) -> Static<str> { concat("with_", name) }         // reject: macro.fn
fn main() { let s = setter("x"); }      // reject: a `macro fn` is not called at run time
```

A macro is visible as a function is: `pub` exports it, and `use` imports
it. It is in the namespace of functions; an entry of a derive list that
could name both a trait and a macro is rejected as ambiguous. A name
written in a template means what it means where the macro is declared
(`macro.value.identity`), so a template may refer to a private item of
the macro's own module, and that code stays valid where the macro is
used in another module or package. A package exports its macros with
their checked templates.

r[macro.fn.code]
The ordinary code of a macro, and every function it calls, is evaluated by
the compiler. It may use integers, `bool`, `Static<str>`, arrays, options,
structs, enums, closures, local mutation and the values of this chapter.
It may not perform input or output, call a `trusted` or foreign function,
or take or hold a permission. An ordinary `fn` called from a macro may be
declared in any package; it is an ordinary function, and so uses nothing
of this chapter. `std::macros::concat(a, b)` gives the text of `a`
followed by `b` as a `Static<str>`; it is how a macro computes a name,
and its result is in the compiled program only where a template places
it. `==` on a value of a `Structural` type is evaluated by comparing the
parts; no implementation is run for it. A type parameter of a macro is
written only as the index of a type of this chapter and inside
templates: the ordinary code cannot ask its size, call a function of it
or branch on it. Evaluation of one use is bounded at ten million steps,
256 MiB of values and 512 nested calls; a use that exceeds a bound is
rejected at that use, naming the bound. A step is counted for each call
entered, for each iteration of a loop, and for each scalar that an
operation on a whole struct, enum or array touches: a copy of the value,
a comparison of two, an array of one repeated value, or a `concat`. The
bytes of values are the sizes of the local variables of the calls in
progress. A call is nested while it has not returned.

r[macro.fn.no-macro]
A macro does not declare a macro. `macro fn` is not permitted inside a
function body or inside a template.

r[macro.fn.tier]
A macro whose result is a declaration value, `Items` or a `Type`, or a
`Result` of one, is a *declaring* macro: its uses add declarations to the
program or stand in signatures. A macro whose result is an `Expr` or a
`Pat`, or that changes a function's body (`macro.use.subject-mut`), is an
*expression* macro. A `macro fn` with any other result has no use form;
it is a helper, and is held to the rules of each macro that calls it.

The ordinary code of a declaring macro, its templates, and the functions
and macros that code calls may name only declarations written in the
program and declarations of other packages. They may not name a
declaration a macro generates in the same package, nor rely on an
implementation one generates, nor name a written declaration whose
signature names one. An expression macro may name any declaration. A
template of a declaring macro contains no `name!(..)` use of a macro. It
may write `#[derive(..)]` on a type it declares
(`macro.derive.generated`) and `#[wrap(..)]` on a function it declares.
A template of an expression macro may contain `name!(..)` uses of
expression macros; it contains no `derive` or `wrap` attribute and
declares no implementation.

A package is compiled in this order:

1. the declarations written in the program are resolved;
2. declaring macros, the helpers and functions they call, and the
   constant arguments of their uses (`macro.use.const`) are checked
   against the written declarations alone;
3. every use of a declaring macro is evaluated; the result of a use does
   not depend on the order of evaluation, and uses may be evaluated at
   the same time;
4. the generated declarations are merged, their names are checked
   (`macro.collision`) and every stated requirement is checked
   (`macro.require`);
5. everything else is checked, expression macros among it, and each use
   of an expression macro is evaluated where the code around it is
   checked.

A declaring macro that names something not available in step 2 is
rejected where it is declared. The message is given after step 4, so
that it can say whether the name is one a macro generates or one that
does not exist.

```
macro fn first<S>(s: Struct<S>) -> Struct {
    let probe: BSecond = BSecond {};        // reject: `BSecond` is generated by `second`
    `struct $(concat(s.name, "First")) {}`
}
```

## Values

r[macro.value.decl]
A declaration value describes an item of the program: `Struct<S>`,
`Enum<S>`, and `Decl<S>`, which is either; `Fn`, a function; and
`TraitImpl<S, X>` and `Impl<S>`, implementations a template declares. Its
fields give the item's name, its parts in declaration order (`Field<S>`,
`Variant<S>`, `Param`), its attributes and its visibility. A tuple
struct's fields are named `"0"`, `"1"` and so on. A declaration value is
read-only except as `macro.use.subject-mut` states. A parameter's `&` or
`&mut` is its `mode`, a value of the enum `Mode { Value, Ref, RefMut }`;
its `ty` is the type alone. `s.generics` is the generic parameters of the
subject as a `Generics` sequence, with the bounds written on them; in a
template `S` is the subject's type with those parameters as its
arguments. `v.bind()` on a variant
gives a pattern for it, `pat`, and one expression for each field it binds,
`fields`, each of that field's type.

r[macro.value.code]
`Expr<T>` is an expression of type `T`, `Pat<T>` a pattern for values of
type `T`, and `Type<T>` the type `T`. A proposition is an `Expr<Prop>`. A
proof a macro writes is an `Expr` placed where a proof is expected; what
it proves is checked where it is placed (`macro.template.proof`). Each
can be placed in a template (`macro.template.splice`). An `Expr` that is
an argument of a use gives its `source` text: the text from the start of
its first token to the end of its last, with the white space and comments
between tokens as written and none before or after. The text is a
`Static<str>` and can be compared as any is, so a macro can tell two
spellings of one expression apart. Nothing else about code can be read:
not its structure, and not its type.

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
Control flow in an argument belongs to the use in the same way: its
`return`, `?`, `break` and `continue` leave what encloses the use. A
template that places an argument inside a loop or closure of its own
does not capture them; an argument that contains one is rejected at a
use where the template places it inside a closure, and its `break` or
`continue` passes through a loop the template wrote. The receiver of a
generated method may be a `Var` (`macro.value.var`). `self` written in
a template is the keyword: it is the receiver of the method that
encloses it where the code is placed.

r[macro.value.var]
`Var<T>` is a variable a macro creates for its templates, of type `T`.
`Var::new(n)` creates one that only the macro's templates can refer to;
`n` is its name in messages and in printed expansions. `Var::receiver()`
creates the receiver of a method. Placed in a binding position, a variable
is declared there, with its type; placed elsewhere, it refers to that
declaration. A `Var<Any>` takes its type from the position that declares
it. A variable placed where it is not declared is rejected.

r[macro.value.generated]
A template that declares an item gives a declaration value for it: a
`Struct`, an `Enum`, a `Fn`, an `Impl` or a `TraitImpl`. A template that
declares one field, variant or method gives a `Field`, a `Variant` or a
`Fn`, which is also the fragment that declares it. Its parts can be read.
What a macro generates is referred to through these values and in no
other way (`macro.template.splice`): a type by `b.ty`, a field or variant
by placing its value where a member or constructor is expected, a
function or method by placing its `Fn` where the callee is expected. A
generated declaration takes effect when a declaring macro returns it
(`macro.use.attribute`, `macro.use.call`).

```
let slot: Field = `$(f.name): Option<$(f.ty)>`;        // declares the field
fields += slot;
setters += `fn $(concat("with_", f.name))(mut $me, v: $(f.ty)) -> Self {
    $me.$slot = Some(v);                               // accept: the field just made
    $me
}`;
// $me.$(f.name) = Some(v);                            // reject: macro.template.splice
```

r[macro.value.type]
A `Type` is placed in a template and passed to `require`
(`macro.require`). It cannot be matched on, compared with another type or
asked for its size, and it gives no declaration. So nothing a macro
generates depends on what a type is.

r[macro.value.trait]
A `Trait` refers to a trait or a class. It is placed in a template where
a trait is written, in a derive list or a bound, and it is passed to
`require`. Like a `Type` it is opaque: it cannot be compared, a macro
cannot ask what it contains, and it gives a template no members.
Members come only from a trait the macro names itself
(`macro.template.opaque`). A `ConstArray<Trait>` placed in a derive list
gives its entries there in order.

r[macro.value.array]
`ConstArray<T>` is the sequence of macro code: immutable, with value
semantics, of values of this chapter or of a type that is `Literal` and
`Structural`. `s.fields`, `e.variants`, `f.params`
and a variadic parameter are `ConstArray`s. It has `len`, `is_empty`,
indexing, iteration, `rev`, `map`, `filter`, `zip` and `concat`; each gives
a new array. It exists only in macro code.

## Templates

r[macro.template]
A template is code between backticks. It is an expression of the ordinary
code around it. It is parsed as an expression, a pattern, a type, a
declaration or a fragment (`macro.template.fragment`), whichever the type
expected of it names, and its value is of that type. The type expected is
read from the source, by its name as written, so that a template is parsed
when its file is: a template stands as the result of a macro whose result
type is written, as the value of a `let` that states its type, or on the
right of `=` or `+=` to a local whose `let` states its type. The name
written is the name `std::macros` gives the type: an import does not
rename one of these types, and a name that does not refer to the
`std::macros` type is rejected. A template anywhere else, an argument of a
call among them, is rejected: a `let` that states its type binds it first.
A template that does not parse in its category is rejected where the
macro is declared.

r[macro.template.leave]
A template does not leave the function of a use. `return` and `?` in a
template are rejected where the macro is declared, and so are a `break`
and a `continue` that no loop of the template itself encloses. A template
is checked once, where the macro is declared, and the function of a use
is not known there. An argument is the code of the use and leaves what
encloses the use (`macro.value.identity`).

r[macro.template.splice]
`$( e )` in a template evaluates the ordinary code `e` when the macro runs
and places its value there. `$x`, where `x` is an identifier, abbreviates
`$(x)`; anything longer is written with parentheses. A `Static<str>`
placed where a declaration introduces a name (of an item, a field, a
variant or a method) is that name, and must be an identifier. Text
introduces a name and never looks one up: a `Static<str>` placed where a
name is used, as a member after a dot, a type, a path, a callee, or a
field of a struct expression or pattern, is rejected where the macro is
declared. A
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

r[macro.template.opaque]
Where a macro is declared, every name in its templates is resolved and
every expression in them is typed. The subject's type `S`, the type of a
`Field<S>` or of a field a variant binds, the type of an `Expr`, `Pat`
or `Var` indexed by `Any`, and a type parameter of the macro are opaque
there, as an unbounded type parameter is in a generic function. A value
of an opaque type may be moved, borrowed, stored, passed where that same
type is expected, and its type written with `$(f.ty)`. A member of it,
an operator on it, and a second use of it by value are available only
through a trait or class the macro has required of its type
(`macro.require`): a requirement makes the members of that trait
available as a bound on a type parameter would, in the templates written
after it in the same block of the macro's code. Anything else is rejected
where the macro is declared. At a use no name of a template is resolved
again and no expression of one is typed again; the use checks the stated
requirements, the arguments (`macro.use.call`) and the assembled code
(`macro.use.expansion`). A written proof is the one exception: it is
checked where it is placed (`macro.template.proof`).

r[macro.model.derived]
`DerivedModel` is a class in `std::class`. A type has it exactly when
its implementation of `Model` is the one `#[derive(Model)]` generates,
so that the model of a value is built from the models of its fields, or
of the fields of its variant. The compiler gives the class with that
implementation. It has no members and proves nothing more; an
implementation of it written in a program is rejected, and a type whose
`Model` is written by hand does not have it. A template may open the
model of a value of an opaque type into the models of its fields
(`unfold!` of its model or of a relation on it) only after the macro has
required `DerivedModel` of that type; without the requirement the
template is rejected where the macro is declared. A derive macro whose
proofs speak of the subject's model field by field therefore states
`s.ty.require(DerivedModel)`, and a use on a type with a hand-written
model is rejected at the derive entry as an unmet requirement
(`macro.require`).

```
macro fn same<S>(s: Struct<S>) -> TraitImpl<S, Same> {
    s.ty.require(DerivedModel);
    ..  // templates may now write `unfold!($me == $other)`
}

#[derive(Same)]          // reject: `Meters` does not have the derived model
struct Meters { raw: u32 }
impl Model for Meters { .. }
```

```
for f in s.fields {
    inits += `$f: $me.$f,`;                        // accept: a move
    f.ty.require(Clone);
    copies += `$f: $me.$f.clone(),`;               // accept: `Clone::clone`, resolved here
    sizes += `total += $me.$f.len();`;             // reject: nothing required gives `len`
}
```

r[macro.template.scope]
Code that mentions a `Var`, a variable a template declares, or a
parameter of a wrapped function (through `f.body`) is placed only within
the scope of that declaration. A use at which such code is placed outside
that scope is rejected, and reported as a fault of the macro
(`macro.error`). A compiler may establish where the macro is declared
that no use can do so, and then checks nothing at a use.

r[macro.template.proof]
The declarations a declaring macro generates leave no proof to be found.
Each obligation of a generated declaration is met in one of two ways: it
does not depend on the subject or the arguments, and is proved where the
macro is declared; or a template writes its proof, as an expression of
proof type. A written proof may call logic functions, which are checked
where they are declared, and may be built up by the macro's ordinary code
as any `Expr` is. At a use the compiler checks the proof the macro
assembled. It finds no proof there, except that a proposition is met by
a fact in scope that states it: the two are the same expression once the
macro's values are placed, up to the names of bound variables. A written
proof is built from calls of logic functions, facts in scope and the
proof forms of chapter 5 that involve no search; `prove!(P)` in a
written proof is met only by such a fact. A use at which the
assembled proof does not check is rejected and reported as a fault of
the macro, as an abort is (`macro.error`). In the code an expression macro generates, an
obligation that mentions an argument's code is met at the use, as it
would be for the same code written there.

## Uses

r[macro.use.params]
Each parameter of a macro that has a use form, after its subject, has as
its type `Expr<T>`, a type that is `Literal` and `Structural`, or a
`ConstArray` of either. A macro with a subject may also have one
parameter of type `ConstArray<Trait>`, filled as
`macro.derive.generated` says. A type parameter of a macro may carry bounds;
they are requirements of each use (`macro.require`). The
last parameter may instead be the options of `macro.use.options`. A macro
with another parameter type is rejected where it is declared.

r[macro.use.call]
`name!( args )` uses a macro that has no subject. The position of the use
must be the one its result names: an expression or a statement for
`Expr`, a type for `Type`, a pattern for `Pat`, a module's items for
`Items` or a declaration value. Every positional argument is parsed as an
expression. An argument for an `Expr` parameter is code; an argument for
a `Literal` parameter is a constant argument (`macro.use.const`). A macro
whose result is `Expr<T>` is checked at a use as a generic function with
that signature would be: the expected type of the use determines `T`,
and `T` is the expected type of each `Expr<T>` argument; with no expected
type, `T` is inferred from the arguments as it is for a call, and a use
that leaves it undetermined is rejected. A macro's result names its type: a result of `Expr`, which is
`Expr<Any>`, is rejected where the macro is declared.

r[macro.use.attribute]
A macro with a subject is used by one of two attributes, and by no other.
`#[derive(m)]` or `#[derive(m(args))]` on a struct or enum uses the
declaring macro `m`, whose first parameter is `Struct<S>`, `Enum<S>` or
`Decl<S>`; the item must be of that kind and is the first argument. The
declarations the macro returns are added to the module beside the item.
An entry of a derive list that names a trait uses the trait's derive
macro (`macro.derive`). `#[wrap(m)]` or `#[wrap(m(args))]` on a function
uses the macro `m` of `macro.use.subject-mut`. Every attribute written on
an item is visible to every macro used on it, wherever it is written.
The uses of declaring macros on one item do not depend on their order.
An attribute on a field, variant or parameter is never a macro
(`macro.attr`).

r[macro.use.subject-mut]
A macro used by `wrap` has the first parameter `f: &mut Fn` and the result
`()` or `Result<(), Error>`. It may assign the function's `body`, and
nothing else: the function's name, signature and contract are not
assignable, and the macro adds no declaration. `f.body` is the body as
written, an `Expr` of the function's result type; it mentions the
function's parameters, so by `macro.template.scope` it is placed only
within the new body. No other declaration type is taken by `&mut`.

`wrap` is written on a function that has a body and is neither `trusted`
nor a `logic fn`: a free function, a method of an implementation, a
default method of a trait, or a defined `extern fn`. It is rejected on a
`trusted` function, a `logic fn` and a declaration with no body. The new
body is checked as the written one would be, against the same signature
and contract and under the same rules; for a defined `extern fn` those
include [trust.abi.definition](11-trust-and-c.md). With two `wrap`
attributes on one function the first written is the outer one: the
second is applied to the written body, and the first to the result.

```
#[wrap(traced)] fn one() -> u32 { 1u32 }                         // accept
#[wrap(traced)] extern fn on_event(code: u32) -> u32 { code }    // accept
#[wrap(traced)] logic fn double(n: Nat) -> Nat { n + n }         // reject: macro.use.subject-mut
```

r[macro.use.variadic]
A macro's last positional parameter may be written `..xs: ConstArray<X>`.
It takes the remaining positional arguments of a use, of which there may
be none. With `X` an `Expr<T>` they share the type `T`; with `X` an `Expr`
each has its own.

r[macro.use.options]
A macro's last parameter is its options when its type is a struct. The
type must be `Literal` and `Structural`. In a use, the options are given
by `key = value` arguments after all positional ones, each key a field of
the struct and each value a constant argument (`macro.use.const`). A field
whose type is `Option<T>` may be left out, and is then `None`; a value
given for it is written as the `T`. Every other field must be given. No
code of the program runs to build the options. Options are never given
positionally. Options come after a variadic parameter. In
the arguments of a use, `name = e` at the top level is always an option;
an assignment passed as an expression is written in braces. The arguments
written after a macro's name in `derive` or `wrap` are its options and
nothing else.

r[macro.use.const]
A constant argument of a use, an option's value and the value of
`#[attr(v)]` are constant expressions ([const.expr](03-values-and-places.md))
with two limits, stated over the code its evaluation reaches: the
expression itself, the initializers of the constants it names and the
bodies of the functions it calls, and so on through what those reach.
That code contains no `size_of` and no `align_of`, and names no
declaration a macro generates. So they are evaluated before any use of a
declaring macro, from the written program alone, and a macro learns
nothing about a type through its arguments.

```
fn header_slots() -> usize { size_of<Header>() }

#[derive(getters(prefix = "get_"))]                 // accept
#[derive(table(slots = size_of<Header>()))]         // reject: macro.use.const
#[derive(table(slots = header_slots()))]            // reject: macro.use.const, through the call
```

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
no derive macro. `#[derive(X(args))]` gives `args` to `m` as its options.
The classes and `Model`, which the compiler derives, are
not traits with derive macros and are unaffected. Which macro derives a
trait is known from declarations alone. There is no other way to make a
trait derivable.

r[macro.derive.generated]
A template of a declaring macro may write `#[derive(..)]` on a struct or
enum it declares. The entries are traits, classes and macros the macro
names, and `ConstArray<Trait>` values. When the template gives its
declaration value, each entry that has a derive macro is used on that
value, as part of the same use: its result is returned with the
declaration, the requirements it states are obligations of the use, and
no other use is consulted. Where the macro is declared, an entry the
macro names is checked to have a derive macro for that kind of item, and
the generated type is known to implement it, so the template may use its
members on values of that type.

The user of a macro chooses further derives with a nested `derive(..)`
among the macro's arguments: `#[derive(m(derive(A, B), k = v))]`. Each
entry is a path to a trait or class, resolved where the use is written,
and the list fills the macro's parameter of type `ConstArray<Trait>`,
which is empty when no `derive(..)` is given. A macro with no such
parameter is rejected for a use that gives one. `Model` with
`#[model(derive(..))]` is this form for the model type the compiler
generates.

A chosen entry that has no derive macro for the kind of item, whose
derive macro rejects the generated type, or whose requirement is not
met, is an error at that entry in the use, naming the macro that
generated the type. An entry that names a trait the generated type
already derives is an error at that entry, as two implementations of one
trait for one type are.

```
macro fn builder<S>(s: Struct<S>, derive: ConstArray<Trait>) -> Items {
    ..
    let b: Struct = `#[derive(Clone, $derive)] struct $(concat(s.name, "Builder")) { $fields }`;
    ..
}

#[derive(builder(derive(Debug)))]  struct A { x: u32 }      // accept
#[derive(builder(derive(Clone)))]  struct B { x: u32 }      // reject: `builder` already derives `Clone`
```

r[macro.attr]
`#[attr(v)]` on a field, variant, parameter, static or function attaches
the constant `v`, whose type is a declared struct or enum that is
`Literal` and `Structural`. `x.attrs.has<A>()` says whether a value of
type `A` is attached and `x.attrs.get<A>()` gives it. An item may carry at
most one value of a type. `attr` has no other effect.

## Obligations and errors

r[macro.require]
`t.require(X)`, on a `Type` `t`, states that `t` implements the trait or
belongs to the class `X`, which is written as a name or is a `Trait`
value; `t.require(X, m)` adds the message `m` to the
error if it does not. `e.require(X)` on an `Expr` states it of the
expression's type, which the macro cannot otherwise name. It gives no
value. Where the macro is declared, a requirement makes the members of
`X` available on values of that type (`macro.template.opaque`). The
requirements of a package's declaring uses are checked together, after
their results are merged, against the implementations written and
generated; an implementation counts from its header, so two types whose
derived implementations require each other are accepted. A use at which
a stated condition does not hold is rejected, at the field or argument
whose type it is, naming the macro. A macro has no way to learn whether
a type implements a trait.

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

## Existing rules this chapter would revise

| Rule | Revision |
|---|---|
| `gen.derive` | "It is not a macro and runs no code when the program is compiled" becomes: a derivable trait is one with a derive macro (`macro.derive`). The classes and `Model` are derived by the compiler |
| `gen.derive.impl` | Withdrawn. `derive impl` is not a form of the language |
| `gen.derive.shape`, `gen.derive.shape.borrowed`, `gen.derive.shape.no-mut` | Withdrawn with it: nothing uses the shape types |
| `types.class.derive.compiler` | "no `derive impl` gives one" becomes "no derive macro gives one" |
| `logic.forms` | The sentence "Proverb has no macros" is removed |
| `overview.non-goals` | Macros leave the list |
| `builtin.syntax` | "User definitions in this bang namespace are rejected" and "No general macro facility is provided" become: `name!(..)` is a built-in form of chapter 20 or a use of a macro (`macro.use.call`). A macro may not be given the name of a built-in form |
| `types.static.form` (RFC 0052, proposed) | Gains one way to form a `Static<str>`: the result of `std::macros::concat`, which is evaluated only when the program is compiled (`macro.fn`) |
| `cfg.helpers`, and the attribute set of RFC 0028 | `#[cfg_attr(p, a)]` keeps its name and meaning. The closed set of attributes gains `derive` entries that name macros, `wrap` and `attr`, and keeps `model` |

The accepted design record `design/derivation.md` ("Proverb has no
macros"; derivation by shape) is superseded by RFC 0016 in the parts
that describe `derive impl` and the shape types. Accepted RFC 0004 cites
`gen.derive.impl`; that citation is revised when the rule is withdrawn.
