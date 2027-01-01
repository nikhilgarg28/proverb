# 21. Proposed: macros (RFC 0016)

**This chapter is a proposal under
[RFC 0016](../design/rfcs/0016-macros.md).** It uses static data (RFC 0052),
constant expressions (RFC 0138) and the static `Some` form of RFC 0066.
The remaining dependencies are in [the decision issue](../issues/macro-refresh.md).

## Macro functions

r[macro.fn]
`macro fn` declares a macro: a function the compiler runs while it
compiles a program, used in the forms of `macro.use.call` and
`macro.use.attribute` and in no other way. A macro is not a value and is
not called as a function, by any code. It has no address, is not called at
run time and leaves nothing in the compiled program but the code it
generated. Its result type is one that a use form takes
(`macro.fn.tier`).

The types of `std::macros` that stand for code and declarations (`Expr`,
`Pat`, `Type`, `Struct`, `Enum`, `Decl`, `Fn`, `Field`, `FieldOf`,
`Variant`, `Param`, `Generic`, `Name`, `Impl`, `Var`, `Trait`, `Error`,
`ConstArray` and the sequence types of `macro.template.fragment`) are
*code types*. A code type has no value when the program runs, and code
that runs when the program runs does not instantiate a type parameter
with one. Every code type is `Copy`, and so is a `Some` value that hides
a field or an `Expr`: a value of one may be placed and passed any number
of times. A template is a literal of a code
type: code between backticks, which the code around it computes with as
it computes with any value. A function whose signature mentions a code
type is *compile-time only*: it is called from macro code
(`macro.fn.code`), or from another such function, and a call of it from code that runs when the program runs is
rejected. Any function may build code in this way; no keyword marks it. A
template, and a value of a code type, may be written only in the body of
a `macro fn` or of a compile-time-only function. A `use` that imports the
items of `std::macros` is allowed in any module.

```
fn setter(name: Static<str>) -> Fields { `$name: u32,` }       // accept: compile-time only, by its result
macro fn holder() -> Struct { `struct Holder { $(setter("x")) }` }   // accept
fn main() { let s = setter("x"); }      // reject: macro.fn (a compile-time-only function called at run time)
fn count() -> u32 { let e: Expr<u32> = `1u32`; 1u32 }   // reject: macro.fn (a template in a function that runs)
```

A macro is visible as a function is: `pub` exports it, and `use` imports
it. It is in the namespace of functions; an entry of a derive list that
could name both a trait and a macro is rejected as ambiguous. A name
written in a template means what it means where the template is written
(`macro.value.identity`), so a template may refer to a private item of
its own module, and that code stays valid where it is placed in another
module or package. A package exports its macros and compile-time-only
functions with their checked templates.

r[macro.fn.code]
The *macro code* of a use is the body of the macro and the transitive
closure of the functions it can call, across package boundaries. The
compiler checks those bodies before evaluation. Only primitives supplied
for constant evaluation (`const.eval.supplied`) and the code operations
of `std::macros` may lack a checked body. Macro code may hold only the
permission `Abort`. A macro may write `needs(&Abort)`. An abort while a use is evaluated rejects the use
(`macro.error`). So macro code performs no input or output, allocates
nothing and calls no foreign or `trusted` function. The operations of `std::macros` on code types, `concat` among them
(`macro.value.name`), are supplied to compile-time evaluation; their
signatures mention code types, so the rule of `macro.fn` keeps them out
of code that runs when the program runs. `==` on a value of a `Structural` type is evaluated by
comparing the parts; no implementation is run for it.

A type parameter of a macro or of a compile-time-only function is opaque
to the code that runs: that code may write it as an index of a code type,
place it in a template, and pass it as a type argument to a
compile-time-only function, whose own type parameters are opaque in turn
by this rule. It may not compute with it. Asking its size or alignment,
calling a function that the parameter's bound provides, calling a
function of it, and passing it as a type argument to a function that is
not compile-time only are rejected where the code is written. So what a use generates does not depend on the
type arguments; the result of a run records them, and placement puts them
where the templates name the parameters.

Evaluation of one use is bounded at ten million steps, 256 MiB of values
and 512 nested calls; a use that exceeds a bound is rejected at that use,
naming the bound. Count one step per call entered, per loop iteration,
per scalar touched by a whole struct, enum or array operation and per
character copied by `concat`. The bytes of values are eight
for each scalar the local variables of the calls in progress can hold:
one for an integer, a `bool`, a `char` or a pointer, two for a slice, the
sum of the parts for a struct, tuple or array, and the tag plus the
largest payload for an enum. The count is the same on every target. A
call is nested while it has not returned.

```
macro fn width<S>(s: Struct<S>) -> Items {
    let n = size_of<S>();          // reject: macro.fn.code (computes with a type parameter)
    `const W: usize = $(n);`
}
```

r[macro.fn.no-macro]
A macro does not declare a macro. `macro fn` is not permitted inside a
function body or inside a template.

r[macro.fn.tier]
A macro whose result is a declaration value, `Items` or a `Type`, or a
`Result` of one, is a *declaring* macro: its uses add declarations to the
program or stand in signatures. A macro whose result is an `Expr` or a
`Pat` is an *expression* macro. A `macro fn` with any other result is rejected where
it is declared: code that is only called is an ordinary function
(`macro.fn`).

The *closure* of a package is the code its macros can evaluate: the
bodies of its macros, every function those reach, and every
compile-time-only function of the package. The *declaring closure* is
the part of it that the declaring macros reach: their bodies, their
templates and every function those reach. The declaring closure may name
written declarations and declarations from other packages. It may
also rely on an implementation supplied by an earlier derive in this
package. This includes implementations used to check options and
attribute values. A derive is earlier if it can be checked and evaluated
first in dependency order. Source order alone does not supply evidence.
A use depends on a derive if checking or evaluating the use, including
its transitive helpers and inputs, needs that derive's implementation.
A cycle of these dependencies, including a use needing its own output,
is rejected. Requirements checked only after the merge do not create
such dependencies. Other generated names remain unavailable, including
through a written signature that names one. An expression macro may name any
declaration. A template of a declaring macro contains no `name!(..)` use
of a macro. It may write `#[derive(..)]` on a type it declares
(`macro.derive.generated`).
A template of an expression macro may contain `name!(..)` uses of
expression macros; it contains no `derive` attribute and
declares no implementation.

Macro code itself, outside its templates, contains no use of a macro that
evaluates code: a use there is of a macro that is *one template*, a body
that is a single template whose splices name only the macro's parameters
and which has no filler; such a macro never runs, and its use is placed. A macro whose code uses one that evaluates code is rejected
where it is declared.

A package is compiled in this order:

1. the declarations written in the program are resolved; a name that
   may be one a macro generates is left pending;
2. the declaring closure is checked: resolved with no pending name,
   type-checked, and checked by the core as any code is, once; so are the
   constant arguments of the uses of declaring macros (`macro.use.const`);
3. each checked use is evaluated. Steps 2 and 3 proceed in dependency
   order, making a completed derive's implementation available to its
   dependants. Independent uses may run at the same time and must give
   the same results in either order;
4. the generated declarations are merged, their names are checked
   (`macro.collision`), the pending names are resolved against them, and
   every requirement is checked (`macro.require`);
5. everything else is checked, the rest of the closure first, then the
   package, and each use of an expression macro is evaluated where the
   code around it is checked.

What steps 2 and 5 check of the closure is what steps 3 and 5 evaluate,
and the code of the package uses that check: no function of the closure
is checked twice. A declaring macro that names something not available in
step 2 is rejected where it is declared. The message is given after step
4, so that it can say whether the name is one a macro generates or one
that does not exist.

```
macro fn first<S>(s: Struct<S>) -> Struct {
    let probe: BSecond = BSecond {};        // reject: `BSecond` is generated by `second`
    `struct $(concat(s.name, "First")) {}`
}
macro fn twice(e: Expr<u32>) -> Expr<u32> { let n = count!(1u32); `$e * $(n)` }   // reject: `count` evaluates code
```

## Values

r[macro.value.decl]
A declaration value describes an item of the program: `Struct<S>`,
`Enum<S>`, and `Decl<S>`, which is either; `Fn`, a function; and
`Impl<S>` and `Impl<S: X>`, implementations a template declares. Its
fields give the item's name, its parts in declaration order (`Field<S>`,
`Variant<S>`, `Param`), its attributes and its visibility. A tuple
struct's fields are named `"0"`, `"1"` and so on. A declaration value is
read-only. A function input follows `macro.use.function`. A parameter's `&` or
`&mut` is its `mode`, a value of the enum `Mode { Value, Ref, RefMut }`;
its `ty` is the type alone. `s.generics` is the generic parameters of the
subject as a `Generics` sequence, with the bounds written on them; in a
template `S` is the subject's type with those parameters as its
arguments. `v.bind()` on a variant
gives a pattern for it, `pat`, and one expression for each field it binds,
`fields`, each of that field's type.

r[macro.value.impl]
`Impl<S>` is an inherent implementation for the subject type `S` that a
template declares: `impl S { .. }`. `Impl<S: X>` is an implementation of
the trait `X` for `S`: `impl X for S { .. }`, its members checked against
`X`'s where the template is written. `S` is the macro's type parameter
that its subject's type gives, and `X` is one trait, with its arguments.
Every template of a macro whose result is `Impl<S: X>` declares that
implementation and no other. `S: X` is not a `Some` type: nothing in it
is hidden, and the bound does not hold where the macro runs. It holds of
the subject's type once what the package's declaring uses generate is
merged, and is checked as requirements are, against the implementations
written and generated (`macro.require`).

```
macro fn same<S>(s: Struct<S>) -> Impl<S: Same> { `impl Same for S { .. }` }   // accept
macro fn other<S>(s: Struct<S>) -> Impl<S: Same> { `impl S { fn f() {} }` }    // reject: macro.value.impl (not an implementation of `Same`)
```

r[macro.value.name]
`Name` is text a macro computes: the name of a declaration, field,
variant, parameter or generic parameter (`s.name`, `f.name`), the
result of `concat(a, b)`, which is the text of `a` followed by that of
`b`, and `Name::of(t)` for a `Static<str>` `t`. A string literal whose
expected type is `Name` is a `Name`. `Name` is a code type, so it has no
value when the program runs; it is `Literal` and `Structural`, so two
can be compared with `==`. Placed where a declaration introduces a name
it is that name and must be an identifier; placed where an expression is
expected it is the string literal of its text, a `Static<str>`
(`macro.template.splice`). So a computed name reaches the compiled
program only as code a template places.

```
fn with(name: Name) -> Name { concat("with_", name) }                 // accept: compile-time only, by its signature
fn main() { let n = with("x"); }                                      // reject: macro.fn (a compile-time-only function called at run time)
macro fn label<S>(s: Struct<S>) -> Impl<S> { `impl S { fn label() -> Static<str> { $(concat(s.name, "!")) } }` }   // accept: placed as a string literal
```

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
encloses it where the code is placed. In a fragment that no method of
its own template encloses, `self` is typed as a place of type `S`, the
subject's type, and `Self` as `S`; such a fragment is placed only in a
method of an implementation for `S`, which `macro.template.scope`
checks.

r[macro.value.var]
`Var<T>` is a variable a macro creates for its templates, of type `T`.
`Var::new(n)` creates one that only the macro's templates can refer to;
`n`, a `Name`, is its name in messages and in printed expansions. `Var::receiver()`
creates the receiver of a method. Placed in a binding position, a variable
is declared there, with its type; placed elsewhere, it refers to that
declaration. A `Var<Any>` takes its type from the position that declares
it. A variable placed where it is not declared is rejected.

r[macro.value.generated]
A template that declares an item gives a declaration value for it: a
`Struct`, an `Enum`, a `Fn` or an `Impl`. A template that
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
A `Type` is placed in a template. It cannot be matched on, compared with
another type or asked for its size, and it gives no declaration. So
nothing a macro generates depends on what a type is. A bound on a type a
macro does not name is stated in the type of the value that carries it
(`macro.require`).

r[macro.value.trait]
A `Trait` refers to a trait or a class that the user of a macro chose
(`macro.derive.generated`). It is placed in a template only in a derive
list. Like a `Type` it is opaque: it cannot be compared, a macro cannot
ask what it contains, and it gives a template no members and bounds no
type. Members come only from a trait the macro names itself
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
when its file is: a template stands as the result of a macro or function
whose result type is written, as the value of a `let` that states its type,
or on the right of `=` or `+=` to a local whose `let` states its type. The name
written is the name `std::macros` gives the type: an import does not
rename one of these types, and a name that does not refer to the
`std::macros` type is rejected. A template anywhere else, an argument of a
call among them, is rejected: a `let` that states its type binds it first.
A template that does not parse in its category is rejected where it is
written.

r[macro.template.leave]
A template does not leave the function of a use. `return` and `?` in a
template are rejected where the template is written, unless a function
the same template declares encloses them; so are a `break` and a
`continue` that no loop of the template itself encloses. A template is
checked once, where it is written, and the function of a use is not
known there. An argument is the code of the use and leaves what
encloses the use (`macro.value.identity`).

r[macro.template.splice]
`$( e )` in a template evaluates the macro code `e` when the macro runs
and places its value there. `$x`, where `x` is an identifier, abbreviates
`$(x)`; anything longer is written with parentheses. A `Name`
placed where a declaration introduces a name (of an item, a field, a
variant or a method) is that name, and must be an identifier. Text
introduces a name and never looks one up: a `Name` placed where a
name is used, as a member after a dot, a type, a path, a callee, or a
field of a struct expression or pattern, is rejected where the template
is written. A value of a `Literal` type placed where an expression is
expected is the literal that builds it; a `Field` or `Variant` placed
where a member or constructor is expected is that member; a `Type` is
that type; an `Expr` or `Pat` is itself; a `Var` is that variable; a `Some` value is the value it
hides; a fragment sequence is its fragments in order; a newly built declaration placed
where an item is expected is that declaration; a `Fn` placed where an
expression is expected refers to it. Any other placement is rejected
where the template is written.

The two sides do not mix. A variable of the macro code named in a
template without `$` is rejected, and so is a variable a template
declares named after `$`, where the template is written. A template
does not declare a variable with the name of a variable of the macro
code in scope there.

```
macro fn add(e: Expr<u32>, n: u32) -> Expr<u32> { `$e + $(n + 1u32)` }   // accept: the value placed as a literal
macro fn bad(e: Expr<u32>, n: u32) -> Expr<u32> { `$e + n` }             // reject: macro.template.splice (`n` without `$`)
macro fn worse(e: Expr<u32>) -> Expr<u32> { `{ let v = $e; $v }` }       // reject: macro.template.splice (`v` is the template's)
```

r[macro.template.fragment]
A fragment is a template for one entry of a repeated position of the
grammar: a field of a struct, a field of a struct expression, a variant, a
match arm, a statement, an item (of a module, an implementation or a
trait), an element of an array or tuple, a
parameter, an argument, a generic parameter or argument, or a `where`
bound. The sequence types for these positions are, in that order,
`Fields`, `Inits`, `Variants`, `Arms`, `Stmts`, `Items`, `Elems`,
`Params`, `Args`, `Generics` and `Bounds`. A fragment includes its
separator. `for` and `$for` over a sequence give its entries in order;
an entry of `s.generics` is a `Generic`, whose `name` is the parameter's
name and which placed is the parameter as declared, without separator. A fragment is checked where it is written, and a sequence
placed in a position of its kind gives its fragments there in order.

Each sequence type implements the `std::ops` traits `Add` and
`AddAssign` with itself: `a + b` is the fragments of `a` then those of
`b`. `T::new()` and an empty template of that type are the empty
sequence. These are ordinary implementations, used as any are; `Expr`,
`Pat` and `Type` have none, since two of them do not make one.

```
let mut all: Stmts = Stmts::new();
for e in [`a.push(1u32);`, `a.push(2u32);`] { all += e; }   // accept: AddAssign on Stmts
let x: Expr<u32> = `1u32`;
let y = x + `2u32`;                                        // reject: no `Add` for `Expr<u32>`
```

r[macro.template.fill]
Inside a template, `$for p in e { T }`, `$if c { T } else { U }` and
`$match v { pat => { T }, .. }` fill code in place. The header (`p in e`,
`c`, `v` and the patterns) is macro code, as the inside of `$( )` is; the
bodies are template, of the kind of the position the form stands in.
`$for` places `T` once for each element of `e`, in order, with `p` bound
to it; `$if` places `T` when `c` holds and `U`, or nothing, when it does
not, and `else $if` chains; `$match` places the body of the first arm
whose pattern matches. A body is placed as if written out at that point,
so names the enclosing template declares are in scope in it. A name a
body declares is in scope only within that body, in each repetition, and
not after the filler; a `Var` placed in a binding position of a body is
declared anew in each repetition. `$match` takes a value of a `Literal`
and `Structural` type; where no arm matches, it places nothing, which is
allowed only in a repeated position.

`$for` and a `$if` without `else` stand only in a repeated position
(`macro.template.fragment`); a body there writes its own separator. In a
position that holds one thing, an expression or a type, only a `$if` with
an `else` and an exhaustive `$match` stand, and each body fills that one
thing. Each body is typed once, where the template is: a `$for` body as
the body of a generic function whose parameter is one element of `e`, so
an element whose type hides a type is typed with that type abstract
(`macro.template.opaque`); both bodies of a `$if`; each arm of a `$match`
with what its pattern binds. A plain `for`, `if` or `match` in macro code
is ordinary code and places nothing. The length of an array a `$for`
fills is known where it is placed; a type the template states for it is
checked there, as `macro.template.scope` checks.

```
macro fn getters<S>(s: Struct<S>) -> Impl<S> {
    `impl S { $for f in s.fields { fn $(concat("get_", f.name))(&self) -> &$(f.ty) { &self.$f } } }`   // accept
}
macro fn sum(..args: ConstArray<Expr<u32>>) -> Expr<u32> { `$for a in args { $a }` }   // reject: macro.template.fill ($for where one expression stands)
```

r[macro.template.opaque]
Where a template is written, every name in it is resolved and every
expression in it is typed. The subject's type `S`, the type of a field
(`Field<S>`) or of a field a variant binds, the type of an `Expr`, `Pat`
or `Var` indexed by `Any`, and a type parameter of the macro are opaque
there, as an unbounded type parameter is in a generic function. A value
of an opaque type may be moved, borrowed, stored, passed where that same
type is expected, and its type written with `$(f.ty)`. A member of it,
an operator on it, and a second use of it by value are available only
through a bound the type of the value carrying it states: a bound on a
type parameter of the macro, or the bound of a `Some` that hides the
type (`macro.require`). Such a bound makes the members of its trait
available as a bound on a type parameter does, wherever the value is
placed. Nothing about a type is learned from the order of the macro's
code. Anything else is rejected where the template is written. At a use
no name of a template is resolved again and no expression of one is
typed again; the use checks the requirements, the arguments
(`macro.use.call`) and the assembled code (`macro.use.expansion`). A
written proof is the one exception: it is checked where it is placed
(`macro.template.proof`).

r[macro.model.derived]
`DerivedModel` is a class in `std::marker`. A type has it exactly when
its implementation of `Model` is the one `#[derive(Model)]` generates,
so that the model of a value is built from the models of its fields, or
of the fields of its variant. The compiler gives the class with that
implementation. It has no members and proves nothing more; an
implementation of it written in a program is rejected, and a type whose
`Model` is written by hand does not have it. A template may open the
model of a value of an opaque type into the models of its fields
(`unfold!` of its model or of a relation on it) only where a bound states
`DerivedModel` of that type; without one the template is rejected where
it is written. A derive macro whose proofs speak of the subject's model
field by field therefore bounds its subject, `macro fn same<S:
DerivedModel>(s: Struct<S>)`, and a use on a type with a hand-written
model is rejected at the derive entry as an unmet requirement
(`macro.require`).

```
macro fn same<S: DerivedModel>(s: Struct<S>) -> Impl<S: Same> {
    ..  // templates may now write `unfold!($me == $other)`
}

#[derive(Same)]          // reject: `Meters` does not have the derived model
struct Meters { raw: u32 }
impl Model for Meters { .. }
```

r[macro.template.scope]
Code that mentions a `Var`, a variable a template declares, or a
parameter introduced by `$(f.signature)` is placed only within
the scope of that declaration. A use at which such code is placed outside
that scope is rejected, and reported as a fault of the macro
(`macro.error`). A compiler may establish where the template is written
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
Each parameter of a macro, after its subject, has as its type `Expr<T>`,
a `ConstArray` of `Expr`s, a `Fn` under `macro.use.function`, or another
type, which makes it a const
parameter (`types.param.const.value`): its type is `Literal` and
`Structural` and names no generic parameter, and its argument at a use is
a constant expression (`macro.use.const`), evaluated by the rules of
constant evaluation. A macro with a subject may also have one parameter
of type `ConstArray<Trait>`, filled as `macro.derive.generated` says. A
type parameter of a macro may carry bounds; they are requirements of each
use (`macro.require`). The last parameter may instead be the options of
`macro.use.options`. A macro with another parameter type is rejected
where it is declared.

In a derive list the subject comes first in the declaration and is
supplied implicitly. The caller supplies either the named concrete scalar
parameters or the fields of one options record. Positional arguments and
mixing the two forms are errors. A scalar key names exactly one parameter
and must appear once. Bind values in declaration order regardless of key
order. Check the standard library's `Literal` and `Structural` requirements
on the options type at declaration and on each data attribute at attachment,
even when the macro never reads the value. `Structural` is in the prelude.

r[macro.use.call]
`name!( args )` uses a macro that has no subject. The position of the use
must be the one its result names: an expression or a statement for
`Expr`, a type for `Type`, a pattern for `Pat`, a module's items for
`Items` or a declaration value. Every positional argument is parsed as an
expression. A `Fn` parameter takes a declaration path (`macro.use.function`).
An argument for an `Expr` parameter is code; an argument for
a `Literal` parameter is a constant argument (`macro.use.const`). A macro
whose result is `Expr<T>` is checked at a use as a generic function with
that signature would be: the expected type of the use determines `T`,
and `T` is the expected type of each `Expr<T>` argument; with no expected
type, `T` is inferred from the arguments as it is for a call, and a use
that leaves it undetermined is rejected. A macro's result names its type: a result of `Expr`, which is
`Expr<Any>`, is rejected where the macro is declared.

r[macro.use.attribute]
The only macro attribute is `derive`. Function inputs are positional.
`#[derive(m)]` or `#[derive(m(args))]` on a struct or enum uses the
declaring macro `m`, whose first parameter is `Struct<S>`, `Enum<S>` or
`Decl<S>`; the item must be of that kind and is the first argument. The
declarations the macro returns are added to the module beside the item.
An entry of a derive list that names a trait uses the trait's derive
macro (`macro.derive`). Every attribute written on
an item is visible to every macro used on it, wherever it is written.
The uses of declaring macros on one item do not depend on their order.
An attribute on a field, variant or parameter is never a macro
(`macro.attr`).

r[macro.use.function]
A declaring macro with no attribute subject may take a `Fn` as a
positional parameter in any position and return `Fn` or `Items`, including their fallible
forms. At a module-level `name!(..)` use, an argument for `Fn` is a path
expression that resolves to one accessible runtime function declaration.
Resolve it in the caller's scope before merging generated names. Follow
ordinary imports, visibility and the declaring dependencies of
`macro.fn.tier`. A local, function pointer, closure, call, string, logic
function or pending declaration does not supply a `Fn`. A generated
declaration of the same package cannot be an input, even if its use
precedes this one. A dependency may expose a completed declaration.

The macro receives a read-only handle to the declaration. It can read
the name, visibility, attributes, generic and parameter declarations,
modes and opaque types, and can place the signature including its
contract. There is no body, body source, proof implementation or address
on this handle. Its use does not add the target's body to the declaring
closure. A function input cannot be mutated, returned as a new item or
spliced in an item position. A generator must build its own output.
A splice `$f` in callee position calls the resolved function, with the
ordinary checks and authority of a call at the use.

Immediately after the name of a new `fn`, `$(f.signature)` places the
source generic binders, bounds, parameters and their modes, results,
permissions and contract together. Bind all names afresh and preserve
references among them, including dependent results and earlier proof
binders. The template supplies the new name and visibility. The splice
does not copy attributes, link names, ABI, trust or a body. A signature
that cannot be expressed as the new function's ordinary signature is
rejected. For instance a receiver requires a valid method context.

Within this fresh signature's body, `$f($(f.arguments))` forwards its
parameters to the original with the corresponding generic arguments,
evidence and passing modes, in declaration order. The argument sequence
belongs to this binding of this `Fn` and cannot escape, even to another
function with an identical signature. Every use obeys the ordinary move,
borrow, permission and proof rules. A template may instead write its own
signature and ordinary call arguments. It must justify the resulting
contract under `macro.template.proof` in either form.

Each output is a new declaration in the invoking module. Existing calls,
including recursive calls in the input, continue to target the original.
Check the whole output under `macro.use.expansion` and `macro.collision`.
Failure installs nothing (`macro.error.atomic`).

```
macro fn forward(n: Name, f: Fn) -> Fn {
    `fn $n $(f.signature) { $f($(f.arguments)) }`
}
fn one() -> u32 { 1u32 }
forward!("again", one);       // accept, one and again both exist
forward!("bad", one());       // reject, a call is not a declaration
forward!("third", again);     // reject, generated in this package
forward!("one", one);         // reject, name collision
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
constructor and no `Default` runs to build the options: each value is a
constant argument. Options are never given
positionally. Options come after a variadic parameter. In
the arguments of a use, `name = e` at the top level is a named argument;
an assignment passed as an expression is written in braces. The arguments
written after a macro's name in `derive` are its options and
nothing else.

r[macro.use.const]
A constant argument of a use, an option's value and the value of
`#[attr(v)]` are constant expressions ([const.expr](03-values-and-places.md))
under RFC 0138, with two further limits on the expression and every
constant initializer it reaches, transitively.
That code contains no `size_of` and no `align_of`, and names no
declaration a macro generates. So they are evaluated before any use of a
declaring macro, from the written program alone, and a macro learns
nothing about a type through its arguments.

```
const HEADER_SLOTS: usize = size_of<Header>();

#[derive(getters(prefix = "get_"))]                 // accept
#[derive(table(slots = size_of<Header>()))]         // reject: macro.use.const
#[derive(table(slots = HEADER_SLOTS))]              // reject: macro.use.const, through a constant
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
its result is `Impl<S: X>` or `Result<Impl<S: X>, Error>`.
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
A requirement on a type a macro does not name is stated in a type.
`f.require()` on a field (`Field<S>`) gives the same field as a value of
the type its target expects, written `Some<|T: X| -> FieldOf<S, T>>`: a
field of `S` whose type is some `T` that implements, or belongs to, every
trait and class of the bound `X`. `e.require()` on an `Expr` gives
`Some<|T: X| -> Expr<T>>` in the same way. `require_with(m)` does the
same and adds the message `m` to the error. The target's type is the type written at
the place the result goes: the type a `let` states, the declared type of
a parameter of the function called, or the written result type of the
function or closure that returns it; it is not inferred. A parameter
whose written type is the `Some` form is a target; a parameter whose type
is a named type parameter of the function called is not.
Hiding follows RFC 0066 (`gen.some.hide`, `gen.some.compile-time`).
It must be `Some<|T: X| -> FieldOf<S, T>>` for a field and `Some<|T: X|
-> Expr<T>>` for an `Expr`. A
bound on the subject's type is a bound on the macro's type parameter
(`macro fn same<S: Same>(s: Struct<S>)`), and a bound on a type parameter
of the subject is written in the generated implementation
(`macro.require.bounds`).

Where the template is written, the bound makes the members of `X`
available on values of the hidden type (`macro.template.opaque`). At a
use, each such requirement is checked of the actual type. The
requirements of a package's declaring uses are checked together, after
their results are merged, against the implementations written and
generated; an implementation counts from its header, so two types whose
derived implementations require each other are accepted. A use at which
a requirement does not hold is rejected, at the field or argument whose
type it is, naming the macro. A macro has no way to learn whether a type
implements a trait.

```
fn same_field<S>(f: Field<S>) -> Some<|T: Same| -> FieldOf<S, T>> { f.require() }   // accept
let g = f.require();                     // reject: macro.require (no type says what is required)
```

r[macro.require.bounds]
The bounds of a generated implementation for a generic type are those
written in its template. A `require` adds none; it is checked under the
bounds of the implementation the value it gives is placed in.

r[macro.error]
A macro's ordinary code is typed as any function's is. A macro that can
report an error declares the result `Result<T, Error>`, returns `Ok` or
`Err` on every path, and may use `?`. `Error::at(v, m)`, `m` a `Name`, is an error with
the message `m` about the value `v`, which is the subject, a part of it,
an attribute or an argument. A use whose macro returns `Err` is rejected;
the compiler reports the error at `v`'s place in the program with `m`, the
macro's name and the use. A macro whose result is not a `Result` does not
return `Err`. An abort while a macro is evaluated is reported as a fault
of the macro.

r[macro.error.atomic]
A use that is rejected has no effect on the program. A declaration its
macro built is not added. This holds whether the macro returned `Err`, a requirement failed or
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
| `mod.prelude` | `Structural` is declared in `std::cmp`; `DerivedModel` is declared in `std::marker` |
| `gen.derive.impl` | Withdrawn. `derive impl` is not a form of the language |
| `gen.derive.shape`, `gen.derive.shape.borrowed`, `gen.derive.shape.no-mut` | Withdrawn with it: nothing uses the shape types |
| `types.class.derive.compiler` | "no `derive impl` gives one" becomes "no derive macro gives one" |
| `logic.forms` | The sentence "Proverb has no macros" is removed |
| `overview.non-goals` | Macros leave the list |
| `builtin.syntax` | "User definitions in this bang namespace are rejected" and "No general macro facility is provided" become: `name!(..)` is a built-in form of chapter 20 or a use of a macro (`macro.use.call`). A macro may not be given the name of a built-in form |
| `cfg.helpers` and `syntax.attr` | Keep `#[cfg_attr(p, a)]` and `#[derive(Model(derive(..)))]`. Allow derive entries naming macros. User `attr` data cannot register language items. |

The accepted design record `design/derivation.md` ("Proverb has no
macros"; derivation by shape) is superseded by RFC 0016 in the parts
that describe `derive impl` and the shape types. Accepted RFC 0004 cites
`gen.derive.impl`; that citation is revised when the rule is withdrawn.
