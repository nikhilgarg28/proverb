# RFC 0016: Macros

- **Status:** draft
- **Issue:** issues/macro-choices.md
- **Supersedes:** none

## Summary

Add macros to Proverb. A macro is a function, written in Proverb and run
by the compiler, that takes declarations, expressions and constants and
returns expressions, types or new declarations. The code it generates is
written in templates.

**What a macro means is what its expansion means.** A use of a macro is
accepted exactly when the code it expands to is accepted, and behaves as
that code behaves. Everything here about checking a template once, or
checking less at a use, is a way for the compiler to reach the same
verdict with less work. The generated core is checked by the core checker
like any other core.

In a derive list the subject comes first in the declaration and is
supplied implicitly. The caller supplies either the named concrete scalar
parameters or the fields of one options record. Positional arguments and
mixing the two forms are errors. A scalar key names exactly one parameter
and must appear once. Bind values in declaration order regardless of key
order. Check the standard library's `Literal` and `Structural` requirements
on the options type at declaration and on each data attribute at attachment,
even when the macro never reads the value. `Structural` is in the prelude.

The implementation for every receiver in `gen.impl.no-blanket` is
written `universal impl<T> Trait for T` in the trait's module. This is the
trait's only implementation. It applies without an opt-in and remains
subject to ordinary recursion checks. This preserves `Lend` and `LendMut`
and keeps the Relay example a recursion error (P0237).

Check a reusable proof lemma once and check every assembled application
in Core. In particular, the shared view `str.bytes()` preserves the address,
byte length, snapshot and borrow of its input. It grants no write access.
Library code compares bytes and proves the equality laws. No equality
axiom or trusted macro expansion is needed.

This is the second draft. The first (2026-12-03, PR #61, built as a spike
in PR #69) was reviewed on 2026-12-10 against the language as it now
stands, and the owner decided the points below one by one. The decision
log is in [the issue](../../issues/macro-choices.md). The
[function generator decision](../decisions/function-generators.md)
supersedes the earlier choice to edit a function in place.

| Changed from the first draft | Now |
|---|---|
| Derives | Macros are the only way to make a trait derivable. `derive impl` and the shape types are retired |
| Proofs for derived code (was parked, M2) | Written by the macro as calls to lemmas that are checked once; a use checks the assembled proof and finds none |
| Attribute forms | `#[derive(m)]` on types. A function generator uses `traced!("traced_add", add)` at module scope |
| Arguments of `name!(..)` | Parsed as expressions. A `Fn` argument is a resolved declaration path. A proposition is `Expr<Prop>` |
| Constant arguments, options, attribute values | Of a type that is `Literal` and `Structural` (RFC 0052) |
| Which macros can run (was a fixed point over rounds) | Two kinds, decided by the result type: declaring macros run first and may not name generated declarations; expression macros run after and may |
| Two stages | Gone: macro code cannot compare types, ask a size or read a body's text, so nothing it generates depends on resolution |
| The module of macro types | `std::macros`, ordinary `std` source marked as language items |
| Left out of this version | `Var::exposed`, the type of an argument, converting `Expr` back to `Expr<T>`, arbitrary signature reflection, the value `Static`, collected items |

The owner then revised the design on 2026-12-11 and 12-12, after the
study "Macros as typed code literals", which compared quotes, typed tree
builders and staging against the cases here. Templates stay: a template
is a literal of a code type, and macro code computes with it as with any
value. What changed (decisions Q1 to Q6 and B3, B5 to B10 in the issue):

| Point | Now |
|---|---|
| Helpers (Q3) | Plain `fn`s build code. A function whose signature mentions a code type runs only at compile time; the signature alone decides. `macro fn` marks only entry points, and a macro is never called as a function (`macro.fn`, `macro.fn.tier`) |
| Filling code in place (Q1) | `$for`, `$if` and `$match` inside a template (`macro.template.fill`). `+=` on sequence fragments stays, as ordinary `std` `Add`/`AddAssign` with no rule of its own (`macro.template.fragment`) |
| Bounds on fields (Q2) | One field at a time, into a typed value: `let g: Some<\|T: Same\| -> FieldOf<S, T>> = f.require();`. No facts tracked through the flow of macro code, and no trait as a type argument (`macro.require`) |
| What macro code may do (Q4) | Checked function bodies within the bounds of `macro.fn.code`, with only `Abort`. No `Compile` permission: every compile-time-only operation found so far mentions a code type (`macro.fn.code`) |
| Template kinds (Q5) | Read from written types, as before (B1); inference is a later issue |
| A fast path for simple derives (Q6) | None. The compile-time closure is to cost a few milliseconds instead (Compile time) |
| `Ok(` template `)` (B3) | No exception: a template is named by a typed `let` first |
| Bytes of a run (B5) | Eight per scalar the live locals can hold, the same on every target |
| Parameters that are not code (B6) | RFC 0138 constant expressions of a `Literal + Structural` type, restricted by `macro.use.const` (`macro.use.params`) |
| What a splice places (B7) | Any `Literal` value, as the literal that builds it; the two sides of a template do not mix (`macro.template.splice`) |
| Type parameters in macro code (B8) | Opaque: passed and placed, never computed with (`macro.fn.code`) |
| Computed names | `concat` gives a `Name`, a code type; placed as an expression it is a string literal (owner, 2026-12-12) |
| How often a macro runs (B9) | Once per distinct observable input in a package. A fixed template needs no evaluation |
| Macro code using a macro that runs (B10) | Refused for now (`macro.fn.tier`) |

Accepting this RFC authorizes chapter 21, the revisions it lists to
`gen.derive`, `gen.derive.impl`, the `gen.derive.shape` rules,
`types.class.derive.compiler`, `logic.forms` and `overview.non-goals`,
and the build described under [Implementation](#implementation).

This revision uses the accepted rules for static data (0052), the
attribute grammar (0028), proof slots (0036), unfolding (0046) and
constants (0138). The constant arguments to a macro obey chapter 138
with the additional restrictions of `macro.use.const`. Ordinary checked
functions called inside its evaluator obey `macro.fn.code`. No general
function calls are added to constant expressions. Field evidence depends
on static `Some` from RFC 0066, including a hidden type for each execution.

[The open decisions](../../issues/macro-refresh.md) cover the consequences
of these dependencies for the earlier proposal. PRs #174 and #207 contain
earlier compiler experiments. Their results below apply to those revisions.
The 204 package cases record proposed outcomes. A passing fixture check
establishes neither execution nor the expected verdict.

## Motivation

Three kinds of code are written by hand today and should not be.

```
#[derive(PartialEq, Clone, Debug)]              // one implementation per trait per type
struct Request { url: Url, retries: u32 }

check!(n > 0);                                   // an expression with its own text in the message

fn add(a: u32, b: u32) -> u32 { a.wrapping_add(b) }
traced!("traced_add", add);                       // a second, named entry point
```

The language had one mechanism for the first, `derive impl` over shape
types, and built-in forms for part of the second. The shape mechanism
checks a derivation once, which is its strength, but it cannot name a
field, skip one, or read an attribute, and it has no `&mut` view. A
derive that needs any of those has no way to be written.

The owner's requirements for the replacement, in order: a derived
implementation is as trustworthy as a written one, so its contract is
proved and its core is checked; a macro's body is checked once, and each
use costs as little as possible; and nothing about a macro makes the
compiler serial.

## Design

The rules are [chapter 21](../../spec/21-macros.md). This section shows
the shape of the design and the reasons.

### A macro is a function

```
macro fn square(e: Expr<i64>) -> Expr<i64> { `{ let v = $e; v * v }` }

fn f(n: i64) -> i64 { square!(n + 1) }
```

Outside backticks a macro's body is ordinary Proverb, run by the
compiler. Inside backticks is a template: code the macro generates, with
`$( )` placing a value computed by the ordinary code. The parameter and
result types say what goes in and what comes out, so a use is checked
like a call: `square!(n + 1)` needs an `i64` argument and is an `i64`.

A template is checked where the macro is declared (`macro.template`). A
name in it means what it means there, and a variable it declares is
invisible to argument code (`macro.value.identity`). So `square!(v)` is
not confused by the template's own `v`. Control flow in an argument
belongs to the use in the same way: a `break` in an argument leaves the
loop around the use, not a loop the template wrote.

A helper is a plain function. `Expr`, `Struct`, `Items` and the other
types of `std::macros` that stand for code are *code types*, and a
function whose signature mentions one runs only at compile time
(`macro.fn`): it may write templates, and code that runs when the
program runs may not call it. Nothing else marks it. `macro fn` marks
the entry points, the functions a use names, and a macro is never called
as a function, even by another macro. Macro code may call any function
whose body the compiler checked and that needs no permission but
`Abort`, subject to `macro.fn.code`.

```
fn setter(f: Field) -> Items { `fn $(concat("with_", f.name))(mut self, v: $(f.ty)) -> Self { self.$f = v; self }` }
macro fn setters<S>(s: Struct<S>) -> Impl<S> { `impl S { $for f in s.fields { $(setter(f)) } }` }
fn parse_width(s: Static<str>) -> u32 { if s == "wide" { 64u32 } else { 32u32 } }   // callable from both
```

The first version of this draft made every helper that touched code a
`macro fn`, callable only from another. The owner replaced that
(2026-12-12, Q3) so that macros are written as the rest of the language
is: the signature says what a function can be used for, as it does for
`logic fn` and `const` parameters, and one keyword is left for the one
thing that is new, a use. `concat`, which joins text, is the one supplied operation whose
signature would otherwise mention no code type, so it computes a `Name`,
a code type (`macro.value.name`): signatures alone decide what runs only
at compile time (owner, 2026-12-12). A `Name` placed where an expression
goes is a string literal.

### Calling a macro or deriving declarations

| Form | Where | The macro |
|---|---|---|
| `name!(args)` | An expression, statement, type, pattern or a module's items | Has no subject. Arguments are expressions |
| `#[derive(m)]`, `#[derive(m(k = v))]`, `#[derive(X)]` | A struct or enum | Takes `Struct<S>`, `Enum<S>` or `Decl<S>` first and returns declarations, which are added beside the type. `X` is a trait with a derive macro |
| `traced!("traced_add", add)` | A module's items | A bang call with a `Name` and a read-only `Fn` argument, returning a declaration |

There is no bare `#[m]`. The attribute set stays closed (RFC 0028).
A function generator introduces a name at an explicit invocation, where
the declaration batch can register it alongside other outputs.

Arguments of `name!( )` are parsed as expressions and nothing else. A
pattern or a type as an argument would need the parser to know the
macro's signature, or a marker; neither is in this version. After the
positional arguments come options, `key = value`, which fill the macro's
last parameter when it is a struct (`macro.use.options`). The arguments
of a macro in `derive` are options only.

### What a macro can see

A macro sees declarations as written: a struct's name, fields and
attributes, or a function's declaration and opaque signature. It can place a field's type
in a template and state a requirement on it:

```
let g: Some<|T: PartialEq| -> FieldOf<S, T>> = f.require();
```

It cannot learn anything about a type: not whether it implements a trait,
not whether two types are the same, not a size (`macro.value.type`,
`macro.require`). It cannot take an expression apart or read its type
(`macro.value.code`). The only text it can read is an argument's own
source, for messages.

This is what makes the rest cheap. Nothing a macro generates depends on
type checking of the rest of the program, so the uses of declaring
macros run before it, in parallel, and their results do not depend on
order.

### A field is an opaque type

In a template, the subject's type, the type of each field and the type
of an untyped argument are opaque, exactly as an unbounded type parameter
is in a generic function (`macro.template.opaque`). The template may
move, borrow and store such a value and write its type. Anything that
looks inside it comes from a trait the macro required:

```
fn copy_of<S>(g: Some<|T: Clone| -> FieldOf<S, T>>) -> Inits { `$g: self.$g.clone(),` }

macro fn clone<S>(s: Struct<S>) -> Impl<S: Clone> {
    `impl Clone for S { fn clone(&self) -> Self { S { $for f in s.fields { $(copy_of(f.require())) } } } }`
    // `self.$f.len()` in a template would be rejected here, at the macro
}
```

`f.require()` gives the same field again, as a value whose type states
the bound: a field of `S` whose type is some `T: Clone`. The type of the
place it goes, here `copy_of`'s parameter, says what is required, and a
`require` with no such type is rejected (`macro.require`). So `require`
does two jobs: it is an obligation of each use, and its type is the
bound that lets the template be typed where the macro is declared.
Using a field twice by value needs `Copy`, as it would for a `T`. The
owner chose opaque fields (2026-12-10) over typing field expressions
again at each use: with them, a use resolves no name and types no
expression of a template.

The bound is in a type, one field at a time, and not a fact that macro
code learns by running `require` (2026-12-12, Q2). A fact would have to
be followed through the flow of macro code, which no other part of the
language does. The owner ruled out a form over all fields at once
(`Fields<S, Same>`, `s.fields.require(Same)`) because a trait is
neither a type argument nor a value. A bound on the subject's own type
is a bound on the macro's type parameter (`macro fn same<S:
DerivedModel>`).

### Text introduces a name and never looks one up

A macro computes names as text. Text may be placed where a declaration
introduces a name; it may not be placed where a name is used
(`macro.template.splice`). What the macro generated is referred to
through the value it bound when making it (`macro.value.generated`):

```
let slot: Field = `$(f.name): Option<$(f.ty)>,`;        // declares the field; `slot` is it
fields  += slot;
setters += `fn $(concat("with_", f.name))(mut self, v: $(f.ty)) -> Self {
    self.$slot = Some(v);                               // typed here
    self
}`;
let b: Struct = `struct $(concat(s.name, "Builder")) { $fields }`;
`$b impl $(b.ty) { $setters }`
```

Three reasons, in order of weight. A reference by text cannot be typed
where the macro is declared, so it would be resolved and typed at every
use. A mismatch between the declared and the used spelling would be
reported in generated code, to the macro's user. And text can land on
any declaration with that spelling, including one another use
generates, which is the dependency `macro.fn.tier` forbids. Code the
user writes still names generated things by their spelling
(`b.with_url(1u32)`), and an expression macro's template may name a
generated declaration by its written name.

### Filling code in place

```
macro fn getters<S>(s: Struct<S>) -> Impl<S> {
    `impl S { $for f in s.fields { fn $(concat("get_", f.name))(&self) -> &$(f.ty) { &self.$f } } }`
}
macro fn start(high: bool) -> Expr<u64> { `$if high { 100u64 } else { 0u64 }` }
```

`$for`, `$if` and `$match` are template forms (`macro.template.fill`).
Their header is macro code; their body is template, written once and
placed once per element, or for the branch or arm taken. A body is typed
once where the macro is declared: a `$for` body as a generic body over
one element, so a field's type is opaque in it as anywhere else, and
both branches of a `$if` whether or not they are taken. `$for` stands
only where the grammar repeats (fields, items, statements, arms,
arguments, elements); where one expression or type stands only a `$if`
with `else` or an exhaustive `$match` does.

A plain `for` in macro code is ordinary code and places nothing, so a
loop means what it means everywhere. A macro may also build a sequence
step by step, as the earlier examples do: `+=` on `Items`, `Fields`,
`Stmts` and the other sequence fragments is the ordinary `std`
`AddAssign`, and `Items::new()` is empty (`macro.template.fragment`).
`Expr`, `Pat` and `Type` have no `Add`: two of them do not make one. The
owner kept both (2026-12-12, Q1): the filler is the short form for the
common case, and an accumulator remains for code whose shape the loop
computes.

### Two kinds, no rounds

```
macro fn view<S>(s: Struct<S>) -> Struct { `struct $(concat(s.name, "View")) {}` }   // declaring

#[derive(view)]
struct A {}

macro fn empty_view() -> Expr<AView> { `AView {}` }                                   // expression
```

A macro whose result is declarations, or a `Type`, is a declaring macro.
Its code and templates may use written declarations, other packages
and implementations from earlier derives (`macro.fn.tier`). Earlier
means earlier in dependency order. The compiler rejects a cycle through
inputs or helpers, including a derive that needs its own implementation.
For example a local options record may get its Structural law from an
independent derive. Library and user derives follow the same rule. The order in a package is: resolve the
written declarations, leaving pending a name a macro may add; check
the compile-time closure (the macros, every function they reach and the
compile-time-only functions) and the constant arguments of the uses
once, evaluating each use after the derives it needs; merge what they generated, report
collisions (`macro.collision`) and check every `require`; then check
everything else, including expression macros, which may name generated
declarations as `empty_view` does.

Three restrictions still apply.
A constant argument, an option and an attribute's value contain no
`size_of` or `align_of` and name no generated declaration
(`macro.use.const`). No constructor or `Default` runs to build options
(`macro.use.options`). And a template of a declaring macro contains no
`name!(..)` use, and a `derive` it writes on a type it generates is run
inside the same use (see Derives on a generated type); an expression
macro's template declares no implementation, so nothing global appears
after the merge. A `Type` macro is of the declaring kind
because a type can stand in a signature. The requirements are checked
after the merge, against written and generated implementations
together, so two types whose derived implementations need each other
are accepted.

The first draft let any macro depend on any generated name and found an
order by iterating to a fixed point. That needed rounds, a "cannot run
yet" state and a serial prefix. The restriction costs one thing: a
declaring macro cannot use, in its own code, a type that another macro in
the same package generates. It can still use one from another package.

Macro code does not use a macro that must itself run (`count!(..)` in a
macro's body). That would need runs during the check of the closure;
the owner chose to refuse it until a real case needs it (2026-12-12,
B10). A use of a macro that is one template is placed, not run, and is
allowed.

### Derives

```
derive PartialEq using partial_eq;          // in the package that declares PartialEq

#[derive(PartialEq)]
struct P { x: u32, y: u32 }
```

`derive X using m;` names the one derive macro of a trait
(`macro.derive`). There is no other way to make a trait derivable:
`derive impl` and the shape types go. The classes (`Copy`, `Literal` and
the others) and `Model` stay derived by the compiler.

A derived implementation must meet its trait's contract
(`gen.derive.checked`). The macro writes the proof:

```
logic fn same_nil() -> @(true <==> true) { .. }
logic fn same_step(r: bool, rest: bool, p: Prop, q: Prop, hp: @(r <==> p), hq: @(rest <==> q))
    -> @((r && rest) <==> (p && q)) { .. }

macro fn same<S: DerivedModel>(s: Struct<S>) -> Impl<S: Same> {
    ..
    for f in s.fields.rev() {
        let g: Some<|T: Same| -> FieldOf<S, T>> = f.require();
        ..
        law = `same_step($r, $result, $fields_same, $claim, prove!($r <==> $fields_same), $law)`;
        result = `$r && $result`;
        claim = `$fields_same && $claim`;
    }
    ..
}
```

The full macro is the case `written-proof.accept`. The lemmas are
ordinary logic functions, checked once where they are declared. The
macro's fold builds the body and, beside it, the proof as a chain of
calls, one per field. At a use the compiler checks that chain; it does
not search (`macro.template.proof`). A declaring macro whose template
leaves a contract's proof to be found is rejected where it is declared,
so no use of a derive ever runs proof search.

The chain's shape is checked per type, not at the macro's definition. A
macro that chains wrongly is caught at its first use and reported as the
macro's fault. Checking the chain at the definition needs the fold's
accumulator to have a type that says what has been proved so far; the
owner chose to ship without that and record it as a follow-on
(2026-12-10).

The spelling of the proof inside the template uses `prove .. by`,
`prove!` for a fact in scope and `unfold!`, as in RFCs 0036 and 0046. What the rule fixes is that nothing is searched for: a
proposition is met by a fact in scope only when the two are the same
expression after the macro's values are placed, up to bound names. The
proof is the one part of a template that is not checked where the macro
is declared.

### Derives on a generated type

A macro that generates a type usually wants derives on it, and so does
its user: `serde` on a builder, equality on a model. Both are written as
derives always are.

```
macro fn builder<S>(s: Struct<S>, derive: ConstArray<Trait>) -> Items {
    ..
    let b: Struct = `
        #[derive(Clone, $derive)]                   // `Clone` fixed by the author
        struct $(concat(s.name, "Builder")) { $fields }
    `;
    `$b impl $(b.ty) { $setters }`
}

#[derive(builder(derive(PartialEq, Serialize)))]    // the rest chosen by the user
struct Request { url: u32, retries: u32 }
```

A derive written in the template is the ordinary derive macro of that
trait, run on the struct value the template just produced, inside the
same use (`macro.derive.generated`). A derive macro reads only the
syntax of the type it is given, and the outer macro holds that syntax,
so nothing is looked up across uses: there is no second pass over the
package, and uses stay independent and parallel. The cost is what
`#[derive(Clone)]` costs on a written struct of that shape.

The user's choice travels as `Trait` values (`macro.value.trait`). A
`Trait` is to a trait what `Type` is to a type: opaque, placed where a
trait is written, and only in a derive list. The nested `derive(..)` is the
spelling the language already has once, for the model type
(`#[model(derive(..))]`); it becomes the general form.

Consequences, each chosen with the owner on 2026-12-10:

- The template may use the members of a derive it fixed (`.clone()` on
  the builder above) and not those of a chosen one, which it does not
  know. It cannot ask which traits were chosen.
- A chosen derive that the generated type cannot support is an error at
  the user's entry, naming the generating macro. One case is worth
  knowing: a chosen `PartialEq` needs a model with derived relations on
  the generated type, which only the macro's author can add.
- A chosen derive that the template already fixes is an error, as two
  implementations of one trait are. Adding a fixed derive to a template
  is therefore a breaking change for the macro's users.
- "Has a derive macro for this kind of item" is checked where the macro
  is declared for a fixed derive and at the use for a chosen one; it is
  one lookup.

derive_builder (`#[builder(derive(..))]`) and strum
(`strum_discriminants(derive(..))`) arrived at the same spelling. Both
later needed to pass whole attributes through to the generated type and
its fields, and serde's attributes name functions, modules, types and
bounds, as strings. Those are left to a follow-on RFC: attribute values
that refer to functions and types, and placing a field's data attributes
on a generated field. Proverb's attributes are typed values, so
forwarding all of them is safe where those crates need a whitelist.

The owner also said that one bounded extra round of expansion would be
acceptable for a real use that this cannot serve. None is known, and the
design has none.

### Generating a function from a declaration

A function generator is a declaring macro called in item position. Its
`Fn` argument names an existing declaration. A separate `Name` supplies
the new identifier. Put the new name first by convention, as in a written
function. The macro's parameter list determines argument order. No new
binding syntax or attribute is needed.

```proverb
use std::macros::{Fn, Name};

fn note(what: Static<str>) {}

macro fn traced(name: Name, f: Fn) -> Fn {
    `fn $name $(f.signature) {
        note($(f.name));
        $f($(f.arguments))
    }`
}

fn add(a: u32, b: u32) -> u32 { a.wrapping_add(b) }
traced!("traced_add", add);

fn use_both() -> u32 { traced_add(add(1u32, 2u32), 3u32) }
```

The generated item has the meaning of the following code.

```proverb
fn traced_add(a: u32, b: u32) -> u32 {
    note("add");
    add(a, b)
}
```

The path `add` resolves in the invoking module. The macro's `note`
resolves where the macro was defined. Passing a function declaration
neither executes the function nor brings its body into the compile-time
closure. A function value, a call or a string cannot supply the handle.
The original remains callable. Calls inside it, including recursive
calls, keep their target. To expose just the generated entry point, keep
the original private and write `pub fn` in the template.

A generator can read declaration metadata such as parameter modes.
`$(f.signature)` places the complete signature, including bounds, results,
permissions and contract, with fresh binders. `$(f.arguments)` forwards
those binders to the original in their declared modes. This keeps a
dependent result tied to its own parameters. A library can also write a
different signature and an ordinary call, or return several items at once.
There is no access to a function's implementation. The template chooses
visibility and gains no trust, ABI or attributes from its input.

The compiler checks the original independently. It checks the generated
body using the callee's contract and the ordinary rules for calls. A
forwarding call must establish its preconditions and justify each promised
result, including permissions and proofs. Writing the same signature is
no proof that an arbitrary transformation preserves the contract. See
`macro.use.function` and `macro.template.proof`.

Names enter the same declaration batch as a derive. An earlier caller
can refer to `traced_add`, yet a declaring use may not take that
generated function as an input. A collision rejects the use
and publishes none of its outputs. A body-only edit of `add` leaves the
generator reusable. Ordinary dependencies such as inlining still apply.
Compare clean builds and edits against a handwritten forwarding function,
including the cost of a call if the backend retains it.

### Values the compiler holds

A parameter that is not code is a const parameter under RFC 0138: its type
is `Literal` and `Structural` (RFC 0052), so the compiler can hold the
value and compare two of them with the answer `==` would give, and its
argument is any constant expression of that type, evaluated by the
shared rules (2026-12-12, B6). Options and attribute values follow the
same rule. A splice places such a value as the literal that builds it
(B7). Text a macro computes is a `Name` (`macro.value.name`), built with
`std::macros::concat`; a string literal where a `Name` is expected is one.

```
#[derive(Model, PartialEq, Eq, Literal, Structural)]
#[model(derive(PartialEquiv, Equiv))]
struct Opts { prefix: Option<Static<str>>, upper: bool }

macro fn getters<S>(s: Struct<S>, o: Opts) -> Impl<S> { .. }

#[derive(getters(upper = true))]            // `prefix` left out: `None`
struct P { x: u32 }
```

An option may be left out only when its field is an `Option`
(owner, 2026-12-10). There is no `Default` trait in the language, and
no constructor runs to build options; each value is a constant
argument. Field defaults
written in the struct can be added later without breaking this. In
macro code `==` on such a value is done by the compiler part by part,
which is what `Structural` promises, so no generated implementation is
needed to run a macro.

### Compile time

The table separates reusable work from checks that depend on a use.
The historical measurements below describe a subset of the proposal.

What is done once, where the macro is declared: its ordinary code is
checked and core-checked like any function, as part of the package's
compile-time closure, which the package's own check then reuses; each
template is parsed,
resolved and type-checked into a typed tree with a typed hole at each
`$( )`, fields and untyped arguments being opaque types with the
required bounds; proofs that do not depend on holes are found; lemmas
are checked as ordinary logic functions.

What is done per use:

| Step | Declaring macro (derive) | Expression macro |
|---|---|---|
| Parse, resolve the template | No | No |
| Type-check the template | No | No |
| Type-check arguments | No code arguments | Yes, as for a call |
| Run the macro's ordinary code | Once per distinct observable input in the evaluator | Only if it has any; a macro that is one template does not run |
| Check `require`s and names | Yes, once for the package after the merge | Yes |
| Check a written proof | Yes, by the kernel, no search | Does not arise |
| Proof search | Never | Only for obligations that mention an argument |
| Ownership, permissions, core check of the assembled code | Yes | Yes |

The last row cannot move to the definition: each fragment is typed once,
but whether a place is moved twice or a permission is still held depends
on how the fragments were put together.

The evaluator interprets the erased runtime form of macro code, the same
form the backends take, so it has one representation to keep up with and
is compared with the three backends by the existing differential runs. It
is bounded: 10 million steps, 256 MiB and 512 frames a use. A type
parameter is opaque to macro code (B8), so the run's result records the
type arguments of each template it built and placement puts them in;
a type argument alone cannot affect that computation. Reuse requires
the same observable inputs (B9, N10). For example, `check!(x)` and
`check!(y)` may produce different text even if both arguments have the
same type and value. Key a run on its checked code and reachable helpers,
configuration, constants, arity and the subject and argument data it can
read, including token-bounded source text. A cached template still needs
fresh binding at its use, the local evidence and the current source
locations. A fixed template skips evaluation entirely.
A `Fn` argument depends on the resolved identity and visible declaration
data read by the generator. Forwarding also depends on the current
signature and contract. Do not hash a runtime body into this input.

Measured on the build (release, 2026-12-12, one machine): a package with
no macros pays nothing for them. A package whose macros run code pays
for its closure once: about 105 ms before the work below, nearly all of
it setting up `std` again (its proof context, its Core definitions
admitted again, its elaboration view copied). With `std` admitted once
per process and its program and view shared by layers, the closure of a
small macro costs about 8 ms, and the front end of a trivial program
fell from 28 ms to 0.4 ms. The owner asked for single-digit
milliseconds in place of a fast path that would skip the closure for
simple derives (2026-12-12, Q6).

The uses of declaring macros in a package are independent and run on the
shared pool. A package's signature is complete once they have run, after
the written declarations and reachable compile-time bodies needed by
these macros have been checked. Unrelated runtime bodies can wait. A
dependent needs the resulting public interface. Only a client that runs
a macro needs the checked code it can reach.

## Rules

The proposed rules are [chapter 21](../../spec/21-macros.md). Their
examples are package cases under `litmus-packages/macros/`, paper source.

| Rule | Examples |
|---|---|
| `macro.fn` | `litmus-packages/macros/compile-time-fn-at-run-time.reject.json`, `litmus-packages/macros/composed-error-propagated.reject.json`, `litmus-packages/macros/composed-requirement-unmet.reject.json`, `litmus-packages/macros/concat-at-run-time.reject.json`, `litmus-packages/macros/concat-fn-as-value.reject.json`, `litmus-packages/macros/fragment-from-helper.accept.json`, `litmus-packages/macros/macro-as-value.reject.json`, `litmus-packages/macros/macro-from-another-package.accept.json`, `litmus-packages/macros/macro-private.reject.json`, `litmus-packages/macros/square.accept.json`, `litmus-packages/macros/template-in-compile-time-fn.accept.json`, `litmus-packages/macros/template-in-run-time-fn.reject.json` |
| `macro.fn.code` | `litmus-packages/macros/helper-call.accept.json`, `litmus-packages/macros/trusted-call.reject.json`, `litmus-packages/macros/type-param-computed.reject.json`, `litmus-packages/macros/type-param-passed.accept.json`, `litmus-packages/macros/type-param-through-generic-helper.reject.json`, `litmus-packages/macros/unbounded.reject.json` |
| `macro.fn.no-macro` | `litmus-packages/macros/macro-in-function.reject.json`, `litmus-packages/macros/macro-in-template.reject.json`, `litmus-packages/macros/plain-fn-in-template.accept.json` |
| `macro.fn.tier` | `litmus-packages/macros/declaring-template-uses-macro.reject.json`, `litmus-packages/macros/expression-macro-names-generated.accept.json`, `litmus-packages/macros/expression-template-impl.reject.json`, `litmus-packages/macros/function-pending.reject.json`, `litmus-packages/macros/macro-code-uses-running-macro.reject.json`, `litmus-packages/macros/macro-fn-other-result.reject.json`, `litmus-packages/macros/needs-each-other.reject.json`, `litmus-packages/macros/needs-generated-name.reject.json`, `litmus-packages/macros/needs-own-output.reject.json`, `litmus-packages/macros/order-of-items.accept.json`, `litmus-packages/macros/same-package.accept.json` |
| `macro.value.decl` | `litmus-packages/macros/bind-variant.accept.json`, `litmus-packages/macros/param-mode.accept.json`, `litmus-packages/macros/read-declaration.accept.json`, `litmus-packages/macros/write-declaration.reject.json` |
| `macro.value.impl` | `litmus-packages/macros/derive-by-macro.accept.json`, `litmus-packages/macros/derive-macro-wrong-result.reject.json` |
| `macro.value.code` | `litmus-packages/macros/expr-source.accept.json`, `litmus-packages/macros/expr-structure.reject.json`, `litmus-packages/macros/expr-type-read.reject.json`, `litmus-packages/macros/proposition-argument.accept.json`, `litmus-packages/macros/source-compared.accept.json` |
| `macro.value.name` | `litmus-packages/macros/concat-at-run-time.reject.json`, `litmus-packages/macros/concat-fn-as-value.reject.json`, `litmus-packages/macros/name-as-expression.accept.json` |
| `macro.value.any` | `litmus-packages/macros/assume-index.reject.json`, `litmus-packages/macros/convert-back.reject.json`, `litmus-packages/macros/forget-index.accept.json` |
| `macro.value.identity` | `litmus-packages/macros/argument-break.accept.json`, `litmus-packages/macros/argument-names-template-local.reject.json`, `litmus-packages/macros/definition-site-name.accept.json`, `litmus-packages/macros/field-of-other-type.reject.json`, `litmus-packages/macros/local-does-not-capture.accept.json`, `litmus-packages/macros/unshared-name.reject.json` |
| `macro.value.var` | `litmus-packages/macros/hidden-var.reject.json`, `litmus-packages/macros/shared-var.accept.json`, `litmus-packages/macros/unshared-name.reject.json`, `litmus-packages/macros/var-never-declared.reject.json`, `litmus-packages/macros/var-wrong-type.reject.json` |
| `macro.value.generated` | `litmus-packages/macros/builder.accept.json`, `litmus-packages/macros/generated-not-returned.reject.json` |
| `macro.value.type` | `litmus-packages/macros/requirement-met.accept.json`, `litmus-packages/macros/type-compared.reject.json`, `litmus-packages/macros/type-decides-member.reject.json` |
| `macro.value.trait` | `litmus-packages/macros/chosen-trait-member.reject.json`, `litmus-packages/macros/generated-type-chosen-derive.accept.json` |
| `macro.value.array` | `litmus-packages/macros/array-at-run-time.reject.json`, `litmus-packages/macros/array-operations.accept.json` |
| `macro.template` | `litmus-packages/macros/fill-plain-for-places-nothing.reject.json`, `litmus-packages/macros/plain-fn-in-template.accept.json`, `litmus-packages/macros/template-as-argument.reject.json`, `litmus-packages/macros/template-category.reject.json`, `litmus-packages/macros/template-in-compile-time-fn.accept.json`, `litmus-packages/macros/template-in-ok.reject.json`, `litmus-packages/macros/template-named-then-ok.accept.json`, `litmus-packages/macros/template-type-renamed.reject.json`, `litmus-packages/macros/template-with-type.accept.json`, `litmus-packages/macros/template-without-type.reject.json` |
| `macro.template.leave` | `litmus-packages/macros/template-breaks-outward.reject.json`, `litmus-packages/macros/template-own-loop.accept.json`, `litmus-packages/macros/template-returns.reject.json`, `litmus-packages/macros/template-tries.reject.json` |
| `macro.template.splice` | `litmus-packages/macros/constant-as-literal.accept.json`, `litmus-packages/macros/literal-placed.accept.json`, `litmus-packages/macros/literal-struct-spliced.accept.json`, `litmus-packages/macros/name-as-expression.accept.json`, `litmus-packages/macros/name-not-identifier.reject.json`, `litmus-packages/macros/sequence-in-wrong-position.reject.json`, `litmus-packages/macros/shorthand-is-identifier-only.accept.json`, `litmus-packages/macros/splice-macro-variable-without-dollar.reject.json`, `litmus-packages/macros/splice-template-variable-with-dollar.reject.json`, `litmus-packages/macros/text-looks-up-member.reject.json`, `litmus-packages/macros/type-as-expression.reject.json` |
| `macro.template.fragment` | `litmus-packages/macros/add-on-expr.reject.json`, `litmus-packages/macros/bind-variant.accept.json`, `litmus-packages/macros/builder.accept.json`, `litmus-packages/macros/conditional-member.accept.json`, `litmus-packages/macros/empty-sequence.accept.json`, `litmus-packages/macros/fragment-from-helper.accept.json`, `litmus-packages/macros/sequence-in-wrong-position.reject.json`, `litmus-packages/macros/shared-var.accept.json`, `litmus-packages/macros/skipped-member-absent.reject.json`, `litmus-packages/macros/wrong-sequence.reject.json` |
| `macro.template.fill` | `litmus-packages/macros/fill-for-in-expression-list.accept.json`, `litmus-packages/macros/fill-for-in-expression.reject.json`, `litmus-packages/macros/fill-for-member-unrequired.reject.json`, `litmus-packages/macros/fill-for-name-after.reject.json`, `litmus-packages/macros/fill-for-required-helper.accept.json`, `litmus-packages/macros/fill-for.accept.json`, `litmus-packages/macros/fill-if-else.accept.json`, `litmus-packages/macros/fill-if-untaken-branch-typed.reject.json`, `litmus-packages/macros/fill-if-without-else-repeated.accept.json`, `litmus-packages/macros/fill-if-without-else.reject.json`, `litmus-packages/macros/fill-match-nonexhaustive-expression.reject.json`, `litmus-packages/macros/fill-match.accept.json`, `litmus-packages/macros/fill-plain-for-places-nothing.reject.json` |
| `macro.template.opaque` | `litmus-packages/macros/field-moved-without-requirement.accept.json`, `litmus-packages/macros/field-used-twice.reject.json`, `litmus-packages/macros/fill-for-member-unrequired.reject.json`, `litmus-packages/macros/member-without-requirement.reject.json` |
| `macro.template.scope` | `litmus-packages/macros/escapes-scope.reject.json`, `litmus-packages/macros/function-scope.reject.json`, `litmus-packages/macros/used-in-scope.accept.json` |
| `macro.template.proof` | `litmus-packages/macros/function-contract-broken.reject.json`, `litmus-packages/macros/function-contract.accept.json`, `litmus-packages/macros/proof-left-to-search.reject.json`, `litmus-packages/macros/written-proof.accept.json` |
| `macro.use.params` | `litmus-packages/macros/const-param-expression.accept.json`, `litmus-packages/macros/const-param-names-generic.reject.json`, `litmus-packages/macros/function-mutable.reject.json`, `litmus-packages/macros/function-positional.accept.json`, `litmus-packages/macros/options-with-code.reject.json`, `litmus-packages/macros/proposition-argument.accept.json`, `litmus-packages/macros/subject-bound-on-parameter.accept.json`, `litmus-packages/macros/vec-parameter.reject.json` |
| `macro.use.call` | `litmus-packages/macros/argument-type.reject.json`, `litmus-packages/macros/expected-type-flows.accept.json`, `litmus-packages/macros/function-call-input.reject.json`, `litmus-packages/macros/function-forward.accept.json`, `litmus-packages/macros/mixed-element-types.reject.json`, `litmus-packages/macros/pattern-argument.reject.json`, `litmus-packages/macros/result-type-unnamed.reject.json`, `litmus-packages/macros/square.accept.json`, `litmus-packages/macros/wrong-position.reject.json` |
| `macro.use.attribute` | `litmus-packages/macros/bare-attribute.reject.json`, `litmus-packages/macros/builder.accept.json`, `litmus-packages/macros/derive-macro-by-name.accept.json`, `litmus-packages/macros/derive-wrong-subject.reject.json`, `litmus-packages/macros/function-attribute.reject.json`, `litmus-packages/macros/macro-on-field.reject.json`, `litmus-packages/macros/wrong-subject.reject.json` |
| `macro.use.function` | `litmus-packages/macros/assign-name.reject.json`, `litmus-packages/macros/body-source.reject.json`, `litmus-packages/macros/failed-use-adds-nothing.reject.json`, `litmus-packages/macros/fill-match.accept.json`, `litmus-packages/macros/function-alias.accept.json`, `litmus-packages/macros/function-body.reject.json`, `litmus-packages/macros/function-call-input.reject.json`, `litmus-packages/macros/function-contract-broken.reject.json`, `litmus-packages/macros/function-contract.accept.json`, `litmus-packages/macros/function-forward.accept.json`, `litmus-packages/macros/function-generic.accept.json`, `litmus-packages/macros/function-input-again.reject.json`, `litmus-packages/macros/function-logic.reject.json`, `litmus-packages/macros/function-mut-ref.accept.json`, `litmus-packages/macros/function-mutable.reject.json`, `litmus-packages/macros/function-name-conflict.reject.json`, `litmus-packages/macros/function-pending.reject.json`, `litmus-packages/macros/function-positional.accept.json`, `litmus-packages/macros/function-scope.reject.json`, `litmus-packages/macros/function-siblings.accept.json`, `litmus-packages/macros/new-body-type.reject.json`, `litmus-packages/macros/param-mode.accept.json`, `litmus-packages/macros/successful-use-adds-function.accept.json` |
| `macro.use.variadic` | `litmus-packages/macros/expected-type-flows.accept.json`, `litmus-packages/macros/mixed-element-types.reject.json`, `litmus-packages/macros/no-variadic-arguments.accept.json`, `litmus-packages/macros/options-after-variadic.accept.json`, `litmus-packages/macros/variadic-not-last.reject.json` |
| `macro.use.options` | `litmus-packages/macros/assignment-in-braces.accept.json`, `litmus-packages/macros/assignment-needs-braces.reject.json`, `litmus-packages/macros/derive-positional-argument.reject.json`, `litmus-packages/macros/literal-placed.accept.json`, `litmus-packages/macros/literal-struct.accept.json`, `litmus-packages/macros/option-left-out.accept.json`, `litmus-packages/macros/option-required.reject.json`, `litmus-packages/macros/options-after-variadic.accept.json`, `litmus-packages/macros/options-not-structural.reject.json`, `litmus-packages/macros/options-with-code.reject.json`, `litmus-packages/macros/options.accept.json`, `litmus-packages/macros/positional-options.reject.json`, `litmus-packages/macros/unknown-option.reject.json` |
| `macro.use.const` | `litmus-packages/macros/const-param-expression.accept.json`, `litmus-packages/macros/option-constant.accept.json`, `litmus-packages/macros/option-size-through-call.reject.json`, `litmus-packages/macros/option-with-size.reject.json` |
| `macro.use.expansion` | `litmus-packages/macros/argument-returns.accept.json`, `litmus-packages/macros/bound-once.accept.json`, `litmus-packages/macros/held-across-argument.reject.json`, `litmus-packages/macros/held-then-unrelated.accept.json`, `litmus-packages/macros/new-body-type.reject.json`, `litmus-packages/macros/placed-twice.reject.json` |
| `macro.derive` | `litmus-packages/macros/derive-by-macro.accept.json`, `litmus-packages/macros/derive-macro-by-name.accept.json`, `litmus-packages/macros/derive-macro-elsewhere.reject.json`, `litmus-packages/macros/derive-macro-wrong-result.reject.json`, `litmus-packages/macros/derive-wrong-subject.reject.json`, `litmus-packages/macros/no-way-to-derive.reject.json`, `litmus-packages/macros/requirement-met.accept.json`, `litmus-packages/macros/shared-var.accept.json`, `litmus-packages/macros/two-derive-macros.reject.json`, `litmus-packages/macros/written-proof.accept.json` |
| `macro.derive.generated` | `litmus-packages/macros/chosen-derive-duplicate.reject.json`, `litmus-packages/macros/chosen-derive-no-parameter.reject.json`, `litmus-packages/macros/chosen-derive-unmet.reject.json`, `litmus-packages/macros/generated-type-chosen-derive.accept.json`, `litmus-packages/macros/generated-type-fixed-derive.accept.json` |
| `macro.attr` | `litmus-packages/macros/attribute-not-structural.reject.json`, `litmus-packages/macros/attribute-twice.reject.json`, `litmus-packages/macros/attribute-value.accept.json`, `litmus-packages/macros/conditional-member.accept.json`, `litmus-packages/macros/error-at-field.reject.json`, `litmus-packages/macros/macro-on-field.reject.json`, `litmus-packages/macros/names-from-attributes.accept.json`, `litmus-packages/macros/skipped-member-absent.reject.json` |
| `macro.require` | `litmus-packages/macros/composed-requirement-unmet.reject.json`, `litmus-packages/macros/fill-for-required-helper.accept.json`, `litmus-packages/macros/require-generic-target.reject.json`, `litmus-packages/macros/require-without-target.reject.json`, `litmus-packages/macros/requirement-as-test.reject.json`, `litmus-packages/macros/requirement-message.reject.json`, `litmus-packages/macros/requirement-met.accept.json`, `litmus-packages/macros/requirement-unmet.reject.json`, `litmus-packages/macros/requirements-in-a-cycle.accept.json`, `litmus-packages/macros/subject-bound-on-parameter.accept.json` |
| `macro.require.bounds` | `litmus-packages/macros/bound-missing.reject.json`, `litmus-packages/macros/bound-written.accept.json` |
| `macro.error` | `litmus-packages/macros/composed-error-propagated.reject.json`, `litmus-packages/macros/err-without-result.reject.json`, `litmus-packages/macros/error-at-field.reject.json`, `litmus-packages/macros/error-not-returned.accept.json`, `litmus-packages/macros/error-returned.reject.json`, `litmus-packages/macros/helper-error-handled.accept.json`, `litmus-packages/macros/template-in-ok.reject.json`, `litmus-packages/macros/template-named-then-ok.accept.json` |
| `macro.error.atomic` | `litmus-packages/macros/failed-use-adds-nothing.reject.json`, `litmus-packages/macros/successful-use-adds-function.accept.json` |
| `macro.collision` | `litmus-packages/macros/collides-with-written.reject.json`, `litmus-packages/macros/function-name-conflict.reject.json`, `litmus-packages/macros/generated-names-distinct.accept.json`, `litmus-packages/macros/members-collide.reject.json`, `litmus-packages/macros/two-macros-one-name.reject.json` |
| `macro.model.derived` | `litmus-packages/macros/derived-model-by-hand.reject.json`, `litmus-packages/macros/derived-model-not-required.reject.json`, `litmus-packages/macros/derived-model-required.accept.json`, `litmus-packages/macros/derived-model-written.reject.json` |
| `gen.derive` | `litmus-packages/macros/derive-by-macro.accept.json`, `litmus-packages/macros/derive-list.accept.json`, `litmus-packages/macros/no-way-to-derive.reject.json` |
| `gen.impl.no-blanket` | `litmus-packages/macro-boundaries/universal.accept.json`, `litmus-packages/macro-boundaries/universal.reject.json` |
| `mod.prelude` | `litmus-packages/macros/literal-struct.accept.json`, `litmus-packages/macros/derived-model-by-hand.reject.json` |
| `gen.derive.impl` | `litmus-packages/macros/derive-impl-retired.reject.json` |

The existing rules this RFC would revise (`gen.derive`, `gen.derive.impl`,
the three `gen.derive.shape` rules, `types.class.derive.compiler`,
`logic.forms`, `overview.non-goals`, `builtin.syntax`, `cfg.helpers` and
`syntax.attr`) are listed with their
revisions at the end of chapter 21. `builtin.syntax` today says that
user definitions in the `!` namespace are rejected and that there is no
general macro facility; that sentence goes. The accepted record
`design/derivation.md` is superseded in its parts on `derive impl` and
shape types, and accepted RFC 0004's citation of `gen.derive.impl` is
revised with it. Their accepted texts are not edited in this pull
request. The wording changes to `types.class.derive.compiler`,
`logic.forms` and `overview.non-goals` remove or replace a sentence about
what the language lacks, which no example tests.

RFC 0044 (impl termination) has a rule 4 for
`derive impl`; with `derive impl` withdrawn that rule has no subject, and
a derived implementation is checked by the general rule like a written
one. The transition depends on preserving blanket implementations used
by the lifetime library. A user attribute value has a `Literal + Structural`
type (`macro.attr`). The language item annotation remains privileged.

`gen.derive.impl` has one rejected case and no accepted one: the rule is
withdrawn, and the case records that the form is rejected.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | A macro is not a value and has no type. The types of `std::macros` are ordinary declarations whose operations the evaluator provides. Generic parameters of a macro are the indices of its values (`Struct<S>`, `Expr<T>`) |
| Contracts, logic and proofs | A use means its expansion, so contracts are those of the generated code. Declaring macros write their proofs from lemmas (`macro.template.proof`). The kernel checks every assembled proof |
| Ownership and permissions | Macro code holds no permission but `Abort`. Generated code is checked for ownership where it is placed; an argument placed twice is evaluated twice |
| Erasure and runtime behavior | Nothing of a macro reaches the compiled program but the code it generated |
| Modules, compilation and caching | The uses of declaring macros run before the rest of the package is type-checked, in dependency order, with independent uses in parallel. Their code and constant arguments can rely on earlier derives (`macro.fn.tier`). A cached result must preserve every observable input, including source text (B9, N10). A macro is exported with `pub` and imported with `use` like a function, and a package exports its macros and compile-time-only functions with their checked templates. A template may name a private item of the macro's module, and that stays valid where the macro is used. RFC 0050 removes glob imports, so a generated name cannot silently take the place of a glob-imported one |
| C interoperability | None. A macro cannot call foreign code |
| Diagnostics | An error is reported at the use and at the part of the subject or argument it concerns (`macro.error`), in the user's terms. A fault inside a macro names the macro. No message shows generated names or compiler terms |
| Trust model and Lean model | No new trust: generated core is checked like any core, and the evaluator's output is only code to be checked. The Lean model gets the template and expansion semantics, with full expansion as the reference the compiler is compared against |

## Alternatives

- **Keep `derive impl` beside macros.** Proposed in the review and
  rejected by the owner: two ways to derive, and the shape cannot name
  fields or read attributes.
- **Expand first, check after** (Rust). Simplest to build. Every use pays
  for parsing, resolving and type-checking the template again, errors
  point into generated code, and a derive's proof would be searched for
  at every use. Rejected by the owner on compile time.
- **A fixed point over which macros can run** (first draft). More
  programs accepted; rounds, a serial prefix and a "cannot run yet"
  error. Replaced by the two kinds.
- **Companion functions from a macro on a function.** Cut: the generated
  name is not visible at its uses.
- **Tokens as arguments.** Lets a macro define its own syntax. Then
  tools, the formatter and the parser cannot see inside a use, and the
  macro must parse.
- **A typed fold**, so that the proof chain is checked at the macro's
  definition. Deferred by the owner; see Unresolved.
- **Staging** (Zig `comptime`, two-level type theory): no templates;
  compile-time parameters and `comptime if`/`for` over a type's fields
  in ordinary code. Studied 2026-12-11 with typed tree builders as a
  third option. The owner kept templates as literals of code types and
  took from staging what fits them: plain functions as helpers, fillers,
  and requirements carried in types.
- **`macro fn` helpers** (the first version of this draft). One keyword
  visible at the declaration; replaced by the signature rule (Q3).
- **Requirements as facts** (`f.ty.require(Same);` then use the field).
  Short, but the bound flows through macro code as a fact; replaced by a
  typed value (Q2).
- **A header fast path**: place a macro whose code is only filler
  headers without loading its closure. Rejected (Q6) for one general
  path made cheap.
- **A `Compile` permission** for compile-time-only operations. Not
  needed while code types mark them (Q4).

## Prior art

| System | Like this design | Unlike |
|---|---|---|
| Scala 3 quotes and splices | Typed `Expr[T]`, quotes with splices, checked at the definition | Full reflection over expression trees; cannot add visible members to a type in its stable form |
| Swift macros | Attached and freestanding roles | Works on syntax in a separate process; each expansion is type-checked |
| Rust | `#[derive]`, attribute and call forms | Tokens in and out; no type information; checked at each use |
| derive_builder, strum (Rust) | `builder(derive(..))`, `strum_discriminants(derive(..))`: the user chooses derives for a generated type | Tokens; attributes copied by whitelist because they are untyped |
| Zig `comptime` | The meta language is the language | Types are values; checked at each instantiation |
| Haxe build macros | Add members to a type during typing | A macro may read other types, so results depend on an unspecified order |

The rule that a declaring macro sees only an item's own syntax is the
lesson of Haxe. None of these systems proves anything about generated
code; the lemma chain is this design's own.

## Evidence

- **Spikes of the first draft** (branch `macros-build-1`, directory
  `spikes/macros`): on toy languages, a definition check that agrees with
  checking every expansion for typing, ownership, early exits and facts.
  They still apply to templates. The pipeline spike's fixed point is no
  longer the design.
- **The first build** (PR #69) is not the basis of this design. It is a
  source-text preprocessor ahead of name resolution, and its own
  benchmark is slower with macros than with the code written out (1,333
  ms against 851 ms for 50,000 uses). Its cases, its diagnostics and its
  evaluator tests are reused.
- **The proof spike** (branch `claude/macro-proof-spike`,
  `spikes/macro-proofs`, 2026-12-10): seven lemmas admitted once into the
  compiler's proof kernel; for `PartialEq` and `Clone` on structs of 1 to
  64 fields, the per-type chain is accepted by both the Rust kernel and
  Lean's, and a wrong chain is rejected. `PartialEq` on 8 fields checks
  in 121 microseconds, 2.6 times less than with the lemma's body written
  out at each field. It covers the kernel step only: not the generated
  function's runtime code, enums or generic types.

Not established: the cost of the typed-tree template check and of the
evaluator at the scale of the first build's benchmark (Compile time has
the small measurements); the step from the conjunction of the fields'
equalities to the type's own equivalence (one `unfold!` per type); proofs
for enums.

## Implementation

Each step is a vertical slice from parser to core, with the Lean model
first, and is measured against the benchmark of the first build (10,000
functions, 50,000 uses). Steps 1 to 3 and the placement of declaring
uses (part of step 4) are built on PR #174 in the forms of the first
version of this draft; step 3a brings them to this revision.

1. Expression macros that are one template: grammar, `macro fn`, typed
   tree with holes, use as a typed call, elaboration of the stitched
   tree. No evaluator.
2. The evaluator over the erased runtime form, as a fourth backend of
   the differential run, with the budget.
3. `std::macros` as language items; ordinary code in macros; fragments.
   3a. This revision: helpers as plain functions by their signatures;
   `$for`, `$if`, `$match` (Lean grammar, typing a `$for` body as a
   generic body, placement repeating a body); per-field `require` into
   `Some` (after the `Some` RFC); const parameters by RFC 0138's
   evaluation; opaque type parameters; the two splice errors.
4. Declaring macros: `derive`, `derive X using m`, the two kinds, names
   merged and collisions, in parallel.
5. Written proofs: lemmas in `std`, `macro.template.proof`, and the std
   derives (`PartialEq`, `Eq`, `Clone`, `Debug`, `Hash`, `Ord`) as
   macros. `derive impl` and the shape types are removed here.
6. Function generators, declaration handles, signature and argument splices, and data attributes.
7. Macros across packages.
8. Later, as its own RFC: `assert!`, `assert_eq!` and `debug!` as `std`
   macros.

## Unresolved questions

Recorded in [the issue](../../issues/macro-choices.md). N1 to N3 are
decided; N4 and N5 are deferred and block nothing here:

- **N1. `macro fn` or `macro`.** Decided 2026-12-10: `macro fn`.
- **N2. `#[when(p, a)]` or `#[cfg_attr(p, a)]`.** Decided 2026-12-10:
  `cfg_attr` as specified in `cfg.helpers`. The attribute set follows
  `syntax.attr`, including the nested `Model(derive(..))` spelling.
  This proposal extends derive entries. Function generators use bang calls.
- **N3. A derive macro that adds a type with a computed name**
  (`#[derive(builder)]` adding `RequestBuilder`). Decided 2026-12-10:
  allowed. The name is written in the user's own code where the type is
  used, and a wrong guess is an ordinary "nothing named" error.
- **N4. The typed fold** for checking a proof chain at the macro's
  definition. Deferred by the owner on 2026-12-10 to a follow-on RFC.
- **N5. Logical types as constant arguments** (`Nat`). With S7 of RFC
  0052.

Found by the build of step 1 (PR #174) and put to the owner:

- **B1. How a template's kind is known.** Decided 2026-12-10: the parser
  reads it from the type name as written (`macro.template`), so a file
  is parsed once, before any name is resolved.
- **B2. `return` and `?` in a template.** Decided 2026-12-10: rejected
  where the macro is declared (`macro.template.leave`). An argument may
  hold them.
- **B3. `Ok(`..`)` as a macro's result.** Decided 2026-12-11: no
  exception. A template is named by a typed `let`, then returned in
  `Ok`. The five examples are rewritten so, and `template-in-ok.reject`
  records the rule.
- **B4. What a step is.** Decided 2026-12-10: one step for each call
  entered, each iteration of a loop, and each scalar that an operation on
  a whole struct, enum or array touches (`macro.fn.code`). The count does
  not depend on how the compiler lowers a statement, and it bounds the
  time of a use: a loop that copies a large array each turn is charged
  for the copies. Two alternatives were set aside: calls and iterations
  alone, which do not bound time; and every lowered statement, which
  would let a use near the bound pass on one compiler and fail on the
  next.
- **B5. What the 256 MiB count.** Decided 2026-12-12: eight bytes for
  each scalar the local variables of the calls in progress can hold, the
  same on every target (`macro.fn.code`). Macro code has no other
  storage, since it cannot allocate. Storage nothing was written to
  costs no step, so a call costs the same whatever the sizes of its
  locals.
- **B6 to B10.** Decided 2026-12-12 and written into the rules: const
  parameters (B6), what a splice places (B7), opaque type parameters
  (B8), one run per distinct observable input (B9, N10),
  macro code using a running macro refused (B10, against the author's
  recommendation of one bounded extra round).

After the study "Macros as typed code literals", decided 2026-12-12 one
at a time (the issue has the reasoning): Q1 fillers, with `+=` kept as
`std` operations; Q2 per-field `require` into `Some`; Q3 helpers are
plain functions, compile-time only by their signatures; Q4 no `Compile`
permission; Q5 template kinds still read from written types; Q6 no fast
path, the closure made cheap instead.

Open, and needed before this RFC is accepted:

- **S1. `Some` with a hidden type per compile-time value.** `require`
  gives each field its own `Some` value whose hidden type is that
  field's type. RFC 0066
  must allow a compile-time value of a `Some` type to hide a type of its
  own, distinct from another value's of the same written type. The
  thread has agreed to carry it, limited to compile-time values.

Carried from the first draft and unchanged: M2's remaining half, proofs
for enums and generic types, is build work under step 5 and is not shown
by any spike.

Decided by the owner on 2026-12-10 after the review, and written into
the rules: R1, a field's type is opaque and `require` gives its members
(`macro.template.opaque`); R2, macro items only in a `macro fn`
(`macro.fn`; since widened by Q3 to compile-time-only functions); R3, only `Option` options may be left out and constant
arguments have no `size_of` (`macro.use.options`, `macro.use.const`);
R4, text introduces a name and never looks one up
(`macro.template.splice`). The later owner decision replaces R5 with
read-only function inputs (`macro.use.function`).

Written by the author in answer to the review, then put to the owner
one by one and decided on 2026-12-10:

- **N6.** Decided differently from the author's first answer: a
  generated type may carry derives, fixed by the template or chosen by
  the user with a nested `derive(..)`, run inside the same use; a
  duplicate is an error. Still excluded: `name!(..)` of a macro inside a
  declaring macro's template.
- **N7.** A `Type` macro is of the declaring kind, because a type can
  stand in a signature. It names only written declarations; a generated
  type is named directly where it is used.
- **N8.** An expression macro's template declares no implementation and
  carries no `derive`. An implementation is global even inside
  a block, and expression macros run while bodies are being checked.
- **N9.** `e.require()` on an untyped `Expr`, for variadic macros over
  arguments of different types; since Q2 its bound is in the type of
  its target.
- **N10.** A macro may branch on an argument's `source` text, since
  `Static<str>` is comparable. The text is pinned: first token to last,
  what is between them as written, nothing at the ends
  (`macro.value.code`). Nothing about types leaks through it.
- **N11.** The class `DerivedModel` (`macro.model.derived`): the
  compiler gives it with `#[derive(Model)]`, a derive macro whose proofs
  open the subject's model requires it, and a use on a type with a
  hand-written model is an unmet requirement at the derive entry. The
  owner asked for a trait in place of a special operation, and then
  whether a hand-written model that is field by field in nature could
  have it. Deferred: that needs either a per-type obligation or a
  conversion to the derived model type with round-trip laws, which
  brings back the shape types; `DerivedModel` can later imply such a
  trait without changing a macro that requires it.

The earlier draft received a fresh-session adversarial review on 2026-12-10. Its findings
and responses are in the issue log. This refresh still needs review. The reviewer ran
`cargo xtask check` and nothing else: there is no macro grammar on main,
so every case here is paper source and each verdict is a reading of the
rules.
