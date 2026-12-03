# RFC 0006: Macros

- **Status:** draft
- **Issue:** issues/macro-choices.md
- **Supersedes:** none

## Summary

Add macros to Proverb. A macro is a function, written in Proverb and run
by the compiler, that takes declarations, expressions, types and
constants and returns expressions, types or new declarations. The code it
generates is written in templates.

**What a macro means is what its expansion means.** A use of a macro is
accepted exactly when the code it expands to is accepted, and behaves as
that code behaves. Everything in this RFC about checking a template once,
or checking less at a use, is a way for the compiler to reach the same
verdict with less work. It never changes the verdict, and the generated
core is checked by the core checker like any other core.

This draft is written to be handed to an implementer. It has four parts:
the design ([Design](#design)); what was tested and what was not
([Evidence](#evidence)); an order of work with a test for each step
([Implementation guide](#implementation-guide)); and what is decided,
assumed and open ([Decisions](#decisions)).

The language's records said it would have no macros. At the owner's
direction this pull request removes those statements; the changelog says
what each said. `gen.derive` no longer says a derive is not a macro. The structural shape
of [design/derivation.md](../derivation.md) (accepted) remains (M1), but
its `derive impl` form is retired in favor of a derive macro that goes
through the shape (M24), which revises `gen.derive` and
`gen.derive.impl`;
[design/compile-time.md](../compile-time.md) (proposed) still rejects
compile-time code that computes types, and its objections are answered
under [Alternatives](#alternatives).

It depends on three things that are not built: a compile-time evaluator
([macro-evaluator](../../issues/macro-evaluator.md), shared with
[constant-functions](../../issues/constant-functions.md)), defaults for
generic parameters, and a rule for which expressions may be generic
arguments (both tracked on the RFC 0003 branch).

Its proposed rules are [chapter 19](../../spec/19-macros.md) of the
specification, with 95 package cases as paper examples. No part of the
compiler implements it. What has been run is four
spikes on toy languages, under [spikes/macros](../../spikes/macros/README.md).
The repository uses "package" for the unit of compilation; the owner
intends to rename it "crate", and this text will follow.

## Motivation

Four programs the language cannot express today.

A builder: a second type whose fields and method names are computed from
the first.

```proverb
#[derive(Builder)]
struct Request { url: String, retries: u32 }

let r = RequestBuilder::new().with_url(u).with_retries(3).build();
```

A serializer with per-field options, which
[derivation](../derivation.md) records as not designed.

```proverb
#[derive(Serialize)]
struct User {
    #[attr(Rename { to: "id" })] user_id: u64,
    #[attr(Skip)] cache: Cache,
}
```

A format string checked against its arguments.

```proverb
let s = format!("{} has {:?}", name, items);
```

A wrapper around a function that keeps its signature.

```proverb
#[instrument(level = Level::Debug)]
fn load(path: &Path) -> Result<Config, Error> { .. }
```

The two usual objections to macros are that they slow compilation and that
they are a second language. A profile of rustc 1.97 on a generated crate
of 200 structs and 60 enums with `serde` and standard derives shows where
the time goes. This was measured on a two-core machine with incremental
compilation off:

| Stage | Time | Share of a check build |
|---|---|---|
| Macro expansion | 0.84 s | 11% |
| Parsing and name resolution of the result | 0.44 s | 6% |
| Type checking the expanded code | 2.49 s | 34% |
| Borrow checking the expanded code | 2.81 s | 38% |
| Whole check build | 7.4 s | |
| Building the macro crates first (serial) | 13.1 s | |

The 3,532 source lines expand to 125,650. Running the macro is a small
cost. The large costs are checking the expansion again at every use, and
compiling the macro crates before anything else can start. The design
below is aimed at those two.

## Design

### A macro is a function

```proverb
macro fn builder<S>(s: Struct<S>) -> Struct {
    let mut b: Struct = `struct $(s.name + "Builder") {
        $(for f in s.fields { `$f: Option<$f.ty>,` })
    }`;
    b.add_impl(`impl $b.ty {
        $(for f in s.fields {
            `fn $("with_" + f.name)(mut self, v: $f.ty) -> Self {
                self.$f = Some(v); self
            }`
        })
        fn build(self) -> Option<S> {
            Some(S { $(for f in s.fields { `$f: self.$f?,` }) })
        }
    }`);
    b
}
```

A macro function has two kinds of code, and the compiler treats them
differently throughout.

- **Ordinary code** is everything outside backticks. It is Proverb,
  restricted to what the compile-time evaluator can run: pure functions
  over constants, strings, lists, options, user structs and enums, and
  the values below. It may call such functions from any package. It has
  no I/O, no foreign or trusted calls, and its evaluation is bounded. It
  decides *what* is generated: which items, which members, their names.
- **Template insides** are the code between backticks. They are the code
  that is generated.

Names are strings. `s.name + "Builder"` is a `str`; placed where a name is
expected it becomes that name. Whether it is a legal identifier is checked
when the macro is used.

### Values

**Declarations** describe things that exist.

```proverb
enum Decl<S = Any> {
    Struct(Struct<S>), Enum(Enum<S>), Fn(Fn), Trait(Trait),
    Impl(Impl<S>), TraitImpl(TraitImpl<S>), Static(Static),
}

struct Struct<S = Any>  { name: str, ty: Type<S>, generics: List<Generic>,
                              fields: List<Field<S>>, attrs: Attrs, vis: Vis, span: Span }
struct Enum<S = Any>    { name: str, ty: Type<S>, generics: List<Generic>,
                              variants: List<Variant<S>>, attrs: Attrs, vis: Vis, span: Span }
struct Variant<S = Any> { name: str, index: usize, owner: Type<S>,
                              fields: List<Field<S>>, attrs: Attrs, span: Span }
struct Field<S = Any>   { name: str, index: usize, owner: Type<S>,
                              ty: Type, attrs: Attrs, vis: Vis, span: Span }

struct Fn      { name: str, sig: Signature, params: List<Param>, body: Expr,
                 is_method: bool, attrs: Attrs, vis: Vis, span: Span }
struct Param   { name: str, index: usize, mode: Mode, ty: Type, attrs: Attrs, span: Span }
enum   Mode    { Value, Ref, RefMut }

struct Trait   { name: str, generics: List<Generic>, methods: List<Fn>, attrs: Attrs, span: Span }
struct Impl<S = Any>
               { self_ty: Type<S>, methods: List<Fn>, attrs: Attrs, span: Span }
struct TraitImpl<S = Any, Tr = Any>
               { self_ty: Type<S>, of: Trait, methods: List<Fn>, attrs: Attrs, span: Span }
struct Static  { name: str, ty: Type, attrs: Attrs, vis: Vis, span: Span }
```

- A tuple struct has fields named `"0"`, `"1"`.
- `&` is a mode of a parameter or of a `needs` or `gives` entry, never
  part of a type. `Param.ty` is the type alone.
- **`Signature` is opaque and complete** (M21). It holds everything a
  function's signature has: generics, parameters with modes, the result
  and its mode, `needs` and `gives` with their names and modes, dependent
  results. `f.sig` can be placed whole in a template, to declare a
  function with the same signature. The public fields of `Fn` are a
  summary for reading. A macro does not rebuild a signature from them.

**Code** can be placed in a template and asked for the fields shown.

```proverb
struct Expr<T = Any> { span: Span, source: str }
struct Pat<T = Any>  { span: Span, source: str }
struct Type<T = Any> { .. }
```

**Constants** are everything else a macro may take: `bool`, integers,
`str`, and enums, structs, tuples, `Option` and `List` built from them.
The argument is a constant expression in the caller's scope.

Four things about these values are not what the struct syntax suggests,
and the compiler supplies them (M22):

- **`Any` is an index, not a type a value has.** `Expr<Any>`, which is
  what plain `Expr` means, is "an expression of some type the compiler
  knows and this macro has not named". `Expr<T>` is an expression known to have type `T`. A value
  indexed by a type converts implicitly to the same value indexed by
  `Any`.
- **A value carries identity, not spelling.** A `Field` placed in a
  template is that field, not a name to be looked up again. A local a
  template introduces is a new binding no other code can name. A
  reference written in a template resolves where the macro is defined.
- **A type created by a macro is named through its binding.** After
  ``let b: Struct = `struct ..`;`` the type is `b.ty`, `b.fields` are its fields,
  and `b.add_impl(i)` requires `i`'s self type to be `b.ty`. Two generated
  types are different types even if their names are the same string.
- **`v.bind()` returns one value** for a variant: a pattern, and the
  expressions it binds, one per field, each known to have that field's
  type. Two calls give two patterns with separate bindings whose parts
  correspond field by field.

`TraitImpl`'s second parameter is a value parameter of type `Trait`, so
`TraitImpl<S, PartialEq>` is an implementation of `PartialEq` for `S`.

**What a macro may not see** (M18, M20). `Type` cannot be compared or
matched, and cannot be traced back to a declaration. In code that decides
names or signatures, nothing about a type can be inspected at all. In
code that generates the inside of a function body, a type with no open
type parameter may be compared for equality and asked its size, which is
the target's.

### Templates

A template is code between backticks. It is an ordinary expression of the
code around it, and its value is an `Expr`, `Pat`, `Type` or declaration
value. Which one, and so how it is parsed, comes from the type expected
of it: in `Ok(`impl S {}`)` with a result of `Result<Impl<S>, Error>`,
`Ok` expects an `Impl<S>`, so the template is an implementation. A
template must have an expected type. A `let` that binds one states it:
``let b: Struct = `struct ..`;``.

`$( .. )` is the one way to leave a template. What is inside it is
ordinary code, evaluated when the macro runs, and its value is placed at
that position. `$name` and `$name.field` are short for `$(name)` and
`$(name.field)`.

| Value | Position | Becomes |
|---|---|---|
| `str` | a name | that name |
| `str`, integer, `bool`, other constants | an expression | a literal |
| `Field`, `Variant` | a member or constructor | that member |
| `Type` | a type | that type |
| `Expr`, `Pat` | an expression, a pattern | itself |
| `Signature` | after `fn` | the whole signature, name included |
| `Fn`, `Static` | an expression | a reference to it |
| `Trait` | a trait position | a reference to it |

Rules particular to templates:

- A `for` directly inside `$( .. )` collects: its value is the values of
  its body, in order. An `if` without `else` contributes nothing when
  false.
- A template for part of a construct (one field, one match arm, one
  statement) may appear only inside the `$( .. )` whose position gives it
  a category. It cannot be bound, stored or returned. Whole expressions,
  patterns, types and declarations can.
- An expression that mentions a variable bound inside a template must not
  be placed outside the scope of that binding. The definition is rejected
  where this can be seen; a check when the macro runs is the backstop.

### Using a macro

The signature decides where a macro may be used.

| Signature | Use | Effect |
|---|---|---|
| First parameter is a declaration type | `#[name(..)]` on an item of that kind | Returned declarations are added beside the item |
| First parameter is `&mut` a declaration type | the same | The macro may also change the item |
| No declaration parameter; returns `Expr` | `name!(..)` in an expression | Replaced by the result |
| The same; returns `Type`, `Pat` or declarations | `name!(..)` in a type, a pattern or a module | Replaced by the result |

- **Data attributes.** Attributes on fields, variants and parameters are
  never macros. They are written `#[attr(Value)]` with a constant of a
  declared type and read with `f.attrs.has<Skip>()` and
  `f.attrs.get<Rename>()`. `attr` is also allowed on statics and
  functions.
- **Arguments** are parsed by the parameter's type: `Expr` takes an
  expression, `Pat` a pattern, `Type` a type, anything else a constant
  expression. The arguments of `name!(..)` are kept as balanced text until
  `name` is resolved. A macro cannot define a macro.
- **Variadics.** A last parameter written `..xs: List<X>` takes the
  remaining arguments.
- **Options** are one struct parameter; `key = value` in an attribute
  fills its fields, and unwritten fields take the struct's default.
- **Changing an item.** A macro with a `&mut` subject may assign a
  function's `body` and nothing else. Name, signature and contract are
  unchanged by construction. Macros without `&mut` on one item do not
  depend on their order; those with it run in the order written.
- **`needs` on a macro** states what its result takes from the scope
  where it is used.
- **`#[derive(X)]`** (M10). `derive X using m;`, written in the package
  that declares the trait `X`, makes the macro `m` the derive macro of
  `X`. `m` takes a struct, enum or declaration of `S` and gives
  `TraitImpl<S, X>`. A trait has at most one. `#[derive(X)]` on an item
  runs it, and is an error for a trait with none. `derive impl` is
  retired (M24): a trait whose implementation follows from its shape
  gets a derive macro that goes through the shape, as in
  `gen.derive.impl`. The classes and `Model` are derived by the compiler
  as before. Which macro derives
  a trait is part of the package's signature and is read while
  declarations are collected; finding it never requires checking a body
  or a generated implementation. A macro that implements a trait by
  another route is used by its own name.

### Obligations and errors

`require` states a condition on the macro's arguments that the compiler
must establish at each use.

```proverb
f.ty.require(Serialize);       // this field's type implements Serialize
d.require_fields(PartialEq);   // every field's type implements PartialEq
args[i].require(Display);      // this argument's type implements Display
```

It returns nothing. A macro cannot ask whether a trait is implemented and
branch on the answer. When it fails at a use, the compiler reports it at
the field or argument, naming the macro that required it.

For a generic type, the bounds of a generated implementation
(`impl<A: Eq> Eq for Pair<A>`) are written in the template. They are not
inferred from `require`; a `require` is checked under them.

Errors (M8). A macro's ordinary code is typed as any function's is, so a
macro that can fail says so in its result and returns `Ok` or `Err` on
every path; one whose result is not a `Result` cannot return `Err`.

```proverb
struct Error { span: Span, message: str, notes: List<(Span, str)> }

macro fn format(fmt: str, ..args: List<Expr>) -> Result<Expr<String>, Error>
```

- A helper's `Err` is an ordinary value its caller can handle.
- An `Err` returned by the macro itself becomes a compiler error at its
  span, with the use of the macro noted.
- A failed `require`, or any other failed obligation, is not a `Result`
  and cannot be observed by the macro.
- **A use that fails publishes nothing.** If a macro changes its subject
  and then returns `Err`, the subject is unchanged and no declaration it
  built is added. The same holds when an obligation fails or the macro
  aborts.
- An abort while the macro runs is reported as a fault in the macro, with
  the chain of calls inside it.

### Two stages

A use of an item macro is evaluated once, as a pure function of its
inputs, but its result is consumed in two stages with different powers
(M20). The compiler enforces the difference by what each stage can reach.

**The names stage** produces an outline: the items and members the macro
generates, their names, their signatures and the heads of generated
implementations. Function bodies in it are not yet generated.

- It can read: the item's own declaration as written, its attributes, the
  attribute's arguments, and the results of ordinary compile-time
  functions.
- It cannot read: any type's resolution; a function body or its source
  text; whether a trait is implemented; the list of a type's
  implementations; anything about another item.
- So its result depends on nothing but the item and the macro, and can be
  computed before names and types are resolved.

**The body stage** fills the outline. It can read resolved types as
allowed above. It cannot add, remove or rename anything in the outline;
doing so is an error in the macro.

### Which macros can run, and name collisions

A macro's ordinary code is checked like any other code, but earlier: when
collecting a package's declarations first needs it (M17). A macro can be
used in the module and package that define it.

- A macro whose ordinary code mentions only names written in source can
  run.
- A macro whose ordinary code mentions a generated name can run once some
  item, all of whose macros can run, generates that name.
- This is a least fixed point. A macro left out of it is an error: either
  it needs a name only its own expansion would provide, or nothing
  provides the name.

That a macro can run says nothing about whether the names it generates
are free. **Collisions are checked separately, over the whole package,
after every macro that can run has run**: a generated name that is
already written, or generated twice, rejects the item whose macro
generated it.

For a macro defined in another package, the checked form of its ordinary
code is part of that package's signature. A package that defines macros
must check them, and the functions they call, before its signature
exists.

### What a use must check

This is the rule (M19):

> A template may reuse checking performed at its definition. Each use
> checks the actual arguments and every obligation that arises from their
> interaction with the template. Whatever the compiler checks in place of
> the expansion must conservatively preserve the typing, binding,
> ownership, permission, control-flow and logical dependencies that an
> argument can affect or observe. A construct that cannot be summarized
> adequately is checked by ordinary expansion. Simple placement may reduce
> the work that remains but is not a condition for correctness. Generated
> core is checked by the core checker as any other core is.

How the definition is checked (M15): in place. Each template is checked
where it is written, with its holes at the types the macro's code gives
them. A `require` is an assumption for a template only where control flow
guarantees it ran, or a helper's contract says it did. Running the macro
on an invented representative input is a testing aid; it does not justify
accepting a definition.

What the spikes established about the split, as a starting point for the
compiler and not as part of the language:

| | |
|---|---|
| **Reused from the definition** | Typing and ownership of the template's own code; scope of its quotations; private computation nothing later depends on; requirements the template proves about itself |
| **Checked at every use** | Each argument in full wherever it is placed, including its value when the template ignores the result; the template's operations on argument places and exposed binders; its permission operations; exits; the conditions of branches around any of these; the private computation those depend on; requirements the definition could not establish; every `require`; legality and distinctness of computed names; that a construction names every field once and a `match` covers every variant; the macro's `needs` |
| **Checked by expansion** | A use whose arguments may designate overlapping storage where the definition assumed they do not; arguments captured by a closure; an argument whose result is a borrow or a moved value; a macro that selects among quotations by computing on its input; any use of a macro whose definition could not be checked |

Anything proved at the definition was proved under assumptions about the
arguments. It may be reused only where those assumptions hold after the
arguments are substituted. Distinct places is one such assumption, and
identical spelling is not the test for it: a whole value and one of its
fields overlap, as may two indexed elements.

### Tools

- `proverb expand <path>` prints the code generated for an item, as
  source, with each part traceable to the template it came from.
- A macro is a function and can be called in a test on a declaration
  written in the test.
- An editor asks for a type's generated members with the same query the
  names stage answers.
- The compile-time log reports, for each macro, what was checked at its
  definition and what at each use, and why a use fell back to expansion.

There is no way yet for a macro to print or to warn.

### Worked cases

These are paper examples. None has been parsed or run.

A derive over structs and enums:

```proverb
macro fn partial_eq<S>(d: Decl<S>) -> Result<TraitImpl<S, PartialEq>, Error> {
    d.require_fields(PartialEq);
    let body: Expr<bool> = match d {
        Decl::Struct(s) => `{
            $(for f in s.fields { `if self.$f != other.$f { return false; }` })
            true
        }`,
        Decl::Enum(e) => `match (self, other) {
            $(for v in e.variants {
                let (a, b) = (v.bind(), v.bind());
                `($a.pat, $b.pat) => {
                    $(for (x, y) in a.fields.zip(b.fields) { `if $x != $y { return false; }` })
                    true
                }`
            })
            _ => false,
        }`,
        _ => return Err(Error::at(d.span, "PartialEq is derived for structs and enums")),
    };
    Ok(`impl PartialEq for S {
        fn eq(&self, other: &Self) -> bool { $body }
    }`)
}

derive PartialEq using partial_eq;
```

It does not generate the proof that `eq` meets the trait's contract
against the type's model, which `gen.derive.checked` requires. That is
M2, parked.

Per-field options:

```proverb
macro fn derive_serialize<S>(s: Struct<S>) -> TraitImpl<S, Serialize> {
    let fs = s.fields.filter(|f| !f.attrs.has<Skip>());
    fs.require_all(Serialize);
    `impl Serialize for S {
        fn serialize<W: Writer>(&self, w: &mut W) {
            w.begin($(s.name), $(fs.len()));
            $(for f in fs {
                let key = f.attrs.get<Rename>().map(|r| r.to).unwrap_or(f.name);
                `w.field($key, &self.$f);`
            })
            w.end();
        }
    }`
}
```

Expression macros. In `vec`, the element type flows from the expected
type of the call into each argument, and the macro does not run until
types are known.

```proverb
macro fn vec<T>(..elems: List<Expr<T>>) -> Expr<Vec<T>> {
    `{ let mut v = Vec::with_capacity($(elems.len()));
       $(for e in elems { `v.push($e);` })
       v }`
}

macro fn matches<T>(e: Expr<T>, p: Pat<T>) -> Expr<bool> {
    `match $e { $p => true, _ => false }`
}
```

A wrapper, and a failed use that leaves nothing behind:

```proverb
struct InstrumentOpts { level: Level }

macro fn instrument(f: &mut Fn, opts: InstrumentOpts) -> Result<(), Error> {
    f.body = `{ let _span = trace::enter($(f.name), $(opts.level)); $(f.body) }`;
    if f.attrs.has<NoTrace>() {
        return Err(Error::at(f.span, "instrument on a function marked NoTrace"));
    }
    Ok(())
}
```

The assignment to `f.body` precedes the `Err`. The function keeps its
original body.

An argument placed twice evaluates twice. A macro that wants a value
twice binds it first:

```proverb
macro fn square(e: Expr<i64>) -> Expr<i64> { `{ let x = $e; x * x }` }
```

### What is not covered

- Rewriting the inside of a function body, such as turning `yield` into a
  state machine. `Expr` is opaque.
- Macros that take raw tokens, define macros or change syntax. An embedded
  language is a string.
- Changing a type's fields, or a function's signature under the same name.
- Reading files other than through a tracked, compiler-provided read; no
  network.
- Mocks of arbitrary traits. A function pointer cannot hold a method with
  `needs` or `gives`, an open generic parameter or a non-value result
  (`fn.pointer.from`), so the mock sketched in earlier drafts serves only
  a subset. It is left out until that subset is specified.
- A macro whose result type is not declared (bare `Expr`), which would
  have to run while its caller's body is being type-checked. It is M6 and
  is not in the first build.

### Exploratory: collected items

Early thinking, recorded so it is not lost. It needs its own design before
any of it is proposed.

Test harnesses and plugin systems need every item of some kind in the
program, gathered without a central list. A possible mechanism with no new
declaration form: `#[attr(..)]` on statics and functions, and one built-in
expression that returns every item of a given type carrying a given
attribute.

```proverb
struct Test { should_fail: bool }

#[attr(Test { should_fail: false })]
fn parses() { .. }

for t in items_with<fn(), Test>() { .. }
// Item<T, A> { value: &T, attr: A, name: str, path: str }
```

Open points: the result is known only when the final program is built, so
the expression cannot be evaluated at compile time or inside a macro;
proofs know nothing of its length or contents; its order would be fixed
for a build and unspecified to programs; every package in the program
contributes, whether or not anything else in it is used; and a function's
pointer type would have to match exactly, contract included.

## Rules

The proposed rules are in [chapter 19](../../spec/19-macros.md). Their
examples are package cases under `litmus-packages/macros/`: paper source,
since the grammar is not implemented. Each example is the smallest program
that asks its question, and the set is a starting point for the
implementer to extend.

| Rule | Examples |
|---|---|
| `macro.fn` | `litmus-packages/macros/square.accept.json`, `litmus-packages/macros/macro-as-value.reject.json` |
| `macro.fn.code` | `litmus-packages/macros/helper-call.accept.json`, `litmus-packages/macros/trusted-call.reject.json`, `litmus-packages/macros/unbounded.reject.json` |
| `macro.fn.no-macro` | `litmus-packages/macros/macro-in-template.reject.json`, `litmus-packages/macros/plain-fn-in-template.accept.json` |
| `macro.value.decl` | `litmus-packages/macros/read-declaration.accept.json`, `litmus-packages/macros/write-declaration.reject.json`, `litmus-packages/macros/param-mode.accept.json` |
| `macro.value.code` | `litmus-packages/macros/expr-source.accept.json`, `litmus-packages/macros/expr-structure.reject.json` |
| `macro.value.any` | `litmus-packages/macros/forget-index.accept.json`, `litmus-packages/macros/assume-index.reject.json`, `litmus-packages/macros/typed-check.accept.json` |
| `macro.value.identity` | `litmus-packages/macros/local-does-not-capture.accept.json`, `litmus-packages/macros/argument-names-template-local.reject.json`, `litmus-packages/macros/definition-site-name.accept.json` |
| `macro.value.generated` | `litmus-packages/macros/builder.accept.json`, `litmus-packages/macros/impl-for-other-type.reject.json`, `litmus-packages/macros/macro-on-generated.accept.json` |
| `macro.value.sig` | `litmus-packages/macros/same-signature.accept.json`, `litmus-packages/macros/signature-as-expression.reject.json` |
| `macro.value.type` | `litmus-packages/macros/type-decides-member.reject.json`, `litmus-packages/macros/size-in-body.accept.json`, `litmus-packages/macros/size-of-open-type.reject.json` |
| `macro.template` | `litmus-packages/macros/plain-fn-in-template.accept.json`, `litmus-packages/macros/template-without-type.reject.json`, `litmus-packages/macros/template-with-type.accept.json`, `litmus-packages/macros/template-ok-result.accept.json`, `litmus-packages/macros/template-category.reject.json` |
| `macro.template.splice` | `litmus-packages/macros/signature-as-expression.reject.json`, `litmus-packages/macros/constant-as-literal.accept.json`, `litmus-packages/macros/name-not-identifier.reject.json`, `litmus-packages/macros/type-as-expression.reject.json` |
| `macro.template.for` | `litmus-packages/macros/builder.accept.json`, `litmus-packages/macros/no-fields.accept.json`, `litmus-packages/macros/conditional-member.accept.json`, `litmus-packages/macros/skipped-member-absent.reject.json` |
| `macro.template.part` | `litmus-packages/macros/builder.accept.json`, `litmus-packages/macros/stored-arm.reject.json` |
| `macro.template.scope` | `litmus-packages/macros/stored-in-scope.accept.json`, `litmus-packages/macros/escapes-scope.reject.json` |
| `macro.use.call` | `litmus-packages/macros/square.accept.json`, `litmus-packages/macros/expected-type-flows.accept.json`, `litmus-packages/macros/pattern-argument.accept.json`, `litmus-packages/macros/wrong-position.reject.json`, `litmus-packages/macros/argument-type.reject.json`, `litmus-packages/macros/mixed-element-types.reject.json` |
| `macro.use.attribute` | `litmus-packages/macros/builder.accept.json`, `litmus-packages/macros/wrong-subject.reject.json`, `litmus-packages/macros/macro-on-field.reject.json`, `litmus-packages/macros/derive-wrong-subject.reject.json`, `litmus-packages/macros/derive-macro-by-name.accept.json` |
| `macro.use.subject-mut` | `litmus-packages/macros/wrap-body.accept.json`, `litmus-packages/macros/assign-name.reject.json`, `litmus-packages/macros/new-body-type.reject.json`, `litmus-packages/macros/successful-use-changes-body.accept.json` |
| `macro.use.variadic` | `litmus-packages/macros/expected-type-flows.accept.json`, `litmus-packages/macros/no-variadic-arguments.accept.json`, `litmus-packages/macros/variadic-not-last.reject.json`, `litmus-packages/macros/mixed-element-types.reject.json`, `litmus-packages/macros/requirement-on-argument.reject.json` |
| `macro.use.options` | `litmus-packages/macros/options.accept.json`, `litmus-packages/macros/unknown-option.reject.json` |
| `macro.use.needs` | `litmus-packages/macros/expr-source.accept.json`, `litmus-packages/macros/needs-missing.reject.json` |
| `macro.use.expansion` | `litmus-packages/macros/new-body-type.reject.json`, `litmus-packages/macros/bound-once.accept.json`, `litmus-packages/macros/placed-twice.reject.json`, `litmus-packages/macros/borrow-across-argument.reject.json`, `litmus-packages/macros/borrow-ends-first.accept.json`, `litmus-packages/macros/argument-returns.accept.json` |
| `macro.derive` | `litmus-packages/macros/macro-on-generated.accept.json`, `litmus-packages/macros/derive-by-macro.accept.json`, `litmus-packages/macros/no-way-to-derive.reject.json`, `litmus-packages/macros/two-derive-macros.reject.json`, `litmus-packages/macros/derive-macro-elsewhere.reject.json`, `litmus-packages/macros/derive-wrong-subject.reject.json`, `litmus-packages/macros/derive-macro-wrong-result.reject.json`, `litmus-packages/macros/derive-macro-by-name.accept.json`, `litmus-packages/macros/derive-through-shape.accept.json`, `litmus-packages/macros/requirement-met.accept.json` |
| `macro.attr` | `litmus-packages/macros/conditional-member.accept.json`, `litmus-packages/macros/skipped-member-absent.reject.json`, `litmus-packages/macros/macro-on-field.reject.json`, `litmus-packages/macros/attribute-value.accept.json`, `litmus-packages/macros/attribute-unknown-type.reject.json`, `litmus-packages/macros/attribute-twice.reject.json`, `litmus-packages/macros/names-from-attributes.accept.json` |
| `macro.require` | `litmus-packages/macros/requirement-met.accept.json`, `litmus-packages/macros/requirement-unmet.reject.json`, `litmus-packages/macros/requirement-as-test.reject.json`, `litmus-packages/macros/requirement-on-argument.reject.json` |
| `macro.require.bounds` | `litmus-packages/macros/bound-written.accept.json`, `litmus-packages/macros/bound-missing.reject.json` |
| `macro.error` | `litmus-packages/macros/typed-check.accept.json`, `litmus-packages/macros/template-ok-result.accept.json`, `litmus-packages/macros/error-returned.reject.json`, `litmus-packages/macros/error-not-returned.accept.json`, `litmus-packages/macros/err-without-result.reject.json`, `litmus-packages/macros/helper-error-handled.accept.json` |
| `macro.error.atomic` | `litmus-packages/macros/failed-use-adds-nothing.reject.json`, `litmus-packages/macros/successful-use-changes-body.accept.json` |
| `macro.stage` | `litmus-packages/macros/type-decides-member.reject.json`, `litmus-packages/macros/names-from-body.reject.json`, `litmus-packages/macros/names-from-attributes.accept.json`, `litmus-packages/macros/order-of-items.accept.json` |
| `macro.ready` | `litmus-packages/macros/order-of-items.accept.json`, `litmus-packages/macros/same-package.accept.json`, `litmus-packages/macros/needs-generated-name.accept.json`, `litmus-packages/macros/needs-own-output.reject.json`, `litmus-packages/macros/needs-each-other.reject.json`, `litmus-packages/macros/later-macro-collides.reject.json` |
| `macro.collision` | `litmus-packages/macros/generated-names-distinct.accept.json`, `litmus-packages/macros/collides-with-written.reject.json`, `litmus-packages/macros/two-macros-one-name.reject.json`, `litmus-packages/macros/members-collide.reject.json`, `litmus-packages/macros/later-macro-collides.reject.json` |
| `gen.derive` | `litmus-packages/macros/derive-list.accept.json`, `litmus-packages/macros/derive-by-macro.accept.json`, `litmus-packages/macros/no-way-to-derive.reject.json` |
| `gen.derive.impl` | `litmus-packages/macros/derive-through-shape.accept.json`, `litmus-packages/macros/derive-impl-retired.reject.json` |
| `types.class.derive.compiler` | `litmus-packages/rust-spellings/derived-copy-used-twice.accept.json`, `litmus-packages/rust-spellings/class-implemented.reject.json` |
| `logic.forms` | `litmus/values-element/fact-about-old-version-kept.accept.prvb` |

Existing rules this pull request changes, each at the owner's direction:

- `gen.derive` and `gen.derive.impl` are revised to retire `derive impl`
  (M24): a trait is derivable when it has a derive macro, and a trait
  whose implementation follows from its shape gets a derive macro that
  goes through the shape.
- `types.class.derive.compiler` said no `derive impl` gives a class; it
  now says no derive macro does. Its meaning and examples are unchanged.
- `logic.forms` no longer ends "Proverb has no macros". It has no rejected
  example, because the sentence removed said what the language lacks,
  which no example tests.
- The non-goals rule in chapter 1 no longer lists macros and has no
  example for the same reason; the owner allowed that change without one,
  and `cargo xtask pr-check` reports it as the one error on this pull
  request.

Not in the rules: anything the decision table marks open.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Generated implementations take part in trait resolution; their heads are known before bodies are checked. Needs generic parameter defaults and a value parameter of type `Trait` |
| Contracts, logic and proofs | A macro's `needs` is what its result takes from the caller's scope. Facts flow both ways between a template and its arguments, and what is checked in place of an expansion must preserve them. Proofs owed by a generated implementation are M2 |
| Ownership and permissions | Generated code is checked like written code. An argument placed twice is evaluated twice. `Mode` exposes `&` and `&mut` on parameters and entries |
| Erasure and runtime behavior | None at run time: a macro leaves only the code it generates |
| Modules, compilation and caching | Collecting declarations can demand the checking of a macro's ordinary code. A package's signature includes the checked form of the macros it exports, and each trait's derive macro. "A body change rechecks nothing else" ([performance.md](../performance.md)) gains an exception: a macro's ordinary code, and the functions it calls, are dependencies of every use |
| C interoperability | None proposed |
| Diagnostics | Errors in templates go to the macro's author; errors at a use name the user's field or argument. `proverb expand` shows generated code |
| Trust model and Lean model | Unchanged. Every generated instance becomes ordinary core and is checked by the core checker (M4), so nothing about macros is trusted. The Lean model does not see macros |

## Alternatives

**Keep the current design.** No macros; derivation through the structural
shape. It checks derived code and its proofs once, in the library. It
cannot make new named types or computed names, has no per-field options
yet, and goes through nested generic code that is slow to compile in the
languages that use it.

**A closed set of compile-time statements** (`meta for`, `meta match`
over fields and variants, in any sequence position). An executable model
of this exists outside the repository: ten side conditions, each shown
necessary, and no counterexample to "accepted once implies every
expansion checks" in 192,395 accepted random templates. It was set aside
because filtering, reordering and computed names each needed a special
form. The present design keeps its checking idea and opens the language
around it.

**Token macros as in Rust.** The most general. The profile above is the
cost: every use is checked again, and macro packages are a serial prefix
of the build.

**Compile-time code that computes types, as in Zig.** One mechanism for
generics and generation, checked at each instantiation, which conflicts
with checking generic code once.

The three objections in [compile-time.md](../compile-time.md):

- *It conflicts with how generics are checked.* Templates are checked
  once against abstract arguments, as generic functions are. The fallback
  is per use and is reported.
- *Derived code needs derived proofs.* True, and open (M2).
- *It is a second evaluator.* True. It is the evaluator
  [constant-functions](../../issues/constant-functions.md) asks about,
  with strings, lists and closures added (M3).

## Prior art

| System | Like this design | Unlike |
|---|---|---|
| Scala 3 quotes and splices | Typed `Expr[T]`, quotes with splices, checked at the definition; a transparent inline call may have a type known only after expansion | Offers full reflection over expression trees; cannot add visible members to a type in its stable form; derivation goes through `Mirror` |
| Swift macros | Attached and freestanding roles; an attached macro declares the names it introduces | Works on syntax in a separate process; each expansion is type-checked. Here a return type says what kind of thing is generated, and names are not declared |
| Template Haskell, typed | Typed quotations | Declarations are generated untyped; ordering by declaration groups |
| Rust | `#[derive]`, attribute and call forms | Tokens in and out; no type information; checked at each use |
| Zig `comptime` | The meta language is the language | Types are values; checked at each instantiation; reified types have no methods |
| Nim | Typed macro arguments | Types arrive as syntax trees, through several overlapping queries |
| Haxe build macros | Add members to a type during typing | A macro may read other types, so results depend on an unspecified order |

Scala 3 is the closest. Compared with it, this design generates
declarations with computed members, treats them as readable values, and
states use-site obligations explicitly; it gives up inspecting and
transforming expression trees. The rule that names come from an item's own
syntax is the lesson of Haxe. Declaring introduced structure in the
signature is Swift's idea, carried here by return types.

## Evidence

Four spikes under [spikes/macros](../../spikes/macros/README.md), each on
a toy language written for it. Each states a property, searches random
programs for a counterexample, and then removes each condition in turn to
show the search finds one. Their code is the most precise statement of
what was tested, and several of their rules were arrived at only after a
test failed.

| Spike | Shows | Does not show |
|---|---|---|
| `main.rs` | A definition check that accepts a template agrees with checking every expansion, for typing, traits and structure; eight conditions each needed | Enums, `match`, general macro code. It checks on a representative, which M15 does not adopt |
| `bin/pipeline.rs` | A macro used where it is defined; the fixed point for which macros can run; collisions kept separate; the same result in any order of evaluation; incremental rechecking equal to a rebuild after random edits | Any type checking; more than one package; parallelism |
| `bin/quote.rs` | With moves, borrows, permissions and early exits, checking a template once and keeping only what an argument can observe accepts exactly what expansion accepts, and runs alike | Facts; closures; scope-free borrows; an argument's result that is a borrow or moved value |
| `bin/facts.rs` | The same with facts and path conditions crossing in both directions; 42% of a template's own requirements established once; the fallback for one place passed twice gives expansion's verdict | Proverb's facts and proof terms; joins; the two spikes combined |

Corrections that tests forced, each now a rule above or a note in the
implementation guide:

- Two fields of one kind may have different types (nested loops).
- "Skip an expansion that leads back to the asking macro" depends on
  evaluation order. The fixed point does not.
- During revalidation, a dependency still being computed counts as
  changed; a result computed inside a cycle is not kept; what it read is
  passed up.
- A branch of what is checked in place of an expansion has no value of
  its own.
- An argument's value is checked even when the template ignores its
  result.
- What the definition proves assumes its place arguments do not overlap.

Not established anywhere: the cost of any of this in the compiler; the
effect of the compiler's joins on what facts survive; proofs for derived
implementations; and the combination of resources with facts, for example
a fact that becomes available when a borrow or a permission ends. The
last is an integration obligation for the build.

The profile in [Motivation](#motivation) is one derive-heavy Rust crate on
one machine. Its generator and raw output are in
`spikes/macros/rust-profile`. It motivates the design and predicts
nothing about Proverb.

## Implementation guide

The order below builds the meaning first and the savings last. Steps 1 to
4 give a complete, correct implementation in which every use is expanded
and checked in full. That implementation is the reference: steps 5 and 6
must agree with it, and are tested against it.

Before any of it: the rules in [chapter 19](../../spec/19-macros.md),
reviewed and accepted (the repository does not implement a draft);
generic parameter defaults; and a decision on M3's evaluator. The package
cases under `litmus-packages/macros/` are the first tests: each step
below names the rules whose cases it should make pass.

**Step 0. The evaluator.** Run checked core of a marked subset of
ordinary functions: integers, `bool`, `str`, `List`, `Option`, structs,
enums, closures, local mutation. Bounded. No I/O, foreign or trusted
calls. Every read it performs is recorded (step 4 needs this).
*Done when* a test suite of pure functions gives the same results
evaluated and compiled.

**Step 1. Expression macros, by expansion.** Rules `macro.fn*`,
`macro.value.code`, `.unknown`, `.identity`, `macro.template*`,
`macro.use.call`, `.variadic`, `.needs`, `.expansion`. `macro fn`; backtick
templates parsed in the category their context expects; `$( .. )`;
`name!(..)` with arguments kept as balanced text until `name` resolves,
then parsed by parameter type; hygiene by identity (M22). A use is
expanded to ordinary syntax with identities attached, then resolved,
type-checked, elaborated and core-checked as if written.
*Done when* `vec`, `matches`, `square` and `assert` work; an argument
placed twice is evaluated twice; a template local cannot be named by an
argument, nor a caller's local by a template; an expression placed
outside its binder's scope is rejected.

**Step 2. Item macros and the two stages.** Rules `macro.value.decl`,
`.generated`, `.sig`, `.type`, `macro.use.attribute`, `.options`,
`macro.derive`, `macro.attr`, `macro.require*`, `macro.stage`. Attribute and derive forms;
declaration values; `add_impl`; the names stage producing an outline with
deferred bodies, under the reads listed in [Two stages](#two-stages); the
body stage filling it. Enforce the stages by capability, not by
convention: give the names stage an interface that has no way to ask
about a type. The trait-names-its-macro association (M10) in signature
metadata.
*Done when* the builder and both derives above work; a macro that reads a
type in the names stage is rejected; a body stage that adds a name is
rejected; `#[derive(X)]` reports each of the three association errors.

**Retiring `derive impl`, as part of step 2.** Once `derive X using m;`
works, remove the old form everywhere. This is in scope for the build,
not a follow-up.

- *Parser.* `compiler/crates/syntax/src/items.rs` accepts `derive impl`
  in two places (the item-start test and the item dispatch), by skipping
  the word `derive` and parsing an ordinary implementation. Nothing later
  in the compiler knows the form, so today it is silently treated as a
  plain `impl`. Remove both, and report
  "`derive impl` is not part of the language; write a derive macro and
  `derive X using` it" at the word `derive`.
- *The case.* `litmus-packages/macros/derive-impl-retired.reject.json`
  then fails in the parser: add `"stage": "syntax"` to its error and make
  its expected text the parser's first message.
- *Specification.* Chapter 7's two revised rules become the accepted
  text; delete the note at the head of the chapter.
- *Design records.* [design/derivation.md](../derivation.md) describes
  `derive impl` in its sections on where implementations come from, on
  what is new, and on the attribute. Rewrite those to the derive macro
  through the shape, and remove the pointer this pull request added.
- *Issues.* `issues/derive-for-classes.md` and
  `issues/rust-spellings-choices.md` mention the form in their text. Add
  a log entry to each saying it is retired; do not rewrite their history.
  RFC 0004 is accepted and immutable and is left as it is.
- *Standard library and examples.* None uses `derive impl` today. Any
  trait meant to be derivable (`Clone`, `PartialEq`, `Eq`, `PartialOrd`,
  `Ord`, `Hash`) gets its derive macro and `derive .. using ..;` in the
  package that declares it, with its shape implementations.
- *Check.* `grep -rn "derive impl"` over the repository finds only the
  retired case, RFC 0004, this RFC, the changelog and issue logs.
*Done when* that grep holds, the retired case is rejected by the parser,
and `derive-through-shape` is accepted.

**Step 3. Readiness, collisions, errors.** Rules `macro.ready`,
`macro.collision`, `macro.error*`, `macro.use.subject-mut`. On-demand checking of a
macro's ordinary code; the fixed point; collisions over the whole package
afterwards; `Result` errors; `&mut` subjects limited to `body`; a failed
use publishes nothing.
*Done when* a macro, its helper and its options struct work in the
package that defines them; a macro needing its own output, and two
needing each other's, are rejected with both named; a macro that becomes
able to run in a later round and generates a taken name is reported as a
collision; the `instrument` case above leaves the body unchanged.
`pipeline.rs` has each of these as a test to port.

**Step 4. Dependencies and incremental rechecking.** A use depends on the
macro's ordinary code, every function it called, its arguments, the
subject as written, the compiler version and the target. Keep an index of
generated names updated from the difference between an item's old and
new names, so that a lookup, including one that found nothing, depends on
its own entry.
*Done when* a randomized test of edits (change, add and delete items)
gives the same generated names, owners, bodies, verdicts and collisions
as a rebuild, as `pipeline.rs` does; and the counts of what is rechecked
after each kind of edit in its README are met or bettered.

**Step 5. Checking a template at its definition.** In place (M15), with
`require` as an assumption only where it is known to have run. Report
template errors at the definition. At this step uses are still expanded
and checked in full, so this adds diagnostics and no risk.
*Done when* an ill-typed template is reported at its definition without
any use; no definition is rejected whose every use would have passed, on
the corpus of macros written so far.

**Step 6. Checking less at a use.** Only now. For each macro, derive what
a use must still check ([What a use must check](#what-a-use-must-check))
and check that in place of the expansion. Keep the full route behind a
flag and run both in continuous integration:

- anything accepted by the reduced route must be accepted by expansion;
- report anything expansion accepts and the reduced route does not;
- the core checker runs on every instance in both.

Start with the narrowest case: expression macros whose arguments are
each placed once, outside closures, with no place arguments. Widen one
construct at a time, each with the differential test. Fall back to
expansion for everything in the third row of the table above.
*Done when* the differential tests pass on the corpus and on generated
macros, and the compile-time log shows the saving per macro.

Things to get right that are easy to get wrong:

- A use means its expansion. If the reduced route and expansion ever
  disagree, expansion is right.
- Do not test overlap of place arguments by comparing spelling.
- Do not use the result of a `require` to choose what to generate.
- Do not let the body stage see a different input from the names stage.
  One evaluation, cached; the outline is immutable once produced.
- Do not report "macro can run" as "its names are free".
- Proofs established at a definition hold under its assumptions only.

## Decisions

The owner's queue is [macro-choices](../../issues/macro-choices.md),
which has the reasoning for each. Status here: **decided** by the owner;
**working** means adopted for drafting on a reviewer's recommendation and
awaiting the owner; **open**.

| | Question | Position | Status |
|---|---|---|---|
| M1 | Does the structural shape remain? | Yes: the shape types and implementations for them | decided |
| M2 | Proofs owed by generated implementations | Parked; per instance until shown otherwise | open |
| M3 | The compile-time evaluator | A marked subset of ordinary functions, shared with constants, built for macros first | decided |
| M4 | Core-checking generated instances | Always | working |
| M5 | Sharing one body in development builds | Later | open |
| M6 | Results of undeclared type | Not in the first build | open |
| M7 | Expressions escaping a binder | Rejected at the definition; checked again at run | working |
| M8 | Errors | `Result<T, Error>`, typed as in any function; obligations not observable; a failed use publishes nothing | decided, in outline |
| M9 | Options | One struct | working |
| M10 | How `#[derive(X)]` finds its macro | `derive X using m;` in the trait's package | decided |
| M11 | Starting operations on values | `bind`, `sig`, `require`, `require_fields`, `require_all`, `add_impl`, `typed` | working |
| M12 | Template rules | As written; a template always has an expected type | working |
| M13 | Spellings | `macro fn`, backticks, `$( .. )`, `name!(..)`, `#[attr(..)]`, `require`, `Any`, `derive X using m;` | decided |
| M14 | Collected items | A separate design | open |
| M15 | How a definition is checked | In place | working |
| M16 | Classes as macros | Not designed | open |
| M17 | Macros in their own package | Checked on demand; least fixed point; collisions separate | decided |
| M18 | How opaque a type is | Nothing in names or signatures; equality and size in bodies, closed types, target size | decided |
| M19 | What a use must check | The rule quoted above | working |
| M20 | Two stages with different powers | As written | working |
| M21 | Signatures | Opaque and complete | working |
| M22 | Identity | Carried by values | working |
| M23 | Stating the names a macro generates | Dropped: it would restrict what a macro can name for a saving the name index already gives | decided |
| M24 | Should `derive impl` become a derive macro? | Yes: `derive impl` is retired | decided |

## Unresolved questions

Blocking acceptance: the owner's confirmation of the working positions
above.

Blocking the build: the rules; the evaluator; generic parameter defaults.

For the build to answer, with measurements: the cost of checking a
macro's ordinary code early; how much a use saves under the compiler's
own facts, joins and proof search; whether a chain of private arithmetic
can be kept as one term given that checked arithmetic has obligations at
each step; the cost of core-checking every instance.

Deferred: M2, M5, M6, M14, M16; warnings from macros; closures over
arguments; an argument whose result is a borrow or a moved value.
