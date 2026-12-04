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

Its proposed rules are [chapter 19](../../spec/21-macros.md) of the
specification, with 127 package cases as paper examples. No part of the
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

The proposed rules are [chapter 19](../../spec/21-macros.md); they are the
precise statement. This section explains the design and the reasons for
it, and points to rules by identifier.

### A macro is a function

```proverb
use macros::{Struct, Fields, Items};

macro fn builder<S>(s: Struct<S>) -> Struct {
    let mut fields: Fields = ``;
    let mut setters: Items = ``;
    for f in s.fields {
        fields += `$(f.name): Option<$(f.ty)>,`;
        setters += `fn $("with_" + f.name)(mut self, v: $(f.ty)) -> Self {
            self.$(f.name) = Some(v); self
        }`;
    }
    let mut b: Struct = `struct $(s.name + "Builder") { $fields }`;
    b.add_impl(`impl $(b.ty) { $setters }`);
    b
}
```

A macro function has two kinds of code (`macro.fn`). Macros compose: the
ordinary code of one macro may call another as a function, getting its
result as a value. The inner macro's `require`s become obligations of the
outer use, and its `Err` is a value the caller handles or returns with
`?`.

- **Ordinary code** is everything outside backticks. It is Proverb, run by
  the compile-time evaluator, with no I/O, no foreign or trusted calls and
  no permissions (`macro.fn.code`). It decides what is generated.
- **Templates** are the code between backticks: the code that is
  generated.

Names are strings: `s.name + "Builder"` placed where a name is expected
is that name. The types macros work with are declared by the compiler in
the module `macros`, so the compiler needs nothing from `std` for them.

### Values

| Family | Types | What can be done |
|---|---|---|
| Declarations | `Struct<S>`, `Enum<S>`, `Fn`, `Trait`, `Impl<S>`, `TraitImpl<S, X>`, `Static`, `Decl<S>`; parts `Field<S>`, `Variant<S>`, `Param` | Read names, parts, attributes, visibility, modes. `v.bind()` gives `{ pat, fields }`. Generated ones also `add_impl`. `f.body` assignable under `&mut Fn` (`macro.value.decl`, `macro.value.generated`) |
| Code | `Expr<T>`, `Pat<T>`, `Type<T>`, `Prop` | Place in a template; read `source`, and `ty` of an `Expr`. Nothing else about their structure (`macro.value.code`) |
| Variables | `Var<T>` | `Var::new`, `Var::exposed`, `Var::receiver`; placed in a binding position to declare, elsewhere to refer (`macro.value.var`) |
| Signatures | `f.sig` | Opaque and complete. `named(n)` with fresh `params`; `args()` forwards them (`macro.value.sig`) |
| Fragments | `Fields`, `Inits`, `Variants`, `Arms`, `Stmts`, `Items`, `Elems`, `Params`, `Args`, `Generics`, `Bounds`: one per repeated position | Start empty with ``` `` ```, grow with `+=`, place in order (`macro.template.fragment`) |
| Sequences | `ConstArray<T>` | Immutable, value semantics: `len`, indexing, iteration, `map`, `filter`, `zip`, `concat`, `sum`. Exists only in macro code (`macro.value.array`) |
| Constants | Types in the class `Literal` | Structural equality; placed as the literal that builds them (`macro.literal`) |

Points that are not what the syntax suggests:

- **`Any` is an index, not a type** (`macro.value.any`). `Expr` is
  `Expr<Any>`: "an expression of a type the compiler knows and this macro
  did not name". `typed<T>()` recovers the index or gives `None`.
- **Identity, not spelling** (`macro.value.identity`). A placed `Field` is
  that member of its own type: in the builder, `self.$(f.name)` names the
  builder's field and `self.$f` would be rejected, because `f` is a field
  of `S`. A name written in a template means what it means where the
  macro is declared. A template's variables are invisible to arguments.
- **`Var` for shared variables.** A fragment written apart from the
  template that declares a variable refers to it through a `Var`, which
  has a type so that the fragment can be checked where it is written:

  ```proverb
  let me: Var<S> = Var::receiver();
  let other: Var<S> = Var::new("other");
  let mut body: Stmts = ``;
  for f in s.fields {
      f.ty.require(PartialEq);
      body += `if $me.$f != $other.$f { return false; }`;
  }
  `impl PartialEq for S { fn eq(&$me, $other: &Self) -> bool { $body true } }`
  ```

  `Var::exposed(n)` is the one way argument code can see a macro's
  variable, by the name `n`, for macros like `each!("n", xs, { .. n .. })`.
- **A body stays in its function.** `f.body` mentions `f`'s parameters,
  so the scope rule keeps it inside `f`. A second function with the same
  signature forwards: ``let s = f.sig.named(n); `fn $s { $f($(s.args())) }` ``.
- **Types are opaque where it matters** (`macro.value.type`). Nothing
  about a type can decide what is generated. Inside a body, closed types
  may be compared and their target size asked.
- **`Literal`** has the shape of Rust's `ConstParamTy`: `bool`, integers,
  `str`, `()`, tuples, `Option`, `ConstArray` of members, and structs and
  enums that derive it with member fields; structural equality; no
  floats, permissions, linear types or references (`&` is a mode in
  Proverb, not a type). It is meant to serve const generics later too.

### Templates

A template is an expression of the code around it, parsed in the
category its expected type names: expression, pattern, type, proposition,
declaration or fragment (`macro.template`). Every template must have an
expected type; a `let` binding one states it. `Ok(`..`)` gets its type
from the macro's declared result.

`$( e )` is the only way out of a template; `$x` abbreviates `$(x)` for an
identifier only, so `self.$f.clone()` is the field `f` followed by a call
(`macro.template.splice`). What a placed value becomes depends on the
position: a `str` in a name position is a name and in an expression
position a string literal; a `Literal` value in an expression position is
the literal that builds it.

A fragment is one entry of a repeated position of the grammar, with its
separator. There is no special grammar: the parser enters the rule it
already has for that position. Fragments are built in ordinary code, in
loops, conditionally and in helpers, and are checked where they are
written (`macro.template.fragment`).

A variable declared by a template, and code mentioning it, stays within
its scope (`macro.template.scope`). Storing such code where it could
escape is rejected at the definition; a placement outside the scope is
rejected at the use. A macro whose definition shows no such code can
escape skips the check at uses.

### Using a macro

| Signature | Use | Effect |
|---|---|---|
| First parameter is a declaration type | `#[name(..)]` on an item of that kind | Returned declarations are added beside the item |
| First parameter is `&mut Fn` | the same | The macro may also assign the function's body |
| No declaration parameter | `name!(..)` where the result's category is expected | Replaced by the result |

- **Parameters** (`macro.use.params`): after the subject, each is a code
  value, a `Literal` type or a `ConstArray` of either. The last may be the
  options.
- **Options** (`macro.use.options`): a struct-typed last parameter, which
  must be `Literal`, given by `key = value` after the positional
  arguments, also after a variadic. Missing fields come from `Default`
  if the struct implements it and must otherwise be given. A top-level
  `x = 1` in arguments is always an option; an assignment passed as an
  expression goes in braces.
- **Variadics** (`macro.use.variadic`): the last positional parameter
  may be `..xs: ConstArray<X>`.
- **Calls** (`macro.use.call`): a macro returning `Expr<T>` is checked at a
  use like a generic function with that signature, so the expected type
  flows into its arguments. A macro's result must name its type: a result
  of bare `Expr` is rejected (M6).
- **`needs`** on a macro states what its result takes from the use's
  scope (`macro.use.needs`).
- **Data attributes** (`macro.attr`): `#[attr(v)]` on fields, variants,
  parameters, statics and functions, read by type with `attrs.has<A>()`
  and `attrs.get<A>()`.
- **Derive** (`macro.derive`): `derive X using m;`, written in the
  package that declares the trait `X`, makes `m` its derive macro.
  `#[derive(X)]` runs it. `derive impl` is retired (M24); a trait that
  follows from its shape gets a derive macro that goes through the shape
  (`gen.derive.impl`).

**A use means its expansion** (`macro.use.expansion`): it is accepted
exactly when the generated code is, and behaves as it does. An argument
placed twice is evaluated twice.

### Obligations and errors

- **`t.require(X)`** on a `Type` (`macro.require`) states that `t` must
  implement `X` at this use, optionally with a message. It gives no value:
  a macro cannot ask whether a trait is implemented, because the answer
  could depend on impls other macros generate or other crates add.
  Bounds of a generated generic impl are written in its template
  (`macro.require.bounds`).
- **Errors** (`macro.error`): a macro that can fail declares
  `Result<T, Error>` and returns `Ok` or `Err` like any function.
  `Error::at(v, msg)` names the value the error is about (the subject, a
  field, an attribute or an argument). The compiler builds the
  diagnostic: it reports at `v`'s place in the program, with `msg`, the
  macro's name and the use. There is no `Span` type. `require` covers
  types and traits; `Err` covers what only the macro understands:
  unsupported shapes, conflicting attributes, malformed contents of
  string arguments, arguments that disagree, and domain rules.
- **A failed use publishes nothing** (`macro.error.atomic`): no
  declaration it built is added and no change to its subject is kept.

### Two stages

A use is evaluated once, and its result is consumed in two stages
(`macro.stage`, M20). The names stage produces an outline: generated
items and members, their names, signatures and impl heads. It reads only
the item as written, its attributes and the use's arguments. The body
stage fills bodies and cannot change the outline. Enforcement is at run
time: values that need resolution (a field's type, type comparisons and
sizes, a body's source) come back as deferred handles, and using one to
decide a name, a signature or whether something is generated is an error
in the macro. Placing one inside a template is fine. So no name depends
on a type or a body: names come out the same in any order, and editing a
body never reruns a names stage. A macro cannot choose names by type; it
chooses by attribute.

### Which macros can run, and name collisions

A macro may be used where it is declared (`macro.ready`, M17). Its
ordinary code is checked when collecting declarations first needs it.
Which macros can run is a least fixed point: one whose ordinary code
mentions only written names can run; one that mentions a generated name
can run once an item whose macros can all run generates it. A macro left
out is an error naming what it needs.

Collisions are separate (`macro.collision`): after every macro that can
run has run, a generated name that is written or generated twice in the
same scope rejects the item whose macro generated it. That a macro could
run says nothing about whether its names are free.

For a macro in another package, the checked form of its ordinary code is
part of that package's signature.

### What a use must check

`macro.use.expansion` is the rule. Its second half allows the compiler to
check less at a use, on conditions (M19):

> A template may reuse checking performed at its definition. Each use
> checks the actual arguments and every obligation that arises from their
> interaction with the template. Whatever the compiler checks in place of
> the expansion must conservatively preserve the typing, binding,
> ownership, permission, control-flow and logical dependencies that an
> argument can affect or observe. A construct that cannot be summarized
> adequately is checked by ordinary expansion. Simple placement may reduce
> the work that remains but is not a condition for correctness. Generated
> core is checked by the core checker as any other core is.

A compiler that always expands and checks conforms. Generated core is
always core-checked (M4), so a mistake in any shortcut can cause a
rejection, never an unsound acceptance.

How a definition is checked (M15): in place. Each template and fragment
is checked where it is written, with holes at the types the macro's code
gives them: a `Field<S>` is a member of `S` of type `f.ty`, an `Expr<T>`
has type `T`, a `Var<T>` is a variable of type `T`. A `require` is an
assumption only after it, in the same function, where control flow
guarantees it ran. A `require` in a helper or an earlier separate loop is
sound but sends the fragment it supports to per-use checking. Anything
the checker cannot decide sends that template, not the whole macro, to
per-use checking. Running the macro on an invented sample is a testing
aid only.

What the spikes established about the split, as implementation guidance
and not as part of the language:

| | |
|---|---|
| **Reused from the definition** | Typing and ownership of the template's own code; scope of its variables; private computation nothing later depends on; requirements the template proves about itself |
| **Checked at every use** | Each argument in full wherever it is placed, including its value when the template ignores the result; the template's operations on argument places and exposed variables; its permission operations; exits; the conditions of branches around any of these; the private computation those depend on; requirements the definition could not establish; every `require`; legality and distinctness of computed names; that a construction names every field once and a `match` covers every variant; the macro's `needs` |
| **Checked by expansion** | A use whose arguments may designate overlapping storage where the definition assumed they do not; arguments captured by a closure; an argument whose result is a borrow or a moved value; argument code that mentions an exposed variable; a macro that selects among templates by computing on its input; any template whose definition could not be checked |

Anything proved at the definition was proved under assumptions about the
arguments. It may be reused only where those assumptions hold after the
arguments are substituted. Distinct places is one such assumption, and
identical spelling is not the test for it.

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

Paper examples; none has been parsed or run. The package cases under
`litmus-packages/macros/` have many more.

A derive for structs and enums, with an error for other items:

```proverb
macro fn partial_eq<S>(d: Decl<S>) -> Result<TraitImpl<S, PartialEq>, Error> {
    let me: Var<S> = Var::receiver();
    let other: Var<S> = Var::new("other");
    let body: Expr<bool> = match d {
        Decl::Struct(s) => {
            let mut tests: Stmts = ``;
            for f in s.fields {
                f.ty.require(PartialEq);
                tests += `if $me.$f != $other.$f { return false; }`;
            }
            `{ $tests true }`
        }
        Decl::Enum(e) => {
            let mut arms: Arms = ``;
            for v in e.variants {
                let (a, b) = (v.bind(), v.bind());
                let mut tests: Stmts = ``;
                for (x, y) in a.fields.zip(b.fields) {
                    x.ty.require(PartialEq);
                    tests += `if $x != $y { return false; }`;
                }
                arms += `($(a.pat), $(b.pat)) => { $tests true }`;
            }
            `match ($me, $other) { $arms _ => false }`
        }
        _ => return Err(Error::at(d, "PartialEq is derived for structs and enums")),
    };
    Ok(`impl PartialEq for S { fn eq(&$me, $other: &Self) -> bool { $body } }`)
}

derive PartialEq using partial_eq;
```

It does not generate the proof that `eq` meets the trait's contract
against the type's model, which `gen.derive.checked` requires. That is
M2, parked.

Per-field options:

```proverb
struct Skip;
struct Rename { to: str }

macro fn serialize<S>(s: Struct<S>) -> TraitImpl<S, Serialize> {
    let me: Var<S> = Var::receiver();
    let w: Var<Writer> = Var::new("w");
    let mut fields: Stmts = ``;
    let mut n = 0;
    for f in s.fields {
        if f.attrs.has<Skip>() { continue; }
        f.ty.require(Serialize, "mark the field Skip to leave it out");
        let key = f.attrs.get<Rename>().map(|r| r.to).unwrap_or(f.name);
        fields += `$w.field($key, &$me.$f);`;
        n = n + 1;
    }
    `impl Serialize for S {
        fn serialize(&$me, $w: &mut Writer) { $w.begin($(s.name), $n); $fields $w.end(); }
    }`
}

derive Serialize using serialize;
```

An expression macro: the element type flows from the expected type of
the use into each argument, and the macro does not run until types are
known.

```proverb
macro fn vec<T>(..elems: ConstArray<Expr<T>>) -> Expr<Vec<T>> {
    let v: Var<Vec<T>> = Var::new("v");
    let mut pushes: Stmts = ``;
    for e in elems { pushes += `$v.push($e);`; }
    `{ let mut $v = Vec::new(); $pushes $v }`
}
```

A wrapper, and a failed use that leaves nothing behind:

```proverb
#[derive(Default, Literal)]
struct InstrumentOpts { level: Level }

macro fn instrument(f: &mut Fn, opts: InstrumentOpts) -> Result<(), Error> {
    f.body = `{ let _span = trace::enter($(f.name), $(opts.level)); $(f.body) }`;
    if f.attrs.has<NoTrace>() {
        return Err(Error::at(f, "instrument on a function marked NoTrace"));
    }
    Ok(())
}
```

The assignment to `f.body` precedes the `Err`; the function keeps its
original body.

A macro that wants an argument's value twice binds it first. (On the
current base, `*` is checked and aborts on overflow. Under RFC 0003, as
drafted, bare `*` is proved, and this macro would need the assurance
written or a bound on its argument.)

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

The proposed rules are in [chapter 19](../../spec/21-macros.md). Their
examples are package cases under `litmus-packages/macros/`: paper source,
since the grammar is not implemented. Each example is the smallest program
that asks its question, and the set is a starting point for the
implementer to extend.

| Rule | Examples |
|---|---|
| `macro.fn` | `litmus-packages/macros/square.accept.json`, `litmus-packages/macros/composed-requirement-unmet.reject.json`, `litmus-packages/macros/composed-error-propagated.reject.json`, `litmus-packages/macros/macro-as-value.reject.json` |
| `macro.fn.code` | `litmus-packages/macros/helper-call.accept.json`, `litmus-packages/macros/trusted-call.reject.json`, `litmus-packages/macros/unbounded.reject.json` |
| `macro.fn.no-macro` | `litmus-packages/macros/macro-in-template.reject.json`, `litmus-packages/macros/plain-fn-in-template.accept.json` |
| `macro.value.decl` | `litmus-packages/macros/read-declaration.accept.json`, `litmus-packages/macros/write-declaration.reject.json`, `litmus-packages/macros/param-mode.accept.json`, `litmus-packages/macros/bind-variant.accept.json` |
| `macro.value.code` | `litmus-packages/macros/expr-source.accept.json`, `litmus-packages/macros/expr-structure.reject.json`, `litmus-packages/macros/prop-argument.accept.json`, `litmus-packages/macros/prop-precondition-unmet.reject.json`, `litmus-packages/macros/prop-postcondition-unproved.reject.json` |
| `macro.value.any` | `litmus-packages/macros/forget-index.accept.json`, `litmus-packages/macros/assume-index.reject.json`, `litmus-packages/macros/typed-check.accept.json` |
| `macro.value.identity` | `litmus-packages/macros/local-does-not-capture.accept.json`, `litmus-packages/macros/argument-names-template-local.reject.json`, `litmus-packages/macros/definition-site-name.accept.json`, `litmus-packages/macros/field-of-other-type.reject.json`, `litmus-packages/macros/unshared-name.reject.json` |
| `macro.value.var` | `litmus-packages/macros/prop-argument.accept.json`, `litmus-packages/macros/shared-var.accept.json`, `litmus-packages/macros/unshared-name.reject.json`, `litmus-packages/macros/var-wrong-type.reject.json`, `litmus-packages/macros/var-never-declared.reject.json`, `litmus-packages/macros/exposed-var.accept.json`, `litmus-packages/macros/hidden-var.reject.json` |
| `macro.value.generated` | `litmus-packages/macros/builder.accept.json`, `litmus-packages/macros/impl-for-other-type.reject.json`, `litmus-packages/macros/macro-on-generated.accept.json` |
| `macro.value.sig` | `litmus-packages/macros/forward-signature.accept.json`, `litmus-packages/macros/body-in-other-fn.reject.json`, `litmus-packages/macros/signature-as-expression.reject.json` |
| `macro.value.type` | `litmus-packages/macros/type-decides-member.reject.json`, `litmus-packages/macros/size-in-body.accept.json`, `litmus-packages/macros/size-of-open-type.reject.json` |
| `macro.value.array` | `litmus-packages/macros/array-operations.accept.json`, `litmus-packages/macros/array-at-run-time.reject.json` |
| `macro.literal` | `litmus-packages/macros/literal-struct.accept.json`, `litmus-packages/macros/literal-with-vec.reject.json`, `litmus-packages/macros/literal-with-float.reject.json`, `litmus-packages/macros/literal-placed.accept.json` |
| `macro.template` | `litmus-packages/macros/plain-fn-in-template.accept.json`, `litmus-packages/macros/template-category.reject.json`, `litmus-packages/macros/template-without-type.reject.json`, `litmus-packages/macros/template-with-type.accept.json`, `litmus-packages/macros/template-ok-result.accept.json` |
| `macro.template.splice` | `litmus-packages/macros/signature-as-expression.reject.json`, `litmus-packages/macros/literal-placed.accept.json`, `litmus-packages/macros/constant-as-literal.accept.json`, `litmus-packages/macros/shorthand-is-identifier-only.accept.json`, `litmus-packages/macros/name-not-identifier.reject.json`, `litmus-packages/macros/type-as-expression.reject.json`, `litmus-packages/macros/sequence-in-wrong-position.reject.json` |
| `macro.template.fragment` | `litmus-packages/macros/bind-variant.accept.json`, `litmus-packages/macros/shared-var.accept.json`, `litmus-packages/macros/builder.accept.json`, `litmus-packages/macros/empty-sequence.accept.json`, `litmus-packages/macros/conditional-member.accept.json`, `litmus-packages/macros/skipped-member-absent.reject.json`, `litmus-packages/macros/wrong-sequence.reject.json`, `litmus-packages/macros/sequence-in-wrong-position.reject.json`, `litmus-packages/macros/fragment-from-helper.accept.json` |
| `macro.template.scope` | `litmus-packages/macros/body-in-other-fn.reject.json`, `litmus-packages/macros/used-in-scope.accept.json`, `litmus-packages/macros/escapes-scope.reject.json` |
| `macro.use.params` | `litmus-packages/macros/prop-argument.accept.json`, `litmus-packages/macros/vec-parameter.reject.json`, `litmus-packages/macros/options-with-code.reject.json` |
| `macro.use.call` | `litmus-packages/macros/square.accept.json`, `litmus-packages/macros/result-type-unnamed.reject.json`, `litmus-packages/macros/expected-type-flows.accept.json`, `litmus-packages/macros/pattern-argument.accept.json`, `litmus-packages/macros/wrong-position.reject.json`, `litmus-packages/macros/argument-type.reject.json`, `litmus-packages/macros/mixed-element-types.reject.json` |
| `macro.use.attribute` | `litmus-packages/macros/builder.accept.json`, `litmus-packages/macros/wrong-subject.reject.json`, `litmus-packages/macros/macro-on-field.reject.json`, `litmus-packages/macros/derive-wrong-subject.reject.json`, `litmus-packages/macros/derive-macro-by-name.accept.json` |
| `macro.use.subject-mut` | `litmus-packages/macros/wrap-body.accept.json`, `litmus-packages/macros/assign-name.reject.json`, `litmus-packages/macros/new-body-type.reject.json`, `litmus-packages/macros/successful-use-changes-body.accept.json` |
| `macro.use.variadic` | `litmus-packages/macros/expected-type-flows.accept.json`, `litmus-packages/macros/no-variadic-arguments.accept.json`, `litmus-packages/macros/variadic-not-last.reject.json`, `litmus-packages/macros/mixed-element-types.reject.json`, `litmus-packages/macros/options-after-variadic.accept.json` |
| `macro.use.options` | `litmus-packages/macros/literal-struct.accept.json`, `litmus-packages/macros/literal-placed.accept.json`, `litmus-packages/macros/positional-options.reject.json`, `litmus-packages/macros/options-with-code.reject.json`, `litmus-packages/macros/options.accept.json`, `litmus-packages/macros/unknown-option.reject.json`, `litmus-packages/macros/option-required.reject.json`, `litmus-packages/macros/options-after-variadic.accept.json`, `litmus-packages/macros/assignment-needs-braces.reject.json`, `litmus-packages/macros/assignment-in-braces.accept.json` |
| `macro.use.needs` | `litmus-packages/macros/expr-source.accept.json`, `litmus-packages/macros/needs-missing.reject.json` |
| `macro.use.expansion` | `litmus-packages/macros/prop-precondition-unmet.reject.json`, `litmus-packages/macros/prop-postcondition-unproved.reject.json`, `litmus-packages/macros/new-body-type.reject.json`, `litmus-packages/macros/bound-once.accept.json`, `litmus-packages/macros/placed-twice.reject.json`, `litmus-packages/macros/held-across-argument.reject.json`, `litmus-packages/macros/held-then-unrelated.accept.json`, `litmus-packages/macros/argument-returns.accept.json` |
| `macro.derive` | `litmus-packages/macros/shared-var.accept.json`, `litmus-packages/macros/macro-on-generated.accept.json`, `litmus-packages/macros/derive-by-macro.accept.json`, `litmus-packages/macros/no-way-to-derive.reject.json`, `litmus-packages/macros/two-derive-macros.reject.json`, `litmus-packages/macros/derive-macro-elsewhere.reject.json`, `litmus-packages/macros/derive-wrong-subject.reject.json`, `litmus-packages/macros/derive-macro-wrong-result.reject.json`, `litmus-packages/macros/derive-macro-by-name.accept.json`, `litmus-packages/macros/derive-through-shape.accept.json`, `litmus-packages/macros/requirement-met.accept.json` |
| `macro.attr` | `litmus-packages/macros/conditional-member.accept.json`, `litmus-packages/macros/skipped-member-absent.reject.json`, `litmus-packages/macros/macro-on-field.reject.json`, `litmus-packages/macros/attribute-value.accept.json`, `litmus-packages/macros/attribute-unknown-type.reject.json`, `litmus-packages/macros/attribute-twice.reject.json`, `litmus-packages/macros/error-at-field.reject.json`, `litmus-packages/macros/names-from-attributes.accept.json` |
| `macro.require` | `litmus-packages/macros/composed-requirement-unmet.reject.json`, `litmus-packages/macros/requirement-met.accept.json`, `litmus-packages/macros/requirement-unmet.reject.json`, `litmus-packages/macros/requirement-message.reject.json`, `litmus-packages/macros/requirement-as-test.reject.json` |
| `macro.require.bounds` | `litmus-packages/macros/bound-written.accept.json`, `litmus-packages/macros/bound-missing.reject.json` |
| `macro.error` | `litmus-packages/macros/composed-error-propagated.reject.json`, `litmus-packages/macros/typed-check.accept.json`, `litmus-packages/macros/template-ok-result.accept.json`, `litmus-packages/macros/error-returned.reject.json`, `litmus-packages/macros/error-not-returned.accept.json`, `litmus-packages/macros/error-at-field.reject.json`, `litmus-packages/macros/err-without-result.reject.json`, `litmus-packages/macros/helper-error-handled.accept.json` |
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
| Built-in `!` forms | RFC 0008 (proposed) adds `unfold!(call)` as a built-in expression. The `name!(..)` form is shared: a built-in name is resolved before macros and cannot be declared as a macro |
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

Hand-written expansions of eleven package cases were given to the
current compiler. It confirmed the verdicts of the three proposition
cases (`prop-argument`, `prop-precondition-unmet`,
`prop-postcondition-unproved`), `assignment-in-braces`, and the two
ownership cases now named `held-across-argument` and
`held-then-unrelated`. The rest stopped at P0300 (`i64` operators,
`Option` of a non-struct), which says nothing about their verdicts.
Writing them out also found two cases whose premise Proverb does not
have: they held a reference in a local, as in Rust, where `&` is a mode
here. They were replaced by the ownership cases.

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

**Prerequisites**, each its own piece of work, before step 0:

1. This RFC accepted, so that chapter 19 binds.
2. The generic declarations build
   ([core-generics-build](../../issues/core-generics-build.md), RFC 0007):
   generated implementations are often generic, and macro code calls
   generic functions. It also brings trait methods to the core, which the
   derive cases need end to end; today they stop at P0300.
3. Defaults for generic parameters, for `Expr<T = Any>` and the other
   indexed values; and a generic parameter whose argument is a `Trait`,
   for `TraitImpl<S, X>`. Both are tracked as issues on the RFC 0003 branch
   and are not decided. If either is late, the `macros` module may declare
   these types with compiler-known parameters, invisible to programs,
   until the general feature lands.
4. The evaluator's initial specification, in
   [macro-evaluator](../../issues/macro-evaluator.md). Written; only its
   sharing with constant functions is left open.

The package cases under `litmus-packages/macros/` are the first tests:
each step below names the rules whose cases it should make pass. They are
paper source; each step turns the cases it covers into executed ones.
Before that, a case's verdict can be checked by writing its expansion by
hand; the evidence section lists those already checked.

**Step 0. The evaluator**, as specified in the evaluator issue: checked
core of eligible functions, deterministic, within its budget, recording
every read (step 4 needs this). *Done when* a test suite of pure
functions gives the same results evaluated and compiled, and each limit
of the budget has a case that exceeds it.

**Step 1. Expression macros, by expansion.** Rules `macro.fn*`,
`macro.value.code`, `.any`, `.identity`, `.var`, `.array`,
`macro.literal`, `macro.template*`, `macro.use.params`,
`macro.use.call`, `.variadic`, `.needs`, `.expansion`. `macro fn`; backtick
templates parsed in the category their context expects; `$( .. )`;
`name!(..)` with arguments kept as balanced text until `name` resolves,
then parsed by parameter type; hygiene by identity (M22). A use is
expanded to a syntax tree with identities attached, spliced as a node and
never re-parsed as text, so that a block placed as an operand stays an
expression, then resolved,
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
**open** means not decided and not needed for the first build.

| | Question | Position | Status |
|---|---|---|---|
| M1 | Does the structural shape remain? | Yes: the shape types and implementations for them | decided |
| M2 | Proofs owed by generated implementations | Parked; per instance until shown otherwise | open |
| M3 | The compile-time evaluator | A marked subset of ordinary functions, shared with constants, built for macros first | decided |
| M4 | Core-checking generated instances | Always, in every build; revisit only if profiling shows it | decided |
| M5 | Sharing one body in development builds | Later | open |
| M6 | Results of undeclared type | Rejected (`macro.use.call`); reconsider later | decided for now |
| M7 | Code escaping a template's variable | Static rule at the definition (storing such code where it could escape), dynamic check at uses, skipped when the static rule proves no escape | decided |
| M8 | Errors | `Result<T, Error>`; `Error::at(value, msg)` only; the compiler builds the diagnostic; obligations not observable; a failed use publishes nothing | decided |
| M9 | Options and parameters | One `Literal` struct, last, filled by `key = value` after positional and variadic arguments; `Default` optional; the class `Literal`; `ConstArray` | decided |
| M10 | How `#[derive(X)]` finds its macro | `derive X using m;` in the trait's package | decided |
| M11 | Starting operations on values | As in the Values table; one `require` on a type with an optional message | decided |
| M12 | Template rules | Typed fragment sequences built with `+=`; `Var` for shared variables; `$ident` only; placement by position; every template has an expected type. To revisit in the build: ergonomics, and an inline accumulating `for` | decided, tentatively |
| M13 | Spellings | `macro fn`, backticks, `$( .. )`, `name!(..)`, `#[attr(..)]`, `require`, `Any`, `Literal`, `ConstArray`, `Var`, `derive X using m;`, module `macros` | decided |
| M14 | Collected items | A separate design | open |
| M15 | How a definition is checked | In place, `require` counting only after it in the same function; anything undecided per use; an invented sample for tests only | decided |
| M16 | Classes as macros | Not designed | open |
| M17 | Macros in their own package | Checked on demand; least fixed point; collisions separate | decided |
| M18 | How opaque a type is | Nothing in names or signatures; equality and size in bodies, closed types, target size | decided |
| M19 | What a use must check | `macro.use.expansion`; the table above is guidance only | decided |
| M20 | Two stages | As written, enforced when the macro runs; a check at the definition later | decided |
| M21 | Signatures | Opaque and complete; `named(n)` with fresh `params`, `args()`; a body stays in its function | decided |
| M22 | Identity | Carried by values; `Var::new` hidden, `Var::exposed` visible to argument code | decided |
| M23 | Stating the names a macro generates | Dropped | decided |
| M24 | Should `derive impl` become a derive macro? | Yes: `derive impl` is retired | decided |

## Unresolved questions

Blocking acceptance: an adversarial review of the rules and examples in a
fresh session, after which the RFC is marked `proposed` for the owner's
decision.

Blocking the build: the rules; the evaluator; generic parameter defaults.

For the build to answer, with measurements: the cost of checking a
macro's ordinary code early; how much a use saves under the compiler's
own facts, joins and proof search; whether a chain of private arithmetic
can be kept as one term given that checked arithmetic has obligations at
each step; the cost of core-checking every instance.

Deferred: M2, M5, M6, M14, M16; warnings from macros; closures over
arguments; an argument whose result is a borrow or a moved value.
