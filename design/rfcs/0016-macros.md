# RFC 0016: Macros

- **Status:** proposed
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

This is the second draft. The first (2026-12-03, PR #61, built as a spike
in PR #69) was reviewed on 2026-12-10 against the language as it now
stands, and the owner decided the points below one by one. The decision
log is in [the issue](../../issues/macro-choices.md).

| Changed from the first draft | Now |
|---|---|
| Derives | Macros are the only way to make a trait derivable. `derive impl` and the shape types are retired |
| Proofs for derived code (was parked, M2) | Written by the macro as calls to lemmas that are checked once; a use checks the assembled proof and finds none |
| Attribute forms | `#[derive(m)]` on a type and `#[wrap(m)]` on a function, and no other. A macro on a function replaces its body and adds nothing |
| Arguments of `name!(..)` | Expressions only. A proposition is `Expr<Prop>` |
| Constant arguments, options, attribute values | Of a type that is `Literal` and `Structural` (RFC 0052) |
| Which macros can run (was a fixed point over rounds) | Two kinds, decided by the result type: declaring macros run first and may not name generated declarations; expression macros run after and may |
| Two stages | Gone: macro code cannot compare types, ask a size or read a body's text, so nothing it generates depends on resolution |
| The module of macro types | `std::macros`, ordinary `std` source marked as language items |
| Left out of this version | `Var::exposed`, the type of an argument, converting `Expr` back to `Expr<T>`, `needs` on a macro, signatures, the values `Static` and `Trait`, collected items |

Accepting this RFC authorizes chapter 21, the revisions it lists to
`gen.derive`, `gen.derive.impl`, the `gen.derive.shape` rules,
`types.class.derive.compiler`, `logic.forms` and `overview.non-goals`,
and the build described under [Implementation](#implementation).

It depends on RFCs that are not on the main branch: 0052 (static data,
PR #165, which this branch is stacked on), 0018 (language items and
`#[attr(..)]`), 0028 (the closed attribute set and the grammar chapter),
0036 (`by` proofs) and 0046 (`unfold!` as a term). Where this text uses
their forms it says so.

Nothing here is implemented on the current compiler. The 124 package
cases are paper source: they are not parsed and have not been run. What
has been run is listed under [Evidence](#evidence).

## Motivation

Three kinds of code are written by hand today and should not be.

```
#[derive(PartialEq, Clone, Debug)]              // one implementation per trait per type
struct Request { url: Url, retries: u32 }

check!(n > 0);                                   // an expression with its own text in the message

#[wrap(traced)]                                  // the same prologue on many functions
fn add(a: u32, b: u32) -> u32 { a + b }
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

Templates, `concat` and the types of `std::macros` exist only in a
`macro fn` (`macro.fn`). A helper that needs them is a `macro fn` too,
and a `macro fn` is called as a function only from another one. An
ordinary `fn` can still be called from a macro, and then it is an
ordinary function that run-time code may call as well. The owner chose
this over inferring "compile-time only" from a function's body
(2026-12-10): one keyword, visible at the declaration, and no way for
run-time code to compute a `Static<str>`.

```
macro fn setter(name: Static<str>) -> Static<str> { concat("with_", name) }
fn parse_width(s: Static<str>) -> u32 { if s == "wide" { 64u32 } else { 32u32 } }   // callable from both
```

### Three ways to use one

| Form | Where | The macro |
|---|---|---|
| `name!(args)` | An expression, statement, type, pattern or a module's items | Has no subject. Arguments are expressions |
| `#[derive(m)]`, `#[derive(m(k = v))]`, `#[derive(X)]` | A struct or enum | Takes `Struct<S>`, `Enum<S>` or `Decl<S>` first and returns declarations, which are added beside the type. `X` is a trait with a derive macro |
| `#[wrap(m)]`, `#[wrap(m(k = v))]` | A function | Takes `f: &mut Fn`, may assign `f.body` only, returns nothing |

There is no bare `#[m]`. The attribute set stays closed (RFC 0028), and a
reader sees from the attribute alone whether a declaration is added
(`derive`) or a body is replaced (`wrap`). A macro on a function adds no
function: the owner cut companion functions because their names cannot be
seen where they are used.

Arguments of `name!( )` are parsed as expressions and nothing else. A
pattern or a type as an argument would need the parser to know the
macro's signature, or a marker; neither is in this version. After the
positional arguments come options, `key = value`, which fill the macro's
last parameter when it is a struct (`macro.use.options`). The arguments
of a macro in `derive` or `wrap` are options only.

### What a macro can see

A macro sees declarations as written: a struct's name, fields and
attributes; a function's name and parameters. It can place a field's type
in a template and state a requirement on it:

```
for f in s.fields { f.ty.require(PartialEq); }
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
for f in s.fields {
    inits  += `$f: $me.$f,`;                  // a move: nothing required
    f.ty.require(Clone);
    copies += `$f: $me.$f.clone(),`;          // `Clone::clone`, resolved here, once
    // `$me.$f.len()` would be rejected here, at the macro
}
```

So `require` does two jobs: it is an obligation of each use, and it is
the bound that lets the template be typed where the macro is declared.
Using a field twice by value needs `require(Copy)`, as it would for a
`T`. The owner chose this (2026-12-10) over typing field expressions
again at each use: with it, a use resolves no name and types no
expression of a template.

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

### Two kinds, no rounds

```
macro fn view<S>(s: Struct<S>) -> Struct { `struct $(concat(s.name, "View")) {}` }   // declaring

#[derive(view)]
struct A {}

macro fn empty_view() -> Expr<AView> { `AView {}` }                                   // expression
```

A macro whose result is declarations, or a `Type`, is a declaring macro.
Its code and templates may name only written declarations and other
packages (`macro.fn.tier`). The order in a package is: resolve the
written declarations; check the declaring macros, their helpers and the
constant arguments of their uses against those alone; evaluate every
declaring use, in any order; merge what they generated, report
collisions (`macro.collision`) and check every `require`; then check
everything else, including expression macros, which may name generated
declarations as `empty_view` does.

For the second step to need nothing generated, three things are limited.
A constant argument, an option and an attribute's value contain no
`size_of` or `align_of` and name no generated declaration
(`macro.use.const`). Options run no code of the program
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

macro fn same<S>(s: Struct<S>) -> TraitImpl<S, Same> {
    ..
    for f in s.fields.rev() {
        f.ty.require(Same);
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
`prove!` for a fact in scope and `unfold!`, from RFCs 0036 and 0046,
which are not on main. Its exact form is settled with those RFCs in the
build. What the rule fixes is that nothing is searched for: a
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
trait is written, passed to `require`. The nested `derive(..)` is the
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

### Wrapping a function

```
macro fn traced(f: &mut Fn) { f.body = `{ note($(f.name)); $(f.body) }`; }

#[wrap(traced)]
fn add(a: u32, b: u32) -> u32 { a + b }
```

The name, signature and contract stay as written, so callers and the
function's own contract check are unaffected by the macro's existence;
only the body is rechecked. `f.body` mentions the function's parameters
and can be placed only inside the new body (`macro.template.scope`).

`wrap` is allowed on any function that has a body and is neither
`trusted` nor a `logic fn`: free functions, methods of an
implementation, default methods of a trait and defined `extern fn`s
(owner, 2026-12-10). A `trusted` body is what a reviewer signed off, and
a macro must not replace it out of sight. A `logic fn`'s body is its
meaning: `unfold!` yields it and signatures may contain it, so wrapping
one would make signatures depend on macros that run after signatures
are known. A trait method with no body has nothing to wrap; "wrap every
implementation" would replace a body with nothing at the implementation
to show it. A wrapped `extern fn` body is checked under
`trust.abi.definition` like the written one, so a macro whose new body
needs a permission it cannot obtain is rejected at that use. With two
wraps the first written is the outer one. Every attribute of the
function is visible to each macro, whatever the order they are written
in.

### Values the compiler holds

A non-code parameter, an options struct and an attribute's value must be
of a type that is `Literal` and `Structural` (RFC 0052): the compiler
can hold the value, and can compare two of them with the answer `==`
would give. Text is `Static<str>`. A macro computes a name with
`std::macros::concat`.

```
#[derive(Model, PartialEq, Eq, Literal, Structural)]
#[model(derive(PartialEquiv, Equiv))]
struct Opts { prefix: Option<Static<str>>, upper: bool }

macro fn getters<S>(s: Struct<S>, o: Opts) -> Impl<S> { .. }

#[derive(getters(upper = true))]            // `prefix` left out: `None`
struct P { x: u32 }
```

An option may be left out only when its field is an `Option`
(owner, 2026-12-10). There is no `Default` trait in the language, a
derived one would itself be a macro's output in the same package, and
this way no code of the program runs to build options. Field defaults
written in the struct can be added later without breaking this. In
macro code `==` on such a value is done by the compiler part by part,
which is what `Structural` promises, so no generated implementation is
needed to run a macro.

### Compile time

None of this is measured: the only build of macros that exists is the
first draft's (PR 69), which was slower with macros than without and is
not this design. The table states what the rules require and allow, and
is the target for the build.

What is done once, where the macro is declared: its ordinary code is
checked and core-checked like any function; each template is parsed,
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
| Run the macro's ordinary code | Yes, in the evaluator | Only if it has any; a macro that is one template does not run |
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
is bounded: 10 million steps, 256 MiB and 512 frames a use.

The uses of declaring macros in a package are independent and run on the
shared pool. A package's signature is complete once they have run, which
is before any body is checked, so dependents start as early as they do
today. A result may be cached under the subject as written, the constant
arguments, and the code of the macro and of everything it calls.

## Rules

The proposed rules are [chapter 21](../../spec/21-macros.md). Their
examples are package cases under `litmus-packages/macros/`, paper source.

| Rule | Examples |
|---|---|
| `macro.fn` | `litmus-packages/macros/composed-error-propagated.reject.json`, `litmus-packages/macros/composed-requirement-unmet.reject.json`, `litmus-packages/macros/macro-as-value.reject.json`, `litmus-packages/macros/macro-called-at-run-time.reject.json`, `litmus-packages/macros/macro-from-another-package.accept.json`, `litmus-packages/macros/macro-item-in-plain-fn.reject.json`, `litmus-packages/macros/macro-private.reject.json`, `litmus-packages/macros/square.accept.json` |
| `macro.fn.code` | `litmus-packages/macros/helper-call.accept.json`, `litmus-packages/macros/trusted-call.reject.json`, `litmus-packages/macros/unbounded.reject.json` |
| `macro.fn.no-macro` | `litmus-packages/macros/macro-in-function.reject.json`, `litmus-packages/macros/macro-in-template.reject.json`, `litmus-packages/macros/plain-fn-in-template.accept.json` |
| `macro.fn.tier` | `litmus-packages/macros/declaring-template-uses-macro.reject.json`, `litmus-packages/macros/expression-macro-names-generated.accept.json`, `litmus-packages/macros/expression-template-impl.reject.json`, `litmus-packages/macros/needs-each-other.reject.json`, `litmus-packages/macros/needs-generated-name.reject.json`, `litmus-packages/macros/needs-own-output.reject.json`, `litmus-packages/macros/order-of-items.accept.json`, `litmus-packages/macros/same-package.accept.json` |
| `macro.value.decl` | `litmus-packages/macros/bind-variant.accept.json`, `litmus-packages/macros/param-mode.accept.json`, `litmus-packages/macros/read-declaration.accept.json`, `litmus-packages/macros/write-declaration.reject.json` |
| `macro.value.code` | `litmus-packages/macros/expr-source.accept.json`, `litmus-packages/macros/source-compared.accept.json`, `litmus-packages/macros/expr-structure.reject.json`, `litmus-packages/macros/expr-type-read.reject.json`, `litmus-packages/macros/proposition-argument.accept.json` |
| `macro.value.any` | `litmus-packages/macros/assume-index.reject.json`, `litmus-packages/macros/convert-back.reject.json`, `litmus-packages/macros/forget-index.accept.json` |
| `macro.value.identity` | `litmus-packages/macros/argument-break.accept.json`, `litmus-packages/macros/argument-names-template-local.reject.json`, `litmus-packages/macros/definition-site-name.accept.json`, `litmus-packages/macros/field-of-other-type.reject.json`, `litmus-packages/macros/local-does-not-capture.accept.json`, `litmus-packages/macros/unshared-name.reject.json` |
| `macro.value.var` | `litmus-packages/macros/hidden-var.reject.json`, `litmus-packages/macros/shared-var.accept.json`, `litmus-packages/macros/unshared-name.reject.json`, `litmus-packages/macros/var-never-declared.reject.json`, `litmus-packages/macros/var-wrong-type.reject.json` |
| `macro.value.generated` | `litmus-packages/macros/builder.accept.json`, `litmus-packages/macros/generated-not-returned.reject.json` |
| `macro.value.type` | `litmus-packages/macros/requirement-met.accept.json`, `litmus-packages/macros/type-compared.reject.json`, `litmus-packages/macros/type-decides-member.reject.json` |
| `macro.value.trait` | `litmus-packages/macros/chosen-trait-member.reject.json`, `litmus-packages/macros/generated-type-chosen-derive.accept.json` |
| `macro.value.array` | `litmus-packages/macros/array-at-run-time.reject.json`, `litmus-packages/macros/array-operations.accept.json` |
| `macro.template` | `litmus-packages/macros/plain-fn-in-template.accept.json`, `litmus-packages/macros/template-category.reject.json`, `litmus-packages/macros/template-ok-result.accept.json`, `litmus-packages/macros/template-with-type.accept.json`, `litmus-packages/macros/template-without-type.reject.json`, `litmus-packages/macros/template-as-argument.reject.json`, `litmus-packages/macros/template-type-renamed.reject.json` |
| `macro.template.leave` | `litmus-packages/macros/template-own-loop.accept.json`, `litmus-packages/macros/template-returns.reject.json`, `litmus-packages/macros/template-tries.reject.json`, `litmus-packages/macros/template-breaks-outward.reject.json` |
| `macro.template.splice` | `litmus-packages/macros/constant-as-literal.accept.json`, `litmus-packages/macros/literal-placed.accept.json`, `litmus-packages/macros/name-not-identifier.reject.json`, `litmus-packages/macros/sequence-in-wrong-position.reject.json`, `litmus-packages/macros/shorthand-is-identifier-only.accept.json`, `litmus-packages/macros/text-looks-up-member.reject.json`, `litmus-packages/macros/type-as-expression.reject.json` |
| `macro.template.fragment` | `litmus-packages/macros/bind-variant.accept.json`, `litmus-packages/macros/builder.accept.json`, `litmus-packages/macros/conditional-member.accept.json`, `litmus-packages/macros/empty-sequence.accept.json`, `litmus-packages/macros/fragment-from-helper.accept.json`, `litmus-packages/macros/sequence-in-wrong-position.reject.json`, `litmus-packages/macros/shared-var.accept.json`, `litmus-packages/macros/skipped-member-absent.reject.json`, `litmus-packages/macros/wrong-sequence.reject.json` |
| `macro.template.opaque` | `litmus-packages/macros/field-moved-without-requirement.accept.json`, `litmus-packages/macros/field-used-twice.reject.json`, `litmus-packages/macros/member-without-requirement.reject.json` |
| `macro.template.scope` | `litmus-packages/macros/escapes-scope.reject.json`, `litmus-packages/macros/used-in-scope.accept.json` |
| `macro.template.proof` | `litmus-packages/macros/proof-left-to-search.reject.json`, `litmus-packages/macros/written-proof.accept.json` |
| `macro.use.params` | `litmus-packages/macros/options-with-code.reject.json`, `litmus-packages/macros/proposition-argument.accept.json`, `litmus-packages/macros/vec-parameter.reject.json` |
| `macro.use.call` | `litmus-packages/macros/argument-type.reject.json`, `litmus-packages/macros/expected-type-flows.accept.json`, `litmus-packages/macros/mixed-element-types.reject.json`, `litmus-packages/macros/pattern-argument.reject.json`, `litmus-packages/macros/result-type-unnamed.reject.json`, `litmus-packages/macros/square.accept.json`, `litmus-packages/macros/wrong-position.reject.json` |
| `macro.use.attribute` | `litmus-packages/macros/bare-attribute.reject.json`, `litmus-packages/macros/builder.accept.json`, `litmus-packages/macros/derive-macro-by-name.accept.json`, `litmus-packages/macros/derive-wrong-subject.reject.json`, `litmus-packages/macros/macro-on-field.reject.json`, `litmus-packages/macros/wrap-on-struct.reject.json`, `litmus-packages/macros/wrong-subject.reject.json` |
| `macro.use.subject-mut` | `litmus-packages/macros/assign-name.reject.json`, `litmus-packages/macros/body-source.reject.json`, `litmus-packages/macros/new-body-type.reject.json`, `litmus-packages/macros/successful-use-changes-body.accept.json`, `litmus-packages/macros/wrap-adds-declaration.reject.json`, `litmus-packages/macros/wrap-body.accept.json`, `litmus-packages/macros/wrap-default-method.accept.json`, `litmus-packages/macros/wrap-extern.accept.json`, `litmus-packages/macros/wrap-logic.reject.json`, `litmus-packages/macros/wrap-no-body.reject.json`, `litmus-packages/macros/wrap-twice.accept.json` |
| `macro.use.variadic` | `litmus-packages/macros/expected-type-flows.accept.json`, `litmus-packages/macros/mixed-element-types.reject.json`, `litmus-packages/macros/no-variadic-arguments.accept.json`, `litmus-packages/macros/options-after-variadic.accept.json`, `litmus-packages/macros/variadic-not-last.reject.json` |
| `macro.use.options` | `litmus-packages/macros/assignment-in-braces.accept.json`, `litmus-packages/macros/assignment-needs-braces.reject.json`, `litmus-packages/macros/derive-positional-argument.reject.json`, `litmus-packages/macros/literal-placed.accept.json`, `litmus-packages/macros/literal-struct.accept.json`, `litmus-packages/macros/option-left-out.accept.json`, `litmus-packages/macros/option-required.reject.json`, `litmus-packages/macros/options-after-variadic.accept.json`, `litmus-packages/macros/options-not-structural.reject.json`, `litmus-packages/macros/options-with-code.reject.json`, `litmus-packages/macros/options.accept.json`, `litmus-packages/macros/positional-options.reject.json`, `litmus-packages/macros/unknown-option.reject.json` |
| `macro.use.const` | `litmus-packages/macros/option-constant.accept.json`, `litmus-packages/macros/option-with-size.reject.json`, `litmus-packages/macros/option-size-through-call.reject.json` |
| `macro.use.expansion` | `litmus-packages/macros/argument-returns.accept.json`, `litmus-packages/macros/bound-once.accept.json`, `litmus-packages/macros/held-across-argument.reject.json`, `litmus-packages/macros/held-then-unrelated.accept.json`, `litmus-packages/macros/new-body-type.reject.json`, `litmus-packages/macros/placed-twice.reject.json` |
| `macro.derive` | `litmus-packages/macros/derive-by-macro.accept.json`, `litmus-packages/macros/derive-macro-by-name.accept.json`, `litmus-packages/macros/derive-macro-elsewhere.reject.json`, `litmus-packages/macros/derive-macro-wrong-result.reject.json`, `litmus-packages/macros/derive-wrong-subject.reject.json`, `litmus-packages/macros/no-way-to-derive.reject.json`, `litmus-packages/macros/requirement-met.accept.json`, `litmus-packages/macros/shared-var.accept.json`, `litmus-packages/macros/two-derive-macros.reject.json`, `litmus-packages/macros/written-proof.accept.json` |
| `macro.derive.generated` | `litmus-packages/macros/chosen-derive-duplicate.reject.json`, `litmus-packages/macros/chosen-derive-no-parameter.reject.json`, `litmus-packages/macros/chosen-derive-unmet.reject.json`, `litmus-packages/macros/generated-type-chosen-derive.accept.json`, `litmus-packages/macros/generated-type-fixed-derive.accept.json` |
| `macro.attr` | `litmus-packages/macros/attribute-not-structural.reject.json`, `litmus-packages/macros/attribute-twice.reject.json`, `litmus-packages/macros/attribute-value.accept.json`, `litmus-packages/macros/conditional-member.accept.json`, `litmus-packages/macros/error-at-field.reject.json`, `litmus-packages/macros/macro-on-field.reject.json`, `litmus-packages/macros/names-from-attributes.accept.json`, `litmus-packages/macros/skipped-member-absent.reject.json` |
| `macro.require` | `litmus-packages/macros/composed-requirement-unmet.reject.json`, `litmus-packages/macros/requirement-as-test.reject.json`, `litmus-packages/macros/requirement-message.reject.json`, `litmus-packages/macros/requirement-met.accept.json`, `litmus-packages/macros/requirement-unmet.reject.json`, `litmus-packages/macros/requirements-in-a-cycle.accept.json` |
| `macro.require.bounds` | `litmus-packages/macros/bound-missing.reject.json`, `litmus-packages/macros/bound-written.accept.json` |
| `macro.error` | `litmus-packages/macros/composed-error-propagated.reject.json`, `litmus-packages/macros/err-without-result.reject.json`, `litmus-packages/macros/error-at-field.reject.json`, `litmus-packages/macros/error-not-returned.accept.json`, `litmus-packages/macros/error-returned.reject.json`, `litmus-packages/macros/helper-error-handled.accept.json`, `litmus-packages/macros/template-ok-result.accept.json` |
| `macro.error.atomic` | `litmus-packages/macros/failed-use-adds-nothing.reject.json`, `litmus-packages/macros/successful-use-changes-body.accept.json` |
| `macro.collision` | `litmus-packages/macros/collides-with-written.reject.json`, `litmus-packages/macros/generated-names-distinct.accept.json`, `litmus-packages/macros/members-collide.reject.json`, `litmus-packages/macros/two-macros-one-name.reject.json` |
| `macro.model.derived` | `litmus-packages/macros/derived-model-required.accept.json`, `litmus-packages/macros/derived-model-written.reject.json`, `litmus-packages/macros/derived-model-not-required.reject.json`, `litmus-packages/macros/derived-model-by-hand.reject.json` |
| `gen.derive` | `litmus-packages/macros/derive-by-macro.accept.json`, `litmus-packages/macros/derive-list.accept.json`, `litmus-packages/macros/no-way-to-derive.reject.json` |
| `gen.derive.impl` | `litmus-packages/macros/derive-impl-retired.reject.json` |

The existing rules this RFC would revise (`gen.derive`, `gen.derive.impl`,
the three `gen.derive.shape` rules, `types.class.derive.compiler`,
`logic.forms`, `overview.non-goals`, `builtin.syntax`, `cfg.helpers` and,
in RFC 0052, `types.static.form`) are listed with their
revisions at the end of chapter 21. `builtin.syntax` today says that
user definitions in the `!` namespace are rejected and that there is no
general macro facility; that sentence goes. The accepted record
`design/derivation.md` is superseded in its parts on `derive impl` and
shape types, and accepted RFC 0004's citation of `gen.derive.impl` is
revised with it. Their accepted texts are not edited in this pull
request. The wording changes to `types.class.derive.compiler`,
`logic.forms` and `overview.non-goals` remove or replace a sentence about
what the language lacks, which no example tests.

RFC 0044 (impl termination, accepted, not on main) has a rule 4 for
`derive impl`; with `derive impl` withdrawn that rule has no subject, and
a derived implementation is checked by the general rule like a written
one. RFC 0018's `mod.attr.value` gains "of a `Literal + Structural`
type" (`macro.attr`). Both edits are made where those RFCs live, after
this one is accepted.

`gen.derive.impl` has one rejected case and no accepted one: the rule is
withdrawn, and the case records that the form is rejected.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | A macro is not a value and has no type. The types of `std::macros` are ordinary declarations whose operations the evaluator provides. Generic parameters of a macro are the indices of its values (`Struct<S>`, `Expr<T>`) |
| Contracts, logic and proofs | A use means its expansion, so contracts are those of the generated code. Declaring macros write their proofs from lemmas (`macro.template.proof`). The kernel checks every assembled proof |
| Ownership and permissions | Macro code holds no permission. Generated code is checked for ownership where it is placed; an argument placed twice is evaluated twice |
| Erasure and runtime behavior | Nothing of a macro reaches the compiled program but the code it generated |
| Modules, compilation and caching | The uses of declaring macros run before the rest of the package is type-checked, in parallel, with no rounds; the macros themselves and their constant arguments are checked first, against written declarations (`macro.fn.tier`). A use's result depends on the subject as written, the constant arguments, and the code of the macro and of what it calls; that is its cache key. A macro is exported with `pub` and imported with `use` like a function, and a package exports its macros with their checked templates. A template may name a private item of the macro's module, and that stays valid where the macro is used. RFC 0050 (accepted, not on main) removes glob imports, so a generated name cannot silently take the place of a glob-imported one |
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
evaluator in the compiler; the step from the conjunction of the fields'
equalities to the type's own equivalence (one `unfold!` per type); proofs
for enums.

## Implementation

Each step is a vertical slice from parser to core, with the Lean model
first, and is measured against the benchmark of the first build (10,000
functions, 50,000 uses).

1. Expression macros that are one template: grammar, `macro fn`, typed
   tree with holes, use as a typed call, elaboration of the stitched
   tree. No evaluator.
2. The evaluator over the erased runtime form, as a fourth backend of
   the differential run, with the budget.
3. `std::macros` as language items; ordinary code in macros; fragments.
4. Declaring macros: `derive`, `derive X using m`, the two kinds, names
   merged and collisions, in parallel.
5. Written proofs: lemmas in `std`, `macro.template.proof`, and the std
   derives (`PartialEq`, `Eq`, `Clone`, `Debug`, `Hash`, `Ord`) as
   macros. `derive impl` and the shape types are removed here.
6. `wrap`. Data attributes read by macros.
7. Macros across packages.
8. Later, as its own RFC: `assert!`, `assert_eq!` and `debug!` as `std`
   macros.

## Unresolved questions

Recorded in [the issue](../../issues/macro-choices.md). N1 to N3 are
decided; N4 and N5 are deferred and block nothing here:

- **N1. `macro fn` or `macro`.** Decided 2026-12-10: `macro fn`.
- **N2. `#[when(p, a)]` or `#[cfg_attr(p, a)]`.** Decided 2026-12-10:
  `cfg_attr`, with the meaning `cfg.helpers` gives it. The main branch
  already spells it so; RFC 0028 (not on main) had renamed it `when`, and
  that line of its attribute set is amended where RFC 0028 lives. With
  it the closed set is `derive`, `model`, `wrap`, `cfg`, `cfg_attr`,
  `test`, `path`, `decreases` and `attr`.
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
- **B3. `Ok(`..`)` as a macro's result.** Open. Five examples write a
  template as the argument of `Ok` in a macro whose result is
  `Result<K, Error>`, which B1 as written rejects. The author recommends
  allowing exactly that form: `Ok(` template `)` in the result position
  of a macro whose result is written `Result<K, E>`.
- **B4. What a step is.** Decided 2026-12-10: one step for each call
  entered, each iteration of a loop, and each scalar that an operation on
  a whole struct, enum or array touches (`macro.fn.code`). The count does
  not depend on how the compiler lowers a statement, and it bounds the
  time of a use: a loop that copies a large array each turn is charged
  for the copies. Two alternatives were set aside: calls and iterations
  alone, which do not bound time; and every lowered statement, which
  would let a use near the bound pass on one compiler and fail on the
  next.
- **B5. What the 256 MiB count.** The author's definition, not yet
  confirmed by the owner: the sizes of the local variables of the calls
  in progress. Macro code has no other storage, since it cannot call a
  `trusted` function and so cannot allocate. Storage nothing was written
  to costs no step, so a call costs the same whatever the sizes of its
  locals.

Carried from the first draft and unchanged: M2's remaining half, proofs
for enums and generic types, is build work under step 5 and is not shown
by any spike.

Decided by the owner on 2026-12-10 after the review, and written into
the rules: R1, a field's type is opaque and `require` gives its members
(`macro.template.opaque`); R2, macro items only in a `macro fn`
(`macro.fn`); R3, only `Option` options may be left out and constant
arguments have no `size_of` (`macro.use.options`, `macro.use.const`);
R4, text introduces a name and never looks one up
(`macro.template.splice`); R5, where `wrap` may be written
(`macro.use.subject-mut`).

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
  carries no `derive` or `wrap`. An implementation is global even inside
  a block, and expression macros run while bodies are being checked.
- **N9.** `e.require(X)` on an untyped `Expr`, for variadic macros over
  arguments of different types.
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

A fresh-session adversarial review was done on 2026-12-10. Its findings
and what was done about each are in the issue's log. The reviewer ran
`cargo xtask check` and nothing else: there is no macro grammar on main,
so every case here is paper source and each verdict is a reading of the
rules.
