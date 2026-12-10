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
not confused by the template's own `v`.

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
type checking, so declaring macros can run before it, in parallel, and
their results do not depend on order.

### Two kinds, no rounds

```
macro fn view<S>(s: Struct<S>) -> Struct { `struct $(concat(s.name, "View")) {}` }   // declaring

#[derive(view)]
struct A {}

macro fn empty_view() -> Expr<AView> { `AView {}` }                                   // expression
```

A macro whose result is declarations is a declaring macro. Its code and
templates may name only written declarations and other packages
(`macro.fn.tier`). All declaring macros of a package are checked first
and their uses evaluated, in any order; then the names they generated are
merged and collisions reported (`macro.collision`); then everything else
is checked, including expression macros, which may name generated
declarations as `empty_view` does.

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
`prove!` for a fact in scope and `unfold!`, from RFCs 0036 and 0046. Its
exact form is settled with those RFCs in the build; the rule does not
depend on it.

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

### Values the compiler holds

A non-code parameter, an options struct and an attribute's value must be
of a type that is `Literal` and `Structural` (RFC 0052): the compiler
can hold the value, and can compare two of them with the answer `==`
would give. Text is `Static<str>`. A macro computes a name with
`std::macros::concat`.

```
#[derive(Default, PartialEq, Eq, Literal, Structural)]
struct Opts { prefix: Static<str> }

macro fn getters<S>(s: Struct<S>, o: Opts) -> Impl<S> { .. }

#[derive(getters(prefix = "get_"))]
struct P { x: u32 }
```

### Compile time

What is done once, where the macro is declared: its ordinary code is
checked and core-checked like any function; each template is parsed,
resolved and type-checked into a typed tree with a typed hole at each
`$( )`; proofs that do not depend on holes are found; lemmas are checked
as ordinary logic functions.

What is done per use:

| Step | Declaring macro (derive) | Expression macro |
|---|---|---|
| Parse, resolve the template | No | No |
| Type-check the template | No | No |
| Type-check arguments | No code arguments | Yes, as for a call |
| Run the macro's ordinary code | Yes, in the evaluator | Only if it has any; a macro that is one template does not run |
| Check `require`s and names | Yes | Yes |
| Proof search | Never | Only for obligations that mention an argument |
| Elaborate the stitched tree, core-check | Yes | Yes |

The evaluator interprets the erased runtime form of macro code, the same
form the backends take, so it has one representation to keep up with and
is compared with the three backends by the existing differential runs. It
is bounded: 10 million steps, 256 MiB and 512 frames a use.

The uses of declaring macros in a package are independent and run on the
shared pool. A package's signature is complete once they have run, which
is before any body is checked, so dependents start as early as they do
today.

## Rules

The proposed rules are [chapter 21](../../spec/21-macros.md). Their
examples are package cases under `litmus-packages/macros/`, paper source.

| Rule | Examples |
|---|---|
| `macro.fn` | `litmus-packages/macros/composed-error-propagated.reject.json`, `litmus-packages/macros/composed-requirement-unmet.reject.json`, `litmus-packages/macros/macro-as-value.reject.json`, `litmus-packages/macros/square.accept.json` |
| `macro.fn.code` | `litmus-packages/macros/helper-call.accept.json`, `litmus-packages/macros/trusted-call.reject.json`, `litmus-packages/macros/unbounded.reject.json` |
| `macro.fn.no-macro` | `litmus-packages/macros/macro-in-template.reject.json`, `litmus-packages/macros/plain-fn-in-template.accept.json` |
| `macro.fn.tier` | `litmus-packages/macros/expression-macro-names-generated.accept.json`, `litmus-packages/macros/needs-each-other.reject.json`, `litmus-packages/macros/needs-generated-name.reject.json`, `litmus-packages/macros/needs-own-output.reject.json`, `litmus-packages/macros/order-of-items.accept.json`, `litmus-packages/macros/same-package.accept.json` |
| `macro.value.decl` | `litmus-packages/macros/bind-variant.accept.json`, `litmus-packages/macros/param-mode.accept.json`, `litmus-packages/macros/read-declaration.accept.json`, `litmus-packages/macros/write-declaration.reject.json` |
| `macro.value.code` | `litmus-packages/macros/expr-source.accept.json`, `litmus-packages/macros/expr-structure.reject.json`, `litmus-packages/macros/expr-type-read.reject.json`, `litmus-packages/macros/proposition-argument.accept.json` |
| `macro.value.any` | `litmus-packages/macros/assume-index.reject.json`, `litmus-packages/macros/convert-back.reject.json`, `litmus-packages/macros/forget-index.accept.json` |
| `macro.value.identity` | `litmus-packages/macros/argument-names-template-local.reject.json`, `litmus-packages/macros/definition-site-name.accept.json`, `litmus-packages/macros/field-of-other-type.reject.json`, `litmus-packages/macros/local-does-not-capture.accept.json`, `litmus-packages/macros/unshared-name.reject.json` |
| `macro.value.var` | `litmus-packages/macros/hidden-var.reject.json`, `litmus-packages/macros/shared-var.accept.json`, `litmus-packages/macros/unshared-name.reject.json`, `litmus-packages/macros/var-never-declared.reject.json`, `litmus-packages/macros/var-wrong-type.reject.json` |
| `macro.value.generated` | `litmus-packages/macros/builder.accept.json`, `litmus-packages/macros/generated-not-returned.reject.json` |
| `macro.value.type` | `litmus-packages/macros/requirement-met.accept.json`, `litmus-packages/macros/type-compared.reject.json`, `litmus-packages/macros/type-decides-member.reject.json` |
| `macro.value.array` | `litmus-packages/macros/array-at-run-time.reject.json`, `litmus-packages/macros/array-operations.accept.json` |
| `macro.template` | `litmus-packages/macros/plain-fn-in-template.accept.json`, `litmus-packages/macros/template-category.reject.json`, `litmus-packages/macros/template-ok-result.accept.json`, `litmus-packages/macros/template-with-type.accept.json`, `litmus-packages/macros/template-without-type.reject.json` |
| `macro.template.splice` | `litmus-packages/macros/constant-as-literal.accept.json`, `litmus-packages/macros/literal-placed.accept.json`, `litmus-packages/macros/name-not-identifier.reject.json`, `litmus-packages/macros/sequence-in-wrong-position.reject.json`, `litmus-packages/macros/shorthand-is-identifier-only.accept.json`, `litmus-packages/macros/type-as-expression.reject.json` |
| `macro.template.fragment` | `litmus-packages/macros/bind-variant.accept.json`, `litmus-packages/macros/builder.accept.json`, `litmus-packages/macros/conditional-member.accept.json`, `litmus-packages/macros/empty-sequence.accept.json`, `litmus-packages/macros/fragment-from-helper.accept.json`, `litmus-packages/macros/sequence-in-wrong-position.reject.json`, `litmus-packages/macros/shared-var.accept.json`, `litmus-packages/macros/skipped-member-absent.reject.json`, `litmus-packages/macros/wrong-sequence.reject.json` |
| `macro.template.scope` | `litmus-packages/macros/escapes-scope.reject.json`, `litmus-packages/macros/used-in-scope.accept.json` |
| `macro.template.proof` | `litmus-packages/macros/proof-left-to-search.reject.json`, `litmus-packages/macros/written-proof.accept.json` |
| `macro.use.params` | `litmus-packages/macros/options-with-code.reject.json`, `litmus-packages/macros/proposition-argument.accept.json`, `litmus-packages/macros/vec-parameter.reject.json` |
| `macro.use.call` | `litmus-packages/macros/argument-type.reject.json`, `litmus-packages/macros/expected-type-flows.accept.json`, `litmus-packages/macros/mixed-element-types.reject.json`, `litmus-packages/macros/pattern-argument.reject.json`, `litmus-packages/macros/result-type-unnamed.reject.json`, `litmus-packages/macros/square.accept.json`, `litmus-packages/macros/wrong-position.reject.json` |
| `macro.use.attribute` | `litmus-packages/macros/bare-attribute.reject.json`, `litmus-packages/macros/builder.accept.json`, `litmus-packages/macros/derive-macro-by-name.accept.json`, `litmus-packages/macros/derive-wrong-subject.reject.json`, `litmus-packages/macros/macro-on-field.reject.json`, `litmus-packages/macros/wrap-on-struct.reject.json`, `litmus-packages/macros/wrong-subject.reject.json` |
| `macro.use.subject-mut` | `litmus-packages/macros/assign-name.reject.json`, `litmus-packages/macros/body-source.reject.json`, `litmus-packages/macros/new-body-type.reject.json`, `litmus-packages/macros/successful-use-changes-body.accept.json`, `litmus-packages/macros/wrap-adds-declaration.reject.json`, `litmus-packages/macros/wrap-body.accept.json` |
| `macro.use.variadic` | `litmus-packages/macros/expected-type-flows.accept.json`, `litmus-packages/macros/mixed-element-types.reject.json`, `litmus-packages/macros/no-variadic-arguments.accept.json`, `litmus-packages/macros/options-after-variadic.accept.json`, `litmus-packages/macros/variadic-not-last.reject.json` |
| `macro.use.options` | `litmus-packages/macros/assignment-in-braces.accept.json`, `litmus-packages/macros/assignment-needs-braces.reject.json`, `litmus-packages/macros/derive-positional-argument.reject.json`, `litmus-packages/macros/literal-placed.accept.json`, `litmus-packages/macros/literal-struct.accept.json`, `litmus-packages/macros/option-required.reject.json`, `litmus-packages/macros/options-after-variadic.accept.json`, `litmus-packages/macros/options-with-code.reject.json`, `litmus-packages/macros/options-with-float.reject.json`, `litmus-packages/macros/options.accept.json`, `litmus-packages/macros/positional-options.reject.json`, `litmus-packages/macros/unknown-option.reject.json` |
| `macro.use.expansion` | `litmus-packages/macros/argument-returns.accept.json`, `litmus-packages/macros/bound-once.accept.json`, `litmus-packages/macros/held-across-argument.reject.json`, `litmus-packages/macros/held-then-unrelated.accept.json`, `litmus-packages/macros/new-body-type.reject.json`, `litmus-packages/macros/placed-twice.reject.json` |
| `macro.derive` | `litmus-packages/macros/derive-by-macro.accept.json`, `litmus-packages/macros/derive-macro-by-name.accept.json`, `litmus-packages/macros/derive-macro-elsewhere.reject.json`, `litmus-packages/macros/derive-macro-wrong-result.reject.json`, `litmus-packages/macros/derive-wrong-subject.reject.json`, `litmus-packages/macros/no-way-to-derive.reject.json`, `litmus-packages/macros/requirement-met.accept.json`, `litmus-packages/macros/shared-var.accept.json`, `litmus-packages/macros/two-derive-macros.reject.json`, `litmus-packages/macros/written-proof.accept.json` |
| `macro.attr` | `litmus-packages/macros/attribute-twice.reject.json`, `litmus-packages/macros/attribute-unknown-type.reject.json`, `litmus-packages/macros/attribute-value.accept.json`, `litmus-packages/macros/conditional-member.accept.json`, `litmus-packages/macros/error-at-field.reject.json`, `litmus-packages/macros/macro-on-field.reject.json`, `litmus-packages/macros/names-from-attributes.accept.json`, `litmus-packages/macros/skipped-member-absent.reject.json` |
| `macro.require` | `litmus-packages/macros/composed-requirement-unmet.reject.json`, `litmus-packages/macros/requirement-as-test.reject.json`, `litmus-packages/macros/requirement-message.reject.json`, `litmus-packages/macros/requirement-met.accept.json`, `litmus-packages/macros/requirement-unmet.reject.json` |
| `macro.require.bounds` | `litmus-packages/macros/bound-missing.reject.json`, `litmus-packages/macros/bound-written.accept.json` |
| `macro.error` | `litmus-packages/macros/composed-error-propagated.reject.json`, `litmus-packages/macros/err-without-result.reject.json`, `litmus-packages/macros/error-at-field.reject.json`, `litmus-packages/macros/error-not-returned.accept.json`, `litmus-packages/macros/error-returned.reject.json`, `litmus-packages/macros/helper-error-handled.accept.json`, `litmus-packages/macros/template-ok-result.accept.json` |
| `macro.error.atomic` | `litmus-packages/macros/failed-use-adds-nothing.reject.json`, `litmus-packages/macros/successful-use-changes-body.accept.json` |
| `macro.collision` | `litmus-packages/macros/collides-with-written.reject.json`, `litmus-packages/macros/generated-names-distinct.accept.json`, `litmus-packages/macros/members-collide.reject.json`, `litmus-packages/macros/two-macros-one-name.reject.json` |
| `gen.derive` | `litmus-packages/macros/derive-by-macro.accept.json`, `litmus-packages/macros/derive-list.accept.json`, `litmus-packages/macros/no-way-to-derive.reject.json` |
| `gen.derive.impl` | `litmus-packages/macros/derive-impl-retired.reject.json` |

The existing rules this RFC would revise (`gen.derive`, `gen.derive.impl`,
the three `gen.derive.shape` rules, `types.class.derive.compiler`,
`logic.forms` and `overview.non-goals`) are listed with their revisions at
the end of chapter 21. Their accepted texts are not edited in this pull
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
| Modules, compilation and caching | Declaring macros run before type checking, in parallel, with no rounds. A use's result depends on the subject as written, the arguments and the macro's code; that is its cache key. Macros work across packages: a package exports its macros with their checked templates |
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

Open in [the issue](../../issues/macro-choices.md):

- **N1. `macro fn` or `macro`.** Recommended: `macro fn`, as `logic fn`
  and `extern fn` are written. Blocks only the grammar.
- **N2. `#[when(p, a)]` back to `#[cfg_attr(p, a)]`**, which the owner
  raised as part of this work. Recommended: yes, same meaning. Not in the
  rules above until decided; it is a change to RFC 0028's attribute set.
- **N3. A derive macro that adds a type with a computed name**
  (`#[derive(builder)]` adding `RequestBuilder`). Allowed by the rules
  above. Companion functions were cut because their names are not
  visible; the same objection applies here. Recommended: keep, because
  the name appears in the user's own code where the type is used and a
  wrong guess is an ordinary "nothing named" error. Blocks
  `macro.value.generated` and the builder cases.
- **N4. The typed fold** for checking a proof chain at the macro's
  definition. Deferred by the owner on 2026-12-10 to a follow-on RFC.
- **N5. Logical types as constant arguments** (`Nat`). With S7 of RFC
  0052.

Carried from the first draft and unchanged: M2's remaining half, proofs
for enums and generic types, is build work under step 5 and is not shown
by any spike.

An adversarial review of this draft in a fresh session has not been done.
The RFC stays `draft` until it has.
