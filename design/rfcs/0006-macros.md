# RFC 0006: Macros

- **Status:** draft
- **Issue:** issues/macro-choices.md
- **Supersedes:** none

## Summary

Add macros to Proverb. A macro is a function, written in Proverb and run by
the compiler, that takes declarations, expressions, types and constants and
returns expressions, types or new declarations. Code is written in
templates, which are checked once where the macro is defined. A use of the
macro then checks only the obligations the macro states about its
arguments.

The language's records said it would have no macros. At the owner's
direction, the pull request that carries this draft removes those
statements, so that the constraint no longer stands while the design is
tested. What each said is in the changelog. Three records are affected in
substance:

- `gen.derive` said a derive "is not a macro and runs no code when the
  program is compiled". The sentence is removed. How `#[derive]` reaches a
  macro is decision M10.
- [design/derivation.md](../derivation.md) (accepted) began from "Proverb
  has no macros". Macros supply what it lists as out of reach: per-field
  options, new named types, new functions with computed names, embedded
  languages and checked format strings. The owner's answer to M1 is that
  the structural shape remains beside them.
- [design/compile-time.md](../compile-time.md) (proposed) rejects
  compile-time code that computes types. That stands. Its three objections
  are answered under [Alternatives](#alternatives).

[design/printing.md](../printing.md) is unchanged in substance; a checked
format string becomes possible as a library.

It depends on three undecided things: functions that can be evaluated at
compile time ([constant-functions](../../issues/constant-functions.md);
the plan for sharing one evaluator is in
[macro-evaluator](../../issues/macro-evaluator.md)), defaults for generic
parameters, and which expressions may be generic arguments. The last two
are tracked on the RFC 0003 branch.

This is a draft for the owner's review. It contains no specification rules
for macros and no examples yet, and no part of the compiler implements it.
What has been run is a spike, [spikes/macros](../../spikes/macros/README.md):
a toy language and a toy macro language in Rust, testing three claims of
this design. Its results and its limits are under
[What the spike established](#what-the-spike-established). An earlier
Python model of a more restricted design, and the profile in
[Motivation](#motivation), are outside the repository. The section on
collected items is exploratory and is marked as such.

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
    let mut b = `struct $(s.name + "Builder") {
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

The body is ordinary Proverb, restricted to what can be evaluated at
compile time: pure functions over constants, strings, lists, options,
user structs and enums, and the values described below. It may call such
functions from any package. It has no I/O, no foreign calls and no
trusted functions, and its evaluation is bounded.

Names are strings. `s.name + "Builder"` is a `str`; placed where a name is
expected, it becomes that name. Whether it is a legal identifier is
checked when the macro is used.

### What a macro receives and returns

Three families of value.

**Declarations** describe things that exist. They are read-only except
where stated.

```proverb
enum Decl<S = Unknown> {
    Struct(Struct<S>), Enum(Enum<S>), Fn(Fn), Trait(Trait),
    Impl(Impl<S>), TraitImpl(TraitImpl<S>), Static(Static),
}

struct Struct<S = Unknown>  { name: str, ty: Type<S>, generics: List<Generic>,
                              fields: List<Field<S>>, impls: List<Impl<S>>,
                              attrs: Attrs, vis: Vis, span: Span }
struct Enum<S = Unknown>    { name: str, ty: Type<S>, generics: List<Generic>,
                              variants: List<Variant<S>>, impls: List<Impl<S>>,
                              attrs: Attrs, vis: Vis, span: Span }
struct Variant<S = Unknown> { name: str, index: usize, owner: Type<S>,
                              fields: List<Field<S>>, attrs: Attrs, span: Span }
struct Field<S = Unknown>   { name: str, index: usize, owner: Type<S>,
                              ty: Type, attrs: Attrs, vis: Vis, span: Span }

struct Fn      { name: str, generics: List<Generic>, params: List<Param>,
                 out: Type, needs: List<Entry>, gives: List<Entry>,
                 body: Expr, is_method: bool,
                 attrs: Attrs, vis: Vis, span: Span }
struct Param   { name: str, index: usize, mode: Mode, ty: Type,
                 attrs: Attrs, span: Span }
struct Entry   { mode: Mode, ty: Type, span: Span }
enum   Mode    { Value, Ref, RefMut }

struct Trait   { name: str, generics: List<Generic>, methods: List<Fn>,
                 attrs: Attrs, span: Span }
struct Impl<S = Unknown>
               { self_ty: Type<S>, methods: List<Fn>, attrs: Attrs, span: Span }
struct TraitImpl<S = Unknown, Tr = Unknown>
               { self_ty: Type<S>, of: Trait, methods: List<Fn>,
                 attrs: Attrs, span: Span }
struct Static  { name: str, ty: Type, attrs: Attrs, vis: Vis, span: Span }
```

A tuple struct has fields named `"0"`, `"1"`. `&` is a mode of a
parameter or of a `needs` or `gives` entry, never part of a type, so
`Param.ty` is the type alone.

**Code** is opaque: it can be placed in a template and asked for the
metadata below, and nothing else.

```proverb
enum Code { Expr(Expr), Pat(Pat), Type(Type) }

struct Expr<T = Unknown> { ty: Option<Type<T>>, span: Span, source: str }
struct Pat<T = Unknown>  { ty: Option<Type<T>>, span: Span, source: str }
struct Type<T = Unknown> { .. }
```

`Type` is opaque. It cannot be compared, matched on or traced back to a
declaration. A decision that depends on a type goes through a trait bound;
a decision about which members to generate goes through names and
attributes. This restriction is what allows names to be computed before
types are resolved ([Pipeline](#pipeline)).

**Constants** are everything else a macro may take: `bool`, integers,
`str`, and enums, structs, tuples, `Option` and `List` built from them.
The argument is a constant expression in the caller's scope.

The generic parameters are ordinary. `Expr<T>` is an expression known to
have type `T`; `Struct<S>` is the declaration of type `S`, and a
`Field<S>` is one of its fields. `Unknown` is a zero-sized type, and a
value indexed by a known type converts implicitly to the same value
indexed by `Unknown`. `e.typed<T>()` goes back, returning an `Option`.
The second parameter of `TraitImpl` is a value parameter of type `Trait`,
so `TraitImpl<S, Eq>` is an implementation of `Eq` for `S`.

A macro creates a declaration by writing it in a template. The result is a
value like any other: `b.fields` can be read, `b.add_impl(i)` attaches an
implementation whose self type must be `b.ty`, and another macro can be
called on it, as in `derive_partial_eq(b)`. A type created this way is named
through its binding (`b.ty`); it needs no generic parameter.

### Templates

A template is code between backticks. It is parsed as Proverb in the
category its context expects: an expression, a pattern, a type or a
declaration.

`$( .. )` is the one way to leave a template. What is inside it is
ordinary Proverb, evaluated when the macro runs, and its value is placed
at that position. `$name` and `$name.field` are short for `$(name)` and
`$(name.field)`.

What a value becomes depends on where it is placed:

| Value | Position | Becomes |
|---|---|---|
| `str` | a name | that name |
| `str`, integer, `bool`, other constants | an expression | a literal |
| `Field`, `Variant` | a member or constructor name | its name |
| `Type` | a type | that type |
| `Expr`, `Pat` | an expression, a pattern | itself |
| `Fn`, `Static` | an expression | a path to it |
| `Trait` | a trait position | a path to it |

Two rules are particular to templates.

- A `for` directly inside `$( .. )` collects: its value is the values of
  its body, in order. An `if` without `else` contributes nothing when
  false.
- A template for part of a construct (one field, one match arm, one
  statement) may appear only inside the `$( .. )` whose position gives it
  a category. It cannot be bound, stored or returned. Whole expressions,
  patterns, types and declarations can.

Names written in a template refer to what they mean where the macro is
defined. A local variable a template introduces cannot be seen by code
passed in from the caller, and the reverse.

An expression that mentions a variable bound inside a template must not
leave the scope of that binding. The macro's definition is rejected if it
can; a check when the macro runs is the backstop.

### Using a macro

The macro's signature decides where it may be used.

| Signature | Use | Effect |
|---|---|---|
| First parameter is a declaration type | `#[name(..)]` on an item of that kind | Returned declarations are added beside the item |
| First parameter is `&mut` a declaration type | the same | The macro may also change the item |
| No declaration parameter; returns `Expr` | `name!(..)` in an expression | Replaced by the result |
| The same; returns `Type`, `Pat` or declarations | `name!(..)` in a type, a pattern or a module | Replaced by the result |

Attributes on fields, variants and parameters are never macros. They are
data, written `#[attr(Value)]` with a constant of a declared type, and
read with `f.attrs.has<Skip>()` and `f.attrs.get<Rename>()`. `attr` is
also allowed on statics and functions.

Arguments are parsed according to the parameter's type: an `Expr`
parameter takes an expression, `Pat` a pattern, `Type` a type, and any
other type a constant expression. The arguments of `name!(..)` are
therefore kept as balanced text until `name` is resolved. A macro cannot
define a macro.

A last parameter written `..xs: List<X>` takes the remaining arguments.
`List<Expr<T>>` requires them to share a type; `List<Expr>` lets each have
its own.

Options are one struct parameter, and `key = value` in an attribute fills
its fields; unwritten fields take the struct's default. Macros have no
default parameter values, as functions have none.

```proverb
struct InstrumentOpts { level: Level }
macro fn instrument(f: &mut Fn, opts: InstrumentOpts) {
    f.body = `{ let _span = trace::enter($(f.name), $(opts.level)); $(f.body) }`;
}
```

A macro with a `&mut` subject may assign `body` only. The name, parameters
and contract of the function are unchanged by construction, so its callers
are unaffected. Macros without `&mut` on one item do not depend on their
order; those with it run in the order written.

A macro's own `needs` states what its result takes from the scope where it
is used:

```proverb
macro fn assert(cond: Expr<bool>) -> Expr<()> needs Panic {
    `if !$cond { panic($("assertion failed: " + cond.source)); }`
}
```

### Obligations and errors

`require` states a condition on the macro's arguments that the compiler
must establish at each use.

```proverb
f.ty.require(Serialize);       // this field's type implements Serialize
d.require_fields(Eq);          // every field's type implements Eq
args[i].require(Display);      // this argument's type implements Display
```

It returns nothing. A macro cannot ask whether a trait is implemented and
branch on the answer, because the answer could depend on implementations
that other macros generate. After a `require`, the template is checked
assuming the condition. When it fails at a use, the compiler reports it at
the field or argument:

```
error: `Point` cannot derive `Eq`
  --> src/geo.prvb:4:5
   |
 2 | #[derive(Eq)]
   |          -- required by this derive
 4 |     tag: Label,
   |     ^^^^^^^^^^ `Label` does not implement `Eq`
```

An error the macro finds itself (a malformed format string, two attributes
that conflict) is returned:

```proverb
struct Error { span: Span, message: str, notes: List<(Span, str)> }

macro fn format(fmt: str, ..args: List<Expr>) -> Result<Expr<String>, Error>
```

`Err` becomes a compiler error at its span, with the use of the macro
noted. Spans come from the values the macro holds, including a range
within a string argument. A macro that cannot fail returns its value
directly. An abort while the macro runs is reported as a fault in the
macro, with the chain of calls inside it.

For a generic type, the bounds of a generated implementation
(`impl<A: Eq> Eq for Pair<A>`) are written in the template. They are not
inferred from `require`; a `require` is checked under them.

### What is checked, and when

A macro is checked once, in the package that defines it. Its ordinary code
is type-checked as Proverb. Each template is checked with the macro's
arguments abstract: `S` is some type, a `Field<S>` is some member of it
whose type is `f.ty`, an `Expr<T>` is some expression of type `T`, and each
`require` is an assumption. What remains for each use is a list:

- the `require` conditions;
- conditions on computed structure: generated names are legal and
  distinct, a constructed value names every field once, a `match` covers
  every variant;
- the macro's `needs`, against the scope of the use;
- any placement the definition could not check, because no parameter type
  and no `require` says enough about it.

The last item is the fallback. A macro written against `Unknown`
throughout still works, and each of its uses is checked after expansion.
The build reports which macros do this.

```proverb
macro fn impl_zero(..ts: List<Type>) -> List<TraitImpl> {
    ts.map(|t| `impl Zero for $t { fn zero() -> Self { 0 } }`)
}
```

Nothing here says `0` has type `$t`, so each generated implementation is
checked when `impl_zero!(u8, u16)` is used.

A generated implementation of a trait with laws, or with a contract
against the type's model (`gen.derive.checked`), owes the same proofs as a
written one. Decision M2 is where they come from.

### How the definition check knows what `require` established

The macro is not run on real arguments when it is defined, so a `require`
cannot be evaluated then. The check has to treat it as the source of an
assumption about an abstract argument. Two ways to do that, which
decision M15 chooses between:

- **In place.** Each template is checked where it is written. Its holes
  have the types the macro's code gives them: `f` is a `Field<S>`, so
  `self.$f` has the abstract type `f.ty`. A `require` on `f` that is
  always executed when the template is reached adds `f.ty: Trait` to what
  the template may assume; `require_fields` adds it for every field of the
  declaration. A `require` inside a helper function counts if the helper's
  contract says so. This is ordinary flow reasoning over the macro's code,
  and it is what the rest of this RFC describes.
- **On a representative.** The compiler runs the macro once on an invented
  use: a declaration with one field of each kind the macro can
  distinguish, every field of its own unknown type. Whatever the macro
  required of those types while it ran is what is known about them, and
  the expansion is then checked as ordinary code. `require` needs no
  special treatment, and helpers need no contracts. It is sound only for
  macros whose behavior depends on their input through a fixed set of
  tests; a macro that branches on a field's name, on a count or on the
  contents of a string has paths the representative does not take.

The spike implements the second, because it is small, and uses it to find
which conditions any definition check needs.

### What the spike established

[spikes/macros](../../spikes/macros/README.md) models structs with typed
fields and two attributes, a small expression language with a checker, and
macros built from templates, loops over filtered field lists, attribute
tests, computed names and `require`. It has no enums, no `match`, and no
general macro code. Its results:

- **Checked once agrees with checking every expansion.** Over ten seeds,
  545,612 random macros were accepted by the definition check, and
  3,676,532 of their uses passed their obligations; in none did the
  ordinary checker reject the expansion.
- **Eight conditions are each needed.** Removing any one produces a
  disagreement. Seven were expected. The eighth was found by the test:
  when loops nest, the template holds two fields at once, and they may
  have different types even when they are of the same kind. The first
  version of the check missed this and accepted a macro that compared two
  such fields. Checking in place does not have this problem, since two
  loop variables have two abstract types.
- **Names before types.** A builder's generated names are the same in
  every order of processing a package whose types refer to each other's
  generated types. A variant that asks whether a field's type is known
  yet gives different names in different orders, and the definition check
  rejects it.
- **The fallback is real.** The macro that writes `0` at a type it knows
  nothing about is classified for checking at each use.

A second spike, on the pipeline (M17), models every stage as a memoized
query. A macro is used in the crate that defines it. Which macros can run
is a least fixed point: one whose ordinary code mentions a generated name
can run once a struct whose macros can all run generates it. 300,000
random crates give the same names, owners, bodies, verdicts and
collisions in whatever order they are asked, and 30,000 crates with 30
edits each match a rebuild after every edit. It type-checks nothing, so
it does not measure the cost of checking a macro's ordinary code early.

Two further spikes concern what a use must still check (M19). With
moves, borrows, permissions and early exits, checking a template once and
keeping only what an argument can observe of it accepts exactly what
checking the expansion accepts, over 3.6 million random uses, and the two
behave alike. With facts, the same holds once branch conditions and the
private computation they depend on are kept, and 42% of the template's
own requirements were established once. Neither models Proverb's proofs
or its core checker.

What it does not establish: that an in-place check of macros written in
full Proverb is sound, or its cost in the compiler. The spike's timing
(obligations at about half the cost of rechecking, in a toy checker) says
only that the direction is right.

**Proofs (M2).** The owner's expectation is that templates are ordinary
Proverb, so a proof can be established generically, and failing that,
certainly after instantiation. Two findings:

- In the spike's toy logic, the contract of a derived comparison ("true
  exactly when every field is equal") is established once on the
  representative, and then holds on every use tried. A version that skips
  some fields is not established once; it holds on the uses with nothing
  skipped and fails on the rest, where checking the instance catches it.
  The toy logic is a truth table over one atom per field. It is not
  Proverb's prover, and a fixed representative is not an induction over
  fields.
- The real compiler could not be used. The code a derive of `PartialEq`
  would generate for a three-field struct was written by hand and given to
  `proverb check`. It reports P0300: methods of a trait implementation,
  `==` on models, and a contract stating equality field by field are not
  translated to the core yet. So "certainly after instantiation" is
  untested until elaboration covers them.

### Pipeline

Tentative. The owner has accepted this outline as the starting point, with
the details to be settled by building and measuring it.

Where a macro is defined: parse; check as above; store its ordinary code in
a form the compiler can evaluate, each template as checked core with
holes, and the list of remaining conditions.

Where macros are used:

1. Parse. Arguments of `name!(..)` stay as text.
2. Resolve the macro named by each attribute and each call in a module.
3. Names. Run each macro on an item with templates' function bodies not
   yet evaluated and types not yet resolved. This gives the names of new
   items and members and the heads of new implementations. It reads only
   the item's own syntax and the attribute's arguments, so its result does
   not depend on any other item or on order.
4. Resolve names and signatures for the package. Generated signatures are
   the stored ones with types filled in.
5. Every implementation head is known, generated ones included.
6. Check function bodies. A call to a macro whose result type is declared
   is checked like a call to a generic function: expected types flow into
   the arguments, and the macro does not run. A macro returning bare `Expr`
   runs here, and its arguments are checked with no expected type.
7. For each use, run the macro in full and discharge the list above. The
   result is the template and the values of its holes, not expanded
   source.
8. Translate to core by filling the holes of the checked template.
9. Check core, erase, generate code.

A type error inside generated code is reported to the macro's author at
its definition. A user sees errors about names (step 3) and about
conditions on their own types and arguments (step 7).

Changing a macro's body, with its names and signature unchanged, reruns
steps 7 to 9 for its uses. A macro package must be checked before a
package that uses it is; it need not be compiled to machine code.

### Tools

- `proverb expand <path>` prints the code generated for an item, as
  source, with each part traceable to the template it came from.
- A macro is a function and can be called in a test on a declaration
  written in the test.
- An editor asks for a type's generated members with the same query the
  compiler uses in step 3.

There is no way yet for a macro to print or to warn.

### Worked cases

A derive over structs and enums. `v.bind()` gives a pattern for a variant
and one expression per field it binds.

```proverb
macro fn derive_partial_eq<S>(d: Decl<S>) -> TraitImpl<S, PartialEq> {
    d.require_fields(PartialEq);
    `impl PartialEq for S {
        fn eq(&self, other: &Self) -> bool {
            $(match d {
                Decl::Struct(s) => `{
                    $(for f in s.fields { `if self.$f != other.$f { return false; }` })
                    true
                }`,
                Decl::Enum(e) => `match (self, other) {
                    $(for v in e.variants {
                        let (pa, xs) = v.bind();
                        let (pb, ys) = v.bind();
                        `($pa, $pb) => {
                            $(for (x, y) in xs.zip(ys) { `if $x != $y { return false; }` })
                            true
                        }`
                    })
                    _ => false,
                }`,
            })
        }
    }`
}
```

Per-field options:

```proverb
macro fn derive_serialize<S>(s: Struct<S>) -> TraitImpl<S, Serialize> {
    let fs = s.fields.filter(|f| !f.attrs.has<Skip>());
    for f in fs { f.ty.require(Serialize); }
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
type of the call into each argument.

```proverb
macro fn vec<T>(..elems: List<Expr<T>>) -> Expr<Vec<T>> {
    `{ let mut v = Vec::with_capacity($(elems.len()));
       $(for e in elems { `v.push($e);` })
       v }`
}

macro fn matches<T>(e: Expr<T>, p: Pat<T>) -> Expr<bool> {
    `match $e { $p => true, _ => false }`
}

macro fn format(fmt: str, ..args: List<Expr>) -> Result<Expr<String>, Error> {
    let parts = parse_format(fmt)?;
    Ok(`{ let mut out = String::new();
          $(for p in parts {
              match p {
                  Part::Text(t)    => `out.push_str($t);`,
                  Part::Display(i) => { args[i].require(Display);
                                        `Display::fmt(&$(args[i]), &mut out);` }
                  Part::Debug(i)   => { args[i].require(Debug);
                                        `Debug::fmt(&$(args[i]), &mut out);` }
              }
          })
          out }`)
}
```

A type generated from a trait. As written this serves only methods a
function pointer can hold (`fn.pointer.from`): no `needs` or `gives`, no
open generic parameter, a value result. `f.sig` places a whole signature,
`f.args()` passes the parameters on, and `f.fn_type()` is the type of a
pointer to the function.

```proverb
macro fn mock(t: Trait) -> Struct {
    let mut m = `struct $("Mock" + t.name) {
        $(for f in t.methods { `$("on_" + f.name): Option<$(f.fn_type())>,` })
    }`;
    m.add_impl(`impl $t for $m.ty {
        $(for f in t.methods {
            `fn $(f.sig) { (self.$("on_" + f.name).unwrap())($(f.args())) }`
        })
    }`);
    m
}
```

A language in a string, whose result type is computed. This is the case
that runs during body checking.

```proverb
macro fn sql(q: str, ..args: List<Expr>) -> Result<Expr, Error> {
    let plan = plan_query(read_schema()?, q)?;
    Ok(`{ struct Row { $(for c in plan.cols { `$(c.name): $(c.ty),` }) }
          db::run<Row>($q, [$(for a in args { `&$a,` })]) }`)
}
```

### What is not covered

- Rewriting the inside of a function body, such as turning `yield` into a
  state machine. `Expr` is opaque.
- Macros that take raw tokens, define macros or change syntax. An embedded
  language is a string.
- Changing a type's fields, or a function's signature under the same name.
- Reading files other than through a tracked, compiler-provided read; no
  network.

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

No rule for macros is written yet. The rules and their examples follow
once the decisions in [macro-choices](../../issues/macro-choices.md) are
made, and the RFC stays draft until they exist. The intended areas, not
yet rule identifiers:

- macro functions: what one may contain and call;
- macro values: the declaration, code and constant values and their
  operations;
- templates: placement by position, the two template rules, scoping;
- uses: attribute and call forms, argument parsing, subjects taken by
  mutable reference, options;
- obligations and returned errors;
- what is checked at a definition and what at a use;
- how a derive reaches a macro;
- data attributes on fields, variants, parameters, statics and functions.

Two existing rules lose a sentence in this pull request, at the owner's
direction: the derive rule no longer says a derive is not a macro, and
the built-in forms rule no longer ends "Proverb has no macros".

| Rule | Examples |
|---|---|
| `gen.derive` | `litmus-packages/macros/derive-list.accept.json` |
| `logic.forms` | `litmus/values-element/fact-about-old-version-kept.accept.prvb` |

Neither rule had an example. The one added for `gen.derive` is the
program in the specification's own text, and the one cited for
`logic.forms` is an existing decided example that uses three of the
forms. Neither has a rejected counterpart here, because the sentences
removed said what the language lacks, which no example tests.

The non-goals rule in chapter 1 no longer lists macros either. The
owner allowed that removal without an example: no example can test a
sentence about what the language lacks, so `cargo xtask pr-check` reports
that one rule as changed without an RFC row.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Generated implementations take part in trait resolution; their heads are known before bodies are checked. Needs generic parameter defaults and a value parameter of type `Trait` |
| Contracts, logic and proofs | A macro's `needs` is what its result takes from the caller's scope. A generated function carries a written contract. Proofs owed by a generated implementation are decision M2 |
| Ownership and permissions | Generated code is checked like written code. `Mode` exposes `&` and `&mut` on parameters and entries. A wrapper keeps the function's `needs` and `gives` |
| Erasure and runtime behavior | None at run time: a macro leaves only the code it generates |
| Modules, compilation and caching | A new stage before name resolution and one after type resolution. A package depends on the checked form of the macros it uses, not only on signatures |
| C interoperability | None proposed. Binding generators become possible as libraries |
| Diagnostics | Errors in templates go to the macro's author; errors at a use name the user's field or argument. `proverb expand` shows generated code |
| Trust model and Lean model | If generated instances are not checked by the core checker, the template checker joins what is trusted (decision M4). The Lean model is unaffected: macros are gone before core |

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
| Swift macros | Attached and freestanding roles; an attached macro declares the names it introduces | Works on syntax in a separate process; each expansion is type-checked. A return type here says what kind of thing is generated, not which names (M23) |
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

## Unresolved questions

The owner's queue is [macro-choices](../../issues/macro-choices.md),
M1 to M23. Each says what it blocks. The recommendations in short:

| | Question | Recommendation |
|---|---|---|
| M1 | Does the structural shape remain? | Both remain. **The owner agrees** |
| M2 | Proofs owed by generated implementations | Written in the template and checked at each use, until shown checkable once. The owner expects once to be possible; untested in the compiler |
| M3 | The compile-time evaluator | A marked subset of ordinary functions, shared with constants. **The owner agrees**; built for macros first ([macro-evaluator](../../issues/macro-evaluator.md)) |
| M4 | Core-checking generated instances | Always, in the first build; reconsidered once measured |
| M5 | Sharing one body in development builds | Later; specialize from the template first |
| M6 | Bare `Expr` results | Allowed from the start |
| M7 | Escaping bound variables | Reject at the definition, check again at run |
| M8 | Returned errors and no error primitive | As written above |
| M9 | Options as one struct | As written above |
| M10 | How a trait names its derive macro | Open; three options in the issue |
| M11 | The starting set of operations on values | `bind`, `sig`, `args`, `fn_type`, `require`, `require_fields`, `add_impl`, `typed` |
| M12 | The two template rules | As written above |
| M13 | Spellings | `macro fn`, backticks, `$( .. )`, `name!(..)`, `#[attr(..)]` |
| M14 | Collected items | Not in this RFC's rules; a separate design |
| M15 | How the definition check is done | In place, with `require` as an assumption; the representative as a cross-check in tests |
| M16 | Classes (`Copy`, `Logical`, `!Discard`) as macros | Open; a sketch in the issue |
| M17 | Macros and the package signature | A macro's checked form is in its package's signature; a macro used where it is defined is checked on demand, and a cycle is an error |
| M18 | How opaque a type is | Equality and size allowed when generating a body; no inspection when deciding names or signatures |
| M19 | What a use must still check | Stated as an obligation: reuse what the definition established, check the arguments and everything their interaction with the template can affect, expand otherwise |
| M20 | Names and bodies as two stages with different powers | The names stage sees declarations and attributes only; the body stage fills what it produced |
| M21 | Signatures as a complete, opaque value | Yes; wrappers and mocks restricted to what it can express |
| M22 | Identity carried by code values | Yes; `Unknown` means some hidden type; `bind` returns a structured value |
| M23 | A macro may state the pattern of names it generates | Optional, and a checked promise; a name index is designed separately |

Sequence, if accepted:

1. Rules and examples for this RFC; adversarial review; `proposed`.
2. The compile-time evaluator, built for macros and specified with
   constants in mind.
3. Build: templates and their in-place checker, the names stage,
   expression macros, then item macros.
4. When elaboration covers trait methods and model equality, repeat the
   `PartialEq` experiment in the compiler, first on written-out instances
   and then on a template.

Each step is verified against the spike's property: a macro the definition
check accepts never expands, at a use that meets its obligations, to code
the ordinary checker rejects.
