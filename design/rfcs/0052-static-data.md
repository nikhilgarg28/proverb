# RFC 0052: Static data: `Static<T>`, `Literal` and `Structural`

- **Status:** accepted
- **Issue:** issues/static-data.md
- **Supersedes:** none

## Summary

Give the language one vocabulary for data that is in the compiled
program.

- `Literal` is the class of types whose values can be written out in full
  when the program is compiled. The type of a `static` and of a `const`
  must have it.
- `Structural` is the trait of types whose equality is the equality of
  their parts, all the way down.
- `Static<T>` is a `Copy` handle to a `T` that is in the compiled
  program. It is how a field, a collection or a constant holds text or a
  table without owning memory. It replaces `StaticStr`, and it is the
  answer to "what do I write instead of `&str` in a field".

Accepting this RFC authorizes the two classes, the type, and the
revisions to existing rules listed under Rules. It renames two existing
names: the proposition `Static(a, v)` becomes `StaticAt<T>(a, v)`, and
the string-literal trait `Literal` becomes `FromStatic`. It widens one
trusted fact: the fact that literal bytes live for the whole run becomes
a fact about a value of any `Literal` type, and the row
`trusted.static-fact` of `design/TRUST.md` is revised to say so.

This is a specification only. Nothing here is implemented, no example has
been run, and the Lean model has no part of it. The examples are checked
for syntax by `cargo xtask check` and for nothing else.

The macros RFC (0016) will use this vocabulary: a macro parameter that is
not code, a macro's options and an attribute's value will be required to
be `Literal + Structural`. That requirement is stated there, not here.

## Motivation

Three places in the language need the same idea and each has its own
words for it today.

```
const BLOCK: usize = 4096;                      // const.item: "T is plain data"
static SQUARES: [u32; 4] = [0, 1, 4, 9];        // static.class: "T implements Discard"
let message: StaticStr = "out of range";        // text.lit.trait: a library type for text only
```

"Plain data" is a list in a rule and cannot be written as a bound.
`Discard` is too weak for a static: a `Vec` is `Discard` and cannot be a
static. `StaticStr` covers text and nothing else, so a field that holds a
table of integers of the compiled program has no type.

A fourth place is about to need it. A macro receives values when the
program is compiled, an attribute carries one, and const generics will
later be indexed by one. All three need to know that the value can be
held by the compiler, and that two such values can be compared by the
compiler with the same answer `==` would give. Without a word for each
property, each feature would write its own list.

RFC 0018 also shows the gap. It declares `struct Lang { item: &str }`.
`&` is a mode, not a type (`values.modes.syntax`), so that field has no
type the language can give it. With this RFC it is `item: Static<str>`.

## Design

### The two classes

```
#[derive(Model, PartialEq, Eq, Literal, Structural)]
#[model(derive(PartialEquiv, Equiv))]
enum Level { Off, On(u8) }

#[derive(Literal)]
struct Version { major: u32, minor: u32, name: Static<str> }

static CURRENT: Version = Version { major: 1, minor: 4, name: "birch" };
const QUIET: Level = Level::Off;
```

`Literal` says the compiler can write a value of the type out, byte for
byte. Integers, `bool`, `char`, floats and `()` have it; so do tuples and
arrays of such types, `str`, `[T]` for such a `T`, and `Static<T>`. A
struct or enum has it only by saying so with `#[derive(Literal)]`, and
only if every field's type has it, the type is not `!Discard`, and it has
no `Drop`. A `Vec`, a `Box`, a `Ptr`, a permission, a proof, a logical
type, a function pointer and a closure do not have it.

It is declared, not inferred, for the reason `Copy` is: adding a pointer
field to a public struct would otherwise silently stop every static of
that type in other packages from compiling, with nothing in the struct's
declaration to say a promise was made.

`Structural` says that three things coincide for the type: `==` when
the program runs, `==` of the models, and `===` of the snapshots (the
owner's definition, 2026-12-10). `PartialEq` already ties the first two
together. `Structural` is a trait over `Eq` with one law for the third:

```
trait Structural: Eq {
    logic fn identical(a: Snap<Self>, b: Snap<Self>, h: @(Self::model(a) == Self::model(b)))
        -> @(a === b);
}
```

That is exactly what a compiler needs in order to compare two values it
holds part by part and get the answer `==` would give. The law is proved
once per implementation and costs nothing where the type is used.

`#[derive(Structural)]` writes the proof from the fields' laws for the
common case: the structural model with derived relations, every field
`Structural`, and an `Eq` that may be derived or written by hand. The
first draft made that case the definition; the review and the owner's
questions showed it was only a sufficient condition. A type outside it
proves the law itself:

```
#[derive(PartialEq, Eq)]
struct Meters { v: u32 }
impl Model for Meters { type M = Nat; logic fn model(s: Snap<Meters>) -> Nat { u32::model(s.v) } }
impl Structural for Meters { logic fn identical(a, b, h) -> @(a === b) { .. } }      // provable: the model is faithful
```

A model that leaves a field out cannot prove it, and neither can a
float (`0.0 == -0.0` with different snapshots); function pointers and
closures have no `Eq`. Integers, `bool`, `char`, `()`, tuples of 1 to
12 components (RFC 0064), arrays, `str` and `[T]` of such types
implement it in `std`, and `Static<T>`
does when `T` does.

The derive list is long: `Model, PartialEq, Eq, Structural` and the
`model` attribute. `#[derive(Structural)]` implies none of the others
(owner, 2026-12-10): each is written out, and a missing one is an error
that names what to add.

For a generic type `Literal` is decided per instantiation, as `Discard`
is: `Maybe<u16>` is `Literal` and `Maybe<Ptr<u8>>` is not, and no bound
is written on the parameter. A derived `Structural` is an ordinary
implementation bounded by `Structural` on the parameters its fields use.

The two are independent. `f64` is `Literal` and not `Structural`. A
struct of two `u32` fields that derives only `Structural` is not
`Literal`. A feature that needs both writes `Literal + Structural`.

`Literal` is a class in the sense of `types.class.derive.compiler`: the
compiler derives it by checking the fields and no implementation is
written. `Structural` is an ordinary trait with a law. Each may be used
as a bound.

```
fn same<T: Literal + Structural>(a: &T, b: &T) -> bool { a == b }
```

### `Static<T>`

```
#[derive(Copy, Literal)]
struct Field { name: Static<str>, offset: u32 }

static PRIMES: [u32; 4] = [2, 3, 5, 7];

fn demo() -> usize {
    let a: Static<str> = "out of range";        // a string literal
    let b: Static<[u32]> = PRIMES;              // the name of a static
    let c: Static<(u8, bool)> = (1, true);      // any constant expression
    a.len() + b.get().len()
}

fn name_of(f: Field) -> &str { f.name.get() }   // the place outlives `f`
```

A `Static<T>` is a handle to one `T` that is in the compiled program. `T`
must be `Literal`, and may be `str` or `[U]`. The handle is `Copy`; it is
an address, with a length for `str` and `[U]`. It is itself `Literal`, so
it can sit inside a static or a constant, and `Structural` when `T` is.

It is formed only where the expected type is `Static<T>`, from a constant
expression of type `T` or from the name of a static of type `T`. An array
constant expression or an array static also forms a `Static<[U]>`. A
value computed while the program runs never becomes one, and neither
does the name of a `static mut`, so a `Static<T>` is a proof by
construction that the data is never written and never freed.

The expected type reaches the same positions it reaches for a string
literal today: a `let`, constant or static with a written type, a field
or element of a literal, a call argument, a returned value, and the tail
of a block or arm. A handle may therefore sit inside a constant
expression, which is how a static holds a table of names:

```
static NAMES: [Static<str>; 2] = ["north", "south"];
```

The rule fires only when `T` is known before the expression is looked
at. In `fn first<T: Literal>(x: Static<T>)`, `first(PRIMES)` is an error,
which keeps one reading where two were possible (`T = [u32; 4]` or
`T = [u32]`), and `first(c)` passes `c`. `first(b)` with
`b: Static<[u32]>` is also an error (P0263): a type parameter stands for
`str` or `[U]` only in `Static`'s own declaration and implementations, so
no generic body ever holds an unsized value. Code generic over handles to
text writes `Static<str>`. A written marker that lets other parameters
take unsized types (Rust's `?Sized`) is left to its own RFC, if a real
case needs it. A
constant expression that depends on a type or constant parameter of the
enclosing function forms no handle. A static's initializer cannot name
the static itself, so no cyclic data is built.

The model of a handle is the model of what was written, so the logic
knows the length and the contents of a `Static<[u32]>` formed from
`PRIMES`.

It is read with no permission. `get` yields the place, and because the
data lives for the whole run the place does not borrow the handle: a
function may take a `Static<str>` by value and return `&str`. It
implements `Deref`, so `a.len()` works.

Equality, ordering and hashing compare the values referred to, not the
addresses. The snapshot of a handle is the snapshot of the value it
refers to, with no address in it. That is sound for the reason a `Vec`
cannot do the same: a `Vec` holds a permission stated about its buffer's
address, and growing and freeing reason about it, so the address must be
in its snapshot; a `Static<T>` holds no permission and nothing writes or
frees its data, so no rule ever needs the address. This is the one
exception to the rule that a snapshot keeps every field
(`types.logical.snapshot`), so the handle is not a struct in Core: it is
a Core type of its own, `static T`, as `Ptr<T>` is `Ptr T`, whose run-time
value is the address (and length) and whose snapshot type is `Snap T`.
The address is never in a snapshot because Core has nowhere to put it.
Two consequences: the compiler may keep data with the same
representation once, and `Static<T>` is `Structural` whenever `T` is,
which is what lets an attribute or a macro option hold text.

`as_ptr` gives the address of text or a slice, with the `StaticAt` fact.
For an empty text or slice it still gives a non-null address aligned for
the element type, with the fact over the empty sequence, so nothing is
read through it and C gets a valid pointer with a length of zero, as Rust
does. It is there
because the accepted strings design needs it: `CStr` is built from a
literal with no copy and hands C a pointer (`design/strings.md`), and
today's `from_static` receives the address for that reason. Two handles
that are `==` may or may not give the same address, which is the wording
S9 reserved for this operation. The first draft left the operation out;
the review found that this would have taken the address away from
`CStr`.

The model of a `Static<T>` is the model of the `T`. `get`'s contract says
so: `gives(@(r === model!(self)))`.

### What `&` is, restated

Nothing changes here; the RFC leans on it. `&T` and `&mut T` are modes.
A mode lends a place for the length of a call or a block. It is not a
type: it is not the type of a field, a local or a type argument
(`values.modes.syntax`, `values.second-class`). That is why `xs: &[u32]`
is a fine parameter although `[u32]` is unsized: the caller lends the
place where the slice is, and no value of type `[u32]` moves. A reference
that is stored is one of two library types: `Static<T>` when the data is
in the compiled program, `Ref<k, T>` when it is borrowed for a lifetime
`k`.

### The two renames

The names `Static` and `Literal` are both taken today, in chapter 15, by
narrower things.

`text.static` has the proposition `Static(a, v)`: the bytes `v` are at
address `a`, never written, never freed. It becomes `StaticAt<T>(a, v)`:
a value of type `T` with model `v` is at address `a`, never written,
never freed. The compiler creates it for literals, for constant
expressions it places for a `Static<T>`, and for `static` items. The
trusted `static_bytes` is `Static<[u8]>::get`. User code seldom names the
proposition; it holds a `Static<T>`.

`text.lit.trait` has the trait `Literal`, with `from_static(p, n)` taking
an address, a length and three facts. It becomes `FromStatic`, and the
method takes the handle, which carries all of that:

```
trait FromStatic {
    fn from_static(s: Static<str>) -> Self;
}
```

A string literal still stands where a type that implements it is
expected. An implementation that needs the address calls `s.as_ptr()`.
`StaticStr` goes away; it was `Static<str>` for one type. One accepted
rule names it: `builtin.assert` types an assertion's message as
`std::text::StaticStr`, and two decided programs in
`litmus-packages/code-organization` import that name. The rule's wording
becomes `Static<str>`, and the two programs are edited, with unchanged
outcomes, by the build that removes `StaticStr`.

### Statics and constants

`static.class` required `Discard`. It now requires `Literal`, which
implies `Discard` and the absence of `Drop`, so the reasons it gave still
hold: a static holds no permission and no linear value, and nothing is
lost by never dropping it. `static mut` keeps today's requirement,
`Discard`: its storage is written while the program runs, no handle to
it is ever formed, and `static mut HEAD: Option<Ptr<Node>> = None;` is
the ordinary way to write a global list head.

`const.item`'s "plain data" becomes "sized and `Literal`". This widens it
in one way, to `Static<T>`, so `const NAME: Static<str> = "proverb";` is a
constant. It narrows it in one way: a struct or enum used as the type of
a constant or a static must declare `#[derive(Literal)]`.

## Rules

| Rule | Examples |
|---|---|
| `types.class.literal` | `litmus/types-class/literal-struct.accept.prvb`, `litmus/types-class/literal-generic.accept.prvb`, `litmus/types-class/literal-generic-argument.reject.prvb`, `litmus/types-class/literal-pointer-field.reject.prvb`, `litmus/types-class/literal-with-drop.reject.prvb` |
| `types.class.structural` | `litmus/types-class/structural-enum.accept.prvb`, `litmus/types-class/structural-written-eq.accept.prvb`, `litmus/types-class/structural-written-model.reject.prvb`, `litmus/types-class/structural-bound-float.reject.prvb` |
| `types.static` | `litmus/types-static/static-field.accept.prvb`, `litmus/types-static/static-equal-by-contents.accept.prvb`, `litmus/types-static/static-of-pointer.reject.prvb`, `litmus/types-static/unsized-type-argument.reject.prvb` |
| `types.static.form` | `litmus/types-static/form-literals.accept.prvb`, `litmus/types-static/form-static-item.accept.prvb`, `litmus/types-static/form-nested.accept.prvb`, `litmus/types-static/form-runtime-value.reject.prvb`, `litmus/types-static/form-local-array.reject.prvb`, `litmus/types-static/form-static-mut.reject.prvb`, `litmus/types-static/form-generic-unknown.reject.prvb` |
| `types.static.read` | `litmus/types-static/read-outlives-handle.accept.prvb`, `litmus/types-static/read-through-dot.accept.prvb`, `litmus/types-static/address-for-c.accept.prvb`, `litmus/types-static/text-address-for-c.accept.prvb`, `litmus/types-static/empty-text-address.accept.prvb`, `litmus/types-static/read-not-written.reject.prvb` |
| `static.class` | `litmus/static-class/static-literal-struct.accept.prvb`, `litmus/static-class/static-mut-pointer.accept.prvb`, `litmus/static-class/static-not-literal.reject.prvb` |
| `const.item` | `litmus/const-item/const-static-text.accept.prvb`, `litmus/const-item/const-not-literal.reject.prvb` |
| `text.static` | `litmus/text-lit/read-without-permission.accept.prvb` |
| `text.lit.trait` | `litmus/text-lit/from-static.accept.prvb`, `litmus/text-lit/literal-without-from-static.reject.prvb` |
| `values.modes.syntax` | `litmus/types-static/reference-field.reject.prvb` |

The new rules are in
[chapter 52](../../spec/52-proposed-static-data.md), which ends with the
table of revisions to existing rules. The texts of the existing rules are
not edited in this PR.

`text.static` has no rejected example. Its revision renames a proposition
that only the compiler creates; the line it draws, that data which is not
in the compiled program never gets a handle, is tested by the rejected
examples of `types.static.form`. The chapter's table also revises
`const.expr`, `const.use`, `builtin.assert`, `text.str`, `types.slice`,
`types.class.derive.compiler`, `mod.prelude`, `mod.std.builtin`,
`fn.accessor.origin`, `core.check.accessor-def`, `core.ctx.unsized`,
`core.dyn.static`, `core.syntax.types`, `types.logical.snapshot`,
`types.param.type` and `trust.base`. Each changes in wording to admit
`Static`, and the examples of `types.static`, `types.static.form` and
`types.static.read` are the programs that wording admits; they have no
rows of their own above for that reason.

A float cannot be tested inside a struct that declares `Structural`,
because deriving `Eq` over a float field is rejected first; the float
case is tested through a bound. `values.modes.syntax` is unchanged; its
example records that `&str` in a field stays an error.

The existing example `litmus/static-class/static-linear.reject.prvb`
keeps its outcome and its code: a `!Discard` type is not `Literal`, and
`static.class` as revised says that case is reported as P0227. No decided
example in `litmus/` or `litmus-packages/` has a constant or a static
whose type is a struct or enum without the derive. Two decided programs
change their source and keep their outcome, because they import
`std::text::StaticStr` (see The two renames); this PR does not edit
them.

Accepted design records that mention the old names and are not edited
here: `design/strings.md` (S4 and S7: `StaticStr`, the `Static` fact,
`CStr`), `design/standard-library.md`, `design/owning-closures.md`, and
the comment at the top of `std/text/text.prvb`.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | One class, `Literal`, beside `Copy`, `Discard` and `Logical`, derived by the compiler, and one trait with a law, `Structural`; both usable as bounds. One type, `Static<T>`, declared in `std::mem` and known to the compiler for its formation rule. `Option` and `Result` in `std` declare `Literal` and implement `Structural`; their `PartialEq` is written by hand today, which `Structural` allows. `std` on main still lacks `String` and `StaticStr`; `StaticStr` is not written. A `Static<T>` implements `Deref`, so `self: Static<Self>` is a receiver under `fn.method.receiver` |
| Contracts, logic and proofs | The model of a `Static<T>` is the model of its `T`, so facts about a literal follow by evaluation as they do today (`text.lit.str`). `StaticAt<T>` is a proposition and may be duplicated; user code obtains it from `as_ptr`. `Structural` gives a law the logic can use: two snapshots whose models are equal (`Self::model(a) == Self::model(b)`) are the same snapshot (`a === b`) |
| Ownership and permissions | A `Static<T>` holds no permission and needs none to read. It cannot hold a permission or a linear value, because `Literal` excludes them |
| Erasure and runtime behavior | A handle is one word, or two for `str` and `[U]`. Data formed from constant expressions goes in the read-only data of the compiled program. Data with the same representation may be merged. Comparing two handles reads the data |
| Modules, compilation and caching | Each class is checked once at the type's declaration, from the classes of its fields; an instantiation looks its arguments up. Nothing is evaluated beyond `const.eval`. A static's handle depends only on the static's declaration, so it needs nothing from another body |
| C interoperability | `as_ptr` gives the address of static data with the fact that it is never written or freed, which is what `CStr` and a table passed to C need. `c"..."` is unchanged |
| Diagnostics | Four planned codes: P0260 (a `Literal` type with a part that cannot be written out), P0261 (a `Structural` type whose equality is not that of its parts), P0262 (a constant or static whose type is not `Literal`), P0263 (`str` or `[U]` given for a type parameter outside `Static`'s own items). The numbers leave a gap after main's P0238 because open build branches use up to P0250. Existing codes cover the rest: P0225 for a bound (its page speaks of a call; a bound that fails in a field's type, as in `Static<Ptr<u8>>`, may need its own code when built), P0200 for a value where a `Static<T>` is expected, P0217 for `&` in a type, P0228 for a write |
| Trust model and Lean model | One trusted fact widens. Today `trusted.static-fact` assumes that literal bytes live for the whole run, and one trusted function, `static_bytes`, reads `[u8]` with it. After this RFC the fact is about a value of any `Literal` type at its address, in the layout the compiler gives that type, and the trusted `Static<T>::get` is generic over `T`, and the trusted `as_ptr` is defined for `Static<str>` and `Static<[U]>`. The compiler is trusted to place each value so that the place read has the model stated, including valid text for `str`. No new kind of trusted item is added, and reading a static with no permission is already `static.read`. Core gains one type form, `static T` (`core.syntax.types`): its run-time value is an address (and a length), its snapshot type is `Snap T`, and the placed constants are blocks present at the start of a run (`core.dyn.static`). The Lean model has neither classes nor `Static<T>` yet; a build adds them, and the type `static T`, to the model first |
| RFC 0018 (language items), not on main | Its `struct Lang { item: &str }` becomes `item: Static<str>`, and its rule that an attribute's value is a constant becomes "a constant of a `Literal + Structural` type". The edit to that RFC's files is made after its PR lands |
| RFC 0016 (macros), not on main | Will require `Literal + Structural` of non-code parameters, options and attribute values. The value kind it called `Literal` is this class |
| RFC 0012 (trait values), not on main | Its `Prebuilt` is a different property (the set of types behind a trait value is closed) and keeps its own word |

## Alternatives

- **Keep the three lists.** No new names. Each of `const.item`,
  `static.class` and the macro rules keeps its own list, they drift, and
  none can be written as a bound.
- **`Static` as the trait and another name for the type.** Considered
  with the owner. The type is written far more often than the bound, in
  every field that holds text, so it gets the short word.
- **`Const` or `Constant` as the trait.** Rejected by the owner.
- **A reference with a lifetime that never ends**, `Ref<forever, T>`. The
  lifetimes library gives every lifetime a linear `Alive(k)` that ends;
  one that never ends is a different object with different rules, and
  `Ref` would then need a permission to read where `Static<T>` needs
  none.
- **Make `str` and `[T]` sized**, as a header with a pointer and a
  length. Then `str` is a reference type whose data may or may not be
  static, and ownership of that data has to be said some other way. The
  mode already says it for borrowed data and `Static<T>` for static data.
- **Infer `Literal` from the fields**, as `Discard` is. Shorter, but a
  private field then changes what other packages may do with the type,
  with nothing written at the declaration.
- **`Structural` as a supertrait of `Literal`.** Floats are the
  counterexample: they belong in statics and constants.
- **Form a `Static<T>` with a method**, `PRIMES.as_static()`, and keep the
  expected-type rule only for string literals. Two mechanisms, and no way
  to form a handle to an unnamed table.

## Prior art

- Rust has `&'static T` and no bound for "can be a constant". Its
  [structural match](https://rust-lang.github.io/rfcs/1445-restrict-constants-in-patterns.html)
  rule for constants in patterns, and the unstable
  [`ConstParamTy_`](https://doc.rust-lang.org/nightly/std/marker/trait.ConstParamTy_.html)
  trait for const generic arguments (`StructuralPartialEq + Eq`), are the
  same idea as `Structural`: the compiler may compare two values itself
  only when the type's equality is derived, field by field. This RFC
  states it once, as a class a user writes.
- C++20 calls the same requirement a
  [structural type](https://en.cppreference.com/w/cpp/language/template_parameters)
  for non-type template parameters, and excludes floats' special values
  differently (it compares bits).
- Zig's `comptime` values and D's enum constants have no such bound;
  whether a value can be a compile-time one is found when it is used.

## Unresolved questions

The choices S1 to S9 are in [the decision issue](../../issues/static-data.md).
On 2026-12-10 the owner agreed to each recommendation, and the RFC is
written to them.
S7 (logical types as `Literal`) and the question of function pointers
(S4) are left open on purpose and block nothing here.

A fresh-session adversarial review on 2026-12-10 led to further
choices, S10 to S14 in the issue. The owner went through each on the
same day: `as_ptr` gives the address (S10); `static mut` keeps `Discard`
(S11); `Structural` is a trait over `Eq` with a law, the owner's own
definition (S12); a handle is formed only when `T` is known beforehand
and never from a `static mut` (S13); `#[derive(Structural)]` implies no
other derive (S14). A struct with a proof or logical field cannot be
`Literal`, so a refined type cannot yet be a constant; that goes with
S7.

The owner accepted this RFC on 2026-12-10 with S1 to S14 as recorded in
the issue. S7 and the function-pointer half of S4 stay open and are not
settled by the acceptance.

Not in this RFC: operations on handles beyond `get` and comparison, such
as a part of a `Static<str>` as a `Static<str>` or an array handle as a
slice handle after it is formed. They are library functions over the same
type and can be added without a language change.

Implementation sequence: (1) the two classes in the Lean
type model and the type checker, with the derive checks; (2) `Static<T>`
in `std::mem` with the formation rule in the type checker and its typed
tree node, elaborated to an address constant with the `StaticAt` fact;
(3) the revisions to chapters 3 and 15, and `FromStatic`; (4) erasure and
the three backends place the data. Each step is checked against the Lean
model by the existing differential runs, and the examples above become
its tests. No example here has been run.

The review's findings and what was done about each are in the issue's
log. The reviewer ran `cargo xtask check` and nothing else: no example
here has been run by any stage of the compiler, so each "accept" is a
reading of the rules.
