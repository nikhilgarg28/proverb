# RFC 0027: Defaults for generic parameters

- **Status:** proposed
- **Issue:** issues/generic-parameter-defaults.md
- **Supersedes:** none

## Summary

A generic parameter may declare the argument it takes where a use writes
none: a type parameter `A = System`, a const parameter `const N: usize =
4`, and a logical parameter `f: Frac = 1`. A default is part of the
declaration's signature. It fills missing trailing arguments in a type or
trait reference. At a call it is taken only by a parameter that nothing
the call writes fixes (RFC 0003's explicit parameters), after the calling
body's inference and before literal fallback; it never overrides a
written argument, an argument's type, or a permission passed with `#`.
Defaults are trailing, may mention earlier parameters only, are checked
against their own bounds at the declaration, and are allowed on structs,
enums, unions, type aliases, traits and functions, not on `impl` headers,
implementation members or associated types.

This answers questions 1 to 6 of
[generic-parameter-defaults](../../issues/generic-parameter-defaults.md)
and leaves one choice to the owner (D1, defaults for ordinary logical
parameters). It depends on RFC 0003 (accepted on PR #114), whose
`fn.contract.determined` already says what a default means for a
contract entry; this RFC says which parameters may declare one and how a
use takes it.

Accepting it authorizes the proposed rules of
[chapter 29](../../spec/29-proposed-generic-parameter-defaults.md) and the
revision of `types.param.const` given there. The owner asked for it to be
in the end-to-end subset (2026-12-09). Nothing has run; the parser today
accepts a type default and gives it no meaning, and rejects a value
default.

## Motivation

Two uses are known, both from RFC 0003:

```proverb
// A read of a wholly owned cell need not write its fraction.
fn cell_ref<T, f: Frac = 1>(p: Ptr<T>) -> &T needs(&PointsTo<T>(p.addr, f));
let x = *cell_ref(p);           // f is 1
let y = *cell_ref<_, 1/2>(q);   // written

// A collection generic in its allocator, written without one.
struct Vec<T, A: Alloc = System> { .. }
fn sum(xs: &Vec<u32>) -> u32;   // Vec<u32, System>
```

And a mode chosen by the caller with a usual value:

```proverb
fn double<A: Assurance = Proved>(x: u32) -> (r: u32) needs(&A::Token, ..);
double(x)                       // A is Proved
double<Asserted>(x)             // written, so the default is not used
```

## Design

### Where and what

A default follows the parameter, after `=`:

```proverb
struct Buf<T, const N: usize = 16> { items: [T; N] }
struct Pair<A, B = A> { a: A, b: B }
fn read<T, f: Frac = 1>(p: Ptr<T>) -> T needs(&PointsTo<T>(p.addr, f));
trait Hash<H: Hasher = Sip> { fn hash(&self, h: &mut H); }
```

- **Kinds (Q1).** Every kind of generic parameter: type, const and
  logical (`f: Frac`, `k: Lifetime`, `n: Nat`).
- **Declarations (Q2).** Structs, enums, unions, type aliases, traits and
  functions, including methods and trait members. Not:
  - an `impl` header's parameters, which are matched against the
    implemented type and never written by a user of the implementation,
    so a default would never be taken (Rust rejects them too). The types
    an `impl` header names are filled like any other: `impl<T> Vec<T>` is
    `impl<T> Vec<T, System>`, so its methods are for that allocator only,
    as in Rust;
  - the member functions of an implementation of a trait: they take the
    defaults the trait declares for that member and may not declare their
    own, so a call through a bound and a call on the type agree;
  - the parameters of an associated type, including generic associated
    types (`type Token<k>`).
- **What a default may be (Q5).** What a written argument for that
  parameter may be at that position: any type for a type parameter; a
  const expression under `types.param.const` for a const parameter. For a
  logical parameter of a struct, enum or union, a variable or named
  constant (`types.param.logical`); for one of a function or trait, what
  a written generic argument of that kind may be there, including a
  literal such as `1`, as RFC 0003 writes `read_one<1>`. Which expressions
  a written generic argument may be is
  [generic-argument-expressions](../../issues/generic-argument-expressions.md);
  a default follows whatever that decides. A default of a trait's
  parameter may be `Self` (`trait Add<Rhs = Self>`).
- **Order (Q4).** Every parameter of the list is in scope in a default,
  as in a bound (`gen.param.scope`), so that a name resolves the same way
  wherever it is written; a default that mentions a parameter at or after
  its own is then an error. `Pair<A, B = A>` is accepted and
  `Pair<A = B, B>` is rejected even if a global `B` exists. Defaults are
  trailing: once one parameter has a default, every later parameter of the
  same list has one. Arguments are written by position, so a parameter
  after a gap could not be written without the one before it.
- **Checked at the declaration.** A default is checked there against its
  own parameter's bounds or type, with the other parameters abstract under
  their bounds: `struct S<T: Copy = Vec<u8>>` and
  `struct S<T, U: Copy = T>` are rejected there. A `where` predicate that
  relates the default to other parameters is checked where the default is
  taken, with the origin note below.

### How a use takes it (Q3)

**In a type or a trait reference** (`Vec<u32>`, a bound `T: Hash`, `impl
Hash for X`), missing trailing arguments are filled from the defaults, in
order, each with the earlier arguments substituted. `Pair<u8>` is
`Pair<u8, u8>`; `T: Hash` is `T: Hash<Sip>`. Fewer arguments than the
parameters without defaults is an error, as today.

**At a call**, RFC 0003 sorts each generic parameter of the callee as
*determined* (it occurs in the type of an ordinary parameter, where it
can be read back) or *explicit* (it does not). That is a property of the
signature, not of the call.

- A **determined** parameter is fixed by the argument's type, together
  with a written argument if there is one, which must agree. Its default
  is never taken at a call. `id(5)` with `fn id<T = u8>(x: T) -> T` makes
  T the literal's type, which literal typing then decides (`i32` with no
  other use), exactly as without the default.
- An **explicit** parameter is fixed by a written argument and by entries
  passed with `#` that show it; where several do, they must agree, as RFC
  0003 says. Failing both:
  - if it is a type parameter that occurs in no `needs` or `gives` entry,
    the calling body's inference may fix it, from an expected type or a
    later use, as today;
  - otherwise, and if inference leaves it unfixed, it takes its default.

A parameter that would take a default and has none is an error, as
today. So a default never overrides anything: it only turns what would be
an error into the choice the declaration made. An explicit parameter that
occurs in an entry is never fixed by an expected type: RFC 0003 says the
type of an entry comes only from what the call writes, and a default is
part of the signature, so this holds with defaults too.

**When a default is taken.** Inference is local to a body. Once the body's
inference is complete, every explicit parameter left unfixed takes its
default, *before* literal fallback (`types.primitive`); "unfixed" includes
a parameter that inference only related to an unsuffixed literal. The body
is then checked with the defaults filled. If two parameters that were
unified with each other have different defaults, that is an error that
names both; the program writes one. A method call or field access on a
value whose type is still unknown when it is checked is an error as
today: the default is not taken early to find the method.

```proverb
fn id<T = u8>(x: T) -> T { x }
let a = id(5u32);               // determined: u32
let b = id(300);                // determined: the literal's type, i32;
                                // the default u8 is not consulted
fn make<T = u8>() -> Vec<T>;
let v = make();                 // explicit, nothing fixes it: Vec<u8>
let w: Vec<u16> = make();       // explicit, no entry mentions T,
                                // inference fixes it: Vec<u16>
let mut z = make(); z.push(1);  // T related only to a literal: u8, then
                                // the literal is a u8
fn mk<M: Mode = Fast>() -> Tag<M> gives(@(M::ready()));
let t: Tag<Slow> = mk();        // M is in an entry: not fixed by the
                                // expected type; Fast, then a mismatch
```

This is where Proverb differs from Rust. Rust uses a default in types
only and never as a fallback for inference: a fallback that runs while
inference is still choosing can change which program is inferred, which
is why its `default_type_parameter_fallback` was never stabilized. Here a
default is taken at one point per body, after inference and before
literal fallback, only for parameters that would otherwise be an error,
and a conflict is an error rather than an order.

### Diagnostics (Q6)

An argument taken from a default is shown with its origin wherever a
diagnostic prints the instantiated signature or type: `Vec<u32, System>`
followed by "`System` from the default of `A`". A mismatch involving a
defaulted argument adds a note pointing at the default. An error inside a
default is reported once, at its declaration.

### Ordinary logical parameters (D1, the owner's choice)

RFC 0003 lets a function take a logical value as an ordinary parameter,
which is erased like a generic one. The issue widened the work to a
default for such a parameter, `fn read<T>(p: Ptr<T>, f: Frac = 1)`.

- **(a) Allowed for logical (erased) ordinary parameters only, trailing.**
  The call `read(p)` writes nothing for `f`. Costs nothing at run time.
  It is the start of default arguments, which Rust does not have; it is
  limited to erased ones, so no argument expression is evaluated that the
  call did not write.
- **(b) Not allowed.** A function wanting a defaulted fraction declares
  it generic (`fn read<T, f: Frac = 1>`), as the motivation does.

Recommended: **(b)**. The generic form already gives the default, the
two ways would otherwise be two spellings of one thing, and default
arguments are a larger question than this RFC. The case
`litmus-packages/gen-default/ordinary-logical-parameter.open.json` waits
on D1.

### Where it lands in the compiler

- Parser: a default after a const parameter's type and after a logical
  parameter's type (`f: Frac = 1`), parsed as a generic argument of that
  kind; today only a type default parses.
- Resolution: a default resolves with the whole parameter list in scope;
  a reference to its own or a later parameter is an error.
- Type checking: fill missing trailing arguments in types and trait
  references; the call rule above, with defaults taken after a body's
  inference and before literal fallback; check each default against its
  own bounds at the declaration; reject defaults on `impl` headers,
  implementation members and associated types, gaps and forward
  references.
- Elaboration and the core: none. Defaults are filled before
  elaboration, so the core sees every argument written.
- Diagnostics: the origin note.

## Rules

| Rule | Examples |
|---|---|
| `gen.param.default` | `litmus-packages/gen-default/type-default-filled.accept.json`, `litmus-packages/gen-default/const-default.accept.json`, `litmus-packages/gen-default/default-on-impl.reject.json`, `litmus-packages/gen-default/impl-member-default.reject.json` |
| `gen.param.default.order` | `litmus-packages/gen-default/earlier-parameter.accept.json`, `litmus-packages/gen-default/later-parameter.reject.json`, `litmus-packages/gen-default/default-gap.reject.json`, `litmus-packages/gen-default/function-forward-default.reject.json` |
| `gen.param.default.check` | `litmus-packages/gen-default/type-default-filled.accept.json`, `litmus-packages/gen-default/default-violates-bound.reject.json`, `litmus-packages/gen-default/default-abstract-parameter.reject.json`, `litmus-packages/gen-default/const-default-out-of-range.reject.json` |
| `gen.param.default.type` | `litmus-packages/gen-default/type-default-filled.accept.json`, `litmus-packages/gen-default/bound-filled.accept.json`, `litmus-packages/gen-default/type-default-mismatch.reject.json`, `litmus-packages/gen-default/too-few-arguments.reject.json` |
| `gen.param.default.call` | `litmus-packages/gen-default/call-takes-default.accept.json`, `litmus-packages/gen-default/determined-not-default.accept.json`, `litmus-packages/gen-default/inference-before-default.accept.json`, `litmus-packages/gen-default/logical-default-in-contract.accept.json`, `litmus-packages/gen-default/logical-default-fails-contract.reject.json`, `litmus-packages/gen-default/written-overrides.reject.json`, `litmus-packages/gen-default/expected-type-not-for-entry.reject.json`, `litmus-packages/gen-default/conflicting-defaults.reject.json`, `litmus-packages/gen-default/ordinary-logical-parameter.open.json` |
| `types.param.const` | `litmus-packages/gen-default/const-default.accept.json`, `litmus-packages/gen-default/const-default-out-of-range.reject.json` |
| `gen.param.scope` | `litmus-packages/gen-default/earlier-parameter.accept.json`, `litmus-packages/gen-default/later-parameter.reject.json` |

`gen.param.scope` and `types.param.const` are revised as chapter 29 gives. The open case waits on D1.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | A type or trait reference may be written with fewer arguments; the default is part of the declaration's signature, so changing it changes the signature |
| Contracts, logic and proofs | A defaulted logical argument enters `needs`/`gives` as a written one would (RFC 0003). Proof obligations at a call are over the filled arguments |
| Ownership and permissions | A default never selects a permission from scope; `#` still overrides it |
| Erasure and runtime behavior | None: defaults are filled before elaboration |
| Modules, compilation and caching | A default is resolved in its declaration's module; a change to it changes the signature hash |
| C interoperability | None |
| Diagnostics | Origin note for defaulted arguments; errors for forward references, gaps, defaults on `impl` headers and defaults that fail their bound |
| Trust model and Lean model | None; the core and the Lean model see filled arguments |

## Alternatives

**Rust's rule: defaults in types only, never at calls.** Spares the
fallback step, but the fraction and allocator uses are calls.

**Defaults as an inference fallback during inference** (Rust's unstable
fallback). Order-dependent; rejected above in favour of filling after
inference.

**Defaults for determined parameters at calls**, taken when the argument
is an unsuffixed literal. Then `id(5)` would be `u8` and an added literal
elsewhere could change a type. A determined parameter follows its
argument, as RFC 0003 has it.

**Defaults anywhere in a function's list**, since determined parameters
are never written. `fn read<f: Frac = 1, T>` would be harmless, but a
written argument list is positional, and one rule for all lists is
simpler to read.

**Allowing gaps, with `_` to skip** (`Vec<_, Arena>`). `_` already means
"infer"; a default after a gap would make `_` mean two things. Trailing
only is simpler and matches Rust.

**Defaults on `impl` headers.** Never taken, as argued above.

## Prior art

- Rust allows defaults for type and const parameters of types, type
  aliases and traits (const defaults since 1.59), requires them trailing,
  rejects them on impls, warns against them on functions through the
  deny-by-default future-incompatibility lint
  `invalid_type_param_default`, and does not use them as an inference
  fallback.
- C++ allows default template arguments on class and function templates;
  a function template's default is used when deduction does not determine
  the parameter, as an explicit parameter's default is here. C++ never
  deduces from an expected return type, so it has nothing like the
  inference step above.
- Swift and Kotlin have no generic defaults; Kotlin has default
  arguments for ordinary parameters, the question D1 leaves to the owner.

## Unresolved questions

**D1.** Defaults for ordinary logical parameters: (a) allowed, trailing,
erased only; (b) not allowed. Recommended (b). Blocks only the open case.

Implementation, after acceptance, as one vertical slice: parser, then
resolution, then type checking with the fill and fallback, then
diagnostics; each package case of this RFC becomes a driver test.
