# RFC 0027: Defaults for generic parameters

- **Status:** draft
- **Issue:** issues/generic-parameter-defaults.md
- **Supersedes:** none

## Summary

A generic parameter may declare the argument it takes where a use writes
none: a type parameter `A = System`, a const parameter `const N: usize =
4`, and a logical parameter `f: Frac = 1`. A default is part of the
declaration's signature. It is used only where nothing else fixes the
parameter: a written argument wins, then an argument that determines it,
then a permission passed with `#`, then the default. Defaults are
trailing, may mention earlier parameters only, are checked once against
the parameter's bound or type, and are allowed on structs, enums, traits,
type aliases and functions, not on `impl` headers.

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
  functions, including methods and trait members. Not an `impl` header's
  parameters: they are matched against the implemented type, never
  written by a user of the implementation, so a default would never be
  taken. Rust rejects them there too.
- **What a default may be (Q5).** Exactly what a written argument for
  that parameter may be, at that position: any type for a type
  parameter; a const expression under `types.param.const` for a const
  parameter; for a logical parameter, what a written generic argument of
  that kind may be (a variable, a named constant, or a literal such as
  `1`, as RFC 0003 writes `read_one<1>`). Which expressions a written
  generic argument may be is
  [generic-argument-expressions](../../issues/generic-argument-expressions.md);
  a default follows whatever that decides.
- **Order (Q4).** A default may mention the parameters before it and
  global names, and nothing after it: `Pair<A, B = A>` is accepted and
  `Pair<A = B, B>` is not. Defaults are trailing: once one parameter has a
  default, every later parameter of the same list has one. Generic
  arguments are positional, so a gap could not be skipped.
- **Checked once.** A default is checked at its declaration against the
  parameter's bounds or type, with the earlier parameters abstract under
  their bounds: `struct S<T: Copy = Vec<u8>>` is rejected there, not at
  each use.

### How a use takes it (Q3)

**In a type** (`Vec<u32>`), missing trailing arguments are filled from
the defaults, in order, each with the earlier arguments substituted.
`Pair<u8>` is `Pair<u8, u8>`. A type written with fewer arguments than its
parameters without defaults is an error, as today.

**At a call**, each generic parameter is fixed by the first of these that
applies:

1. a written generic argument;
2. the type of an ordinary argument that determines it
   (`fn.contract.determined`);
3. an entry passed with `#` whose type shows it (RFC 0003);
4. local type inference of the calling body, for type parameters;
5. its default.

A parameter that 1 to 4 leave unfixed, and that has no default, is an
error, as today. So a default never overrides anything: it only turns
what would be an error into a choice the declaration made. Where 1, 2 and
3 fix the parameter several times, their agreement is checked as RFC
0003 says.

Step 4 is how Proverb differs from Rust. Rust uses a default in types
only, and never as a fallback for inference, because a fallback that
runs while inference is still choosing can change which program is
inferred; that is why Rust's `default_type_parameter_fallback` was never
stabilized. Here the default is taken only after the body's inference
has finished, for parameters it left unknown, and the body is then
checked with them filled. Inference is local to one body
(`mod.declaration.complete`), so "finished" is one point per body.
Integer and float literal fallback (`types.primitive`) runs after it:

```proverb
fn id<T = u8>(x: T) -> T { x }
let a = id(5u32);               // T is u32: determined by the argument
let b = id(5);                  // T is the literal's type, decided by the
                                // literal's uses; none, so i32 (the default
                                // of T is not consulted: T is determined)
fn make<T = u8>() -> Vec<T>;
let v = make();                 // nothing fixes T: u8
let w: Vec<u16> = make();       // inference fixes T: u16
```

### Diagnostics (Q6)

An argument taken from a default is shown with its origin wherever a
diagnostic prints the instantiated signature or type: `Vec<u32, System>
(System from the default of A)`. A mismatch involving a defaulted
argument adds a note pointing at the default. An error inside a default
is reported once, at its declaration.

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
- Resolution: a default resolves in a scope with the earlier parameters
  only.
- Type checking: fill missing trailing arguments in types; the call
  order above, with step 5 after a body's inference; check each default
  once against its bounds; reject defaults on `impl` headers, gaps and
  forward references.
- Elaboration and the core: none. Defaults are filled before
  elaboration, so the core sees every argument written.
- Diagnostics: the origin note.

## Rules

| Rule | Examples |
|---|---|
| `gen.param.default` | `litmus-packages/gen-default/type-default-filled.accept.json`, `litmus-packages/gen-default/const-default.accept.json`, `litmus-packages/gen-default/default-on-impl.reject.json` |
| `gen.param.default.order` | `litmus-packages/gen-default/earlier-parameter.accept.json`, `litmus-packages/gen-default/later-parameter.reject.json`, `litmus-packages/gen-default/default-gap.reject.json` |
| `gen.param.default.check` | `litmus-packages/gen-default/type-default-filled.accept.json`, `litmus-packages/gen-default/default-violates-bound.reject.json` |
| `gen.param.default.type` | `litmus-packages/gen-default/type-default-filled.accept.json`, `litmus-packages/gen-default/type-default-mismatch.reject.json` |
| `gen.param.default.call` | `litmus-packages/gen-default/call-takes-default.accept.json`, `litmus-packages/gen-default/determined-not-default.accept.json`, `litmus-packages/gen-default/inference-before-default.accept.json`, `litmus-packages/gen-default/logical-default-in-contract.accept.json`, `litmus-packages/gen-default/logical-default-fails-contract.reject.json`, `litmus-packages/gen-default/written-overrides.reject.json`, `litmus-packages/gen-default/ordinary-logical-parameter.open.json` |
| `types.param.const` | `litmus-packages/gen-default/const-default.accept.json`, `litmus-packages/gen-default/default-gap.reject.json` |

The open case waits on D1.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | A type may be written with fewer arguments; the default is part of the declaration's signature, so changing it changes the signature |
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

**Allowing gaps, with `_` to skip** (`Vec<_, Arena>`). `_` already means
"infer"; a default after a gap would make `_` mean two things. Trailing
only is simpler and matches Rust.

**Defaults on `impl` headers.** Never taken, as argued above.

## Prior art

- Rust allows defaults for type and const parameters of types and traits
  (const defaults since 1.59), requires them trailing, rejects them on
  functions (`invalid_type_param_default`) and impls, and does not use
  them as an inference fallback.
- C++ allows default template arguments on class and function templates;
  a function template's default is used when deduction does not determine
  the parameter, which is this RFC's step 5.
- Swift and Kotlin have no generic defaults; Kotlin has default
  arguments for ordinary parameters, the question D1 leaves to the owner.

## Unresolved questions

**D1.** Defaults for ordinary logical parameters: (a) allowed, trailing,
erased only; (b) not allowed. Recommended (b). Blocks only the open case.

Implementation, after acceptance, as one vertical slice: parser, then
resolution, then type checking with the fill and fallback, then
diagnostics; each package case of this RFC becomes a driver test.
