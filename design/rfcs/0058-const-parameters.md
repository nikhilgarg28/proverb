# RFC 0058: Const parameters and constant evaluation

- **Status:** proposed
- **Issue:** issues/const-parameters.md
- **Supersedes:** none

## Summary

Three things that are one thing: a value the compiler knows.

- **Constant expressions run code.** The initializer of a `const`, a
  `static` or a `static mut`, an array length and a const argument may be
  any expression,
  including calls and loops. There is no `const fn`: a constant
  expression may call any function that needs no permission but `Abort`.
  It is run by the evaluator built for macros (RFC 0016), under the same
  bounds.
- **Const parameters.** `struct Ring<const N: usize>` and
  `fn sum<const N: usize>(a: &[u32; N])` get rules. A const parameter is
  a value: usable in runtime code, in contracts and in types. Its
  declaration is checked once, for every value. Types contain no
  arithmetic on one; a relation between const parameters is a proposition
  in `needs`.
- **Constants, end to end.** `const` items and constants declared in an
  inherent `impl` block, such as `usize::MAX`, get a form in the core
  and a path through every stage. Today neither is supported past the
  parser on the new pipeline.
- **One set of rules for code the compiler runs.** What such code may
  do, how long it may run, what its result means and in what order it is
  compiled are stated once here, for constants and for macro code.

A constant expression means the value it evaluates to, exactly as if
that literal had been written, and the core checks that literal like any
other. The evaluator is therefore not trusted, and the trust model does
not change.

This revises `const.expr`, `const.eval`, `const.use`,
`types.param.const`, `types.array`, `gen.impl.coherence`, `gen.compile`,
`mod.signature`, `mod.check` and `mod.declaration.complete`. It adds one
position to RFC 0052's `types.static.form` and one rule for the specs of
RFC 0051, and adds the rules listed under [Rules](#rules). It moves
forward two sections of the unnumbered proposal
[compile-time.md](../compile-time.md), "Constants" and "Functions
callable in a constant"; that record stays in place. It answers the first
half of [constant-functions](../../issues/constant-functions.md), which
is whether a constant may call a function; the cells `Slot<T>` and
`Once<T>` that wait on that issue are not made possible by it. For const
parameters it answers questions 1 to 5 of
[generic-argument-expressions](../../issues/generic-argument-expressions.md).

It builds on RFCs whose text is not all on the main branch: 0052
(`Literal`, `Structural`, `Static<T>`; accepted), 0028 (the grammar;
accepted), 0044 (finding implementations; accepted), 0051 (module specs;
accepted), 0056 (recorded dependencies; accepted), 0003 (`Abort`; a draft
on main) and 0016 (macros; proposed). It changes no grammar.

Nothing here is implemented. The 112 package cases are paper source: the
repository check parses 110 of them, two wait for the parser of RFC 0051,
and nothing has run any of them. The evaluator
exists on the macros build branch (PR 174) and is compared there with its
Lean model and the backends; it has never evaluated a constant.

## Motivation

```
struct Ring<const N: usize> {
    buf: [u8; N],
    head: usize,
    len: usize,
    inv: @(head < N && len <= N),
}

fn sum<const N: usize>(a: &[u32; N]) -> u32 {
    let mut total = 0u32;
    for i in 0..N { total += a[i]; }
    total
}
```

Both are in the litmus examples, and the grammar and name resolution
accept them. Past that there is one sentence, `types.param.const`: "a
const parameter is an integer", with arguments that are "operator
expressions over" constants and other const parameters. It does not say
whether `N` is a value in `0..N`, what `N` is in `inv`, when `[u8; N]`
and `[u8; 4]` are the same type, or what a shared generic body does with
`N`. The typed tree stops at every such declaration: 26 in the tests and
13 in `std` are reported as "a declaration with a logical or const
parameter" (the counts include logical parameters).

Constants have the opposite problem: a rule that is clear and too small.
`const.expr` allows operators on literals and no call. A table needs a
function:

```
const CRC: [u32; 256] = crc_table();        // rejected today
```

Meanwhile the macros build wrote an evaluator for ordinary Proverb code,
with a Lean model and bounds, and `macro.fn.code` says what macro code
may do. A constant that calls a function needs exactly that machinery.
Two sets of rules for it would drift.

## Design

The rules are in [chapter 58](../../spec/58-proposed-const-parameters.md).
This section gives the shape and the reasons. The owner's decisions are
recorded in [the issue](../../issues/const-parameters.md).

### A constant expression is ordinary code

```
fn double(n: u32) -> (r: u32) needs(@(n < 1000)) gives(@(r === n * 2)) { n * 2 }

const D: u32 = double(21);
const P: u32 = { let mut x = 1u32; while x < 100 { x = x.wrapping_mul(2); } x };
static TABLE: [u32; 4] = squares();
struct Page { bytes: [u8; BLOCK * 2] }
```

A constant expression is checked as the body of a function with no
parameters and `needs(&Abort)` (`const.expr`). Everything follows from
that sentence:

- It may contain whatever a body may: blocks, loops, local mutation,
  closures, calls.
- Its proof obligations are met where it is written, once, like any
  body's. `double(21)` must show `21 < 1000`.
- It cannot name a local variable, a parameter or a generic parameter:
  a function with no parameters has none. The rule covers the code it
  reaches as well, because code can depend on a parameter without naming
  one: `size_of<Self>()` in an implementation for `Wrap<T>`
  (`self-of-generic-impl.reject`). `[u8; N + 1]` is rejected by this rule
  and no other: its length is a constant expression that names `N`.
- It can call a function only if that function needs nothing but
  `&Abort`. Allocation needs `Heap`, a `static mut` needs `Globals`, and
  input and output need a root; the constant holds none of them.
- The `Abort` it holds is the compiler's. A constant expression is not a
  root of the program (`fn.entry.roots`) and appears in no report of
  roots: if it aborts, the build fails and no program exists.

The type of every position is `Literal`, with one exception, and the
types are the ones the positions have today. The exception is a
`static mut`, which RFC 0052 allows any `Discard` type, so that
`static mut HEAD: Option<Ptr<Node>> = None;` stays legal. A value of
such a type can hold a proof, and the bits of an evaluated value cannot
show one, so the core could not check it. For a `static mut` whose type
is not `Literal` the initializer is therefore a literal form, written
out and not evaluated (`static-mut-not-literal.reject`).

RFC 0052's rule for forming a `Static<T>` is not widened. It forms a
handle from "a constant expression" wherever a `Static<T>` is expected,
in runtime code as well, and those words keep the meaning they had: an
expression built from literals, constants and operators, with no call.
A computed value gets a handle through a named constant
(`handle-from-computed-constant.accept`). A constant expression names a
`static` only to form a handle, and reads through the handle with
`Static<T>::get`, which the compiler supplies (`static-get.accept`). So
`static SLOT: Slot<u32> = Slot::new(0)` is accepted exactly when RFC
0052 accepts the type; this RFC adds the call and nothing about the
type.

What `needs` does not show is whether a function, somewhere below it,
calls code the compiler cannot run: a C function, or any other function
declared without a body, such as the memory primitives of `std` or a
body still to be written. `const.eval.code` forbids those in the code a
constant expression reaches. A `trusted` function that has a body runs
like any other. The check is made after elaboration, where the calls
that `for`, `==` and the end of a value's life stand for are visible,
and before anything runs, over the same closure of functions the
compiler must compile in order to run the expression. So the error is
the same on every build and names a call chain; it does not depend on
which branch an evaluation takes. The cost is that the check is
conservative (`untaken-branch.reject`), and that a function which starts
to call C stops being usable in constants with no change to its
signature. A permission that foreign calls need would make that visible
in signatures; it is left as a follow-on (see Alternatives).

A few functions have no body because the compiler is their body:
`const.eval.supplied` lists them. They are the core's primitive
operations on integers, `bool` and `char`, `size_of` and `align_of`, and
`Static<T>::get`, and the float operations named below. The list is
closed and short on purpose, since each
entry is code the evaluator and the backends must agree on.

Floats are evaluated exactly. The owner first chose a narrow set
(2026-12-11, decision C10: `+`, `-`, `*`, `/`, negation and
comparisons) and then widened it with RFC 0060's decision F12
(2026-12-12): a constant may use every float primitive of the core that
RFC 0060 lists, including `%`, `sqrt`, `mul_add`, rounding and the
conversions. Two things make that safe to promise.

- Every one of those primitives has a single IEEE 754 result when that
  result is not a NaN, and `ops.float.exact` and RFC 0060 bind the
  running program to it: no fused multiply-add unless `mul_add` is
  written, and no wider intermediate precision. So the value a constant
  gets is the value the same code would compute at run time, bit for
  bit, on every target.
- An evaluation in which an operation gives a NaN is a compile error
  (`float-nan.reject`, `float-sqrt-nan.reject`). A NaN's bits are the one
  thing IEEE 754 does not fix, `to_bits` can observe them, and a proof
  knows a constant's bits. Rust leaves the same case unspecified and lets
  a constant and the running program disagree; here the disagreement
  cannot be written. A NaN made from written bits with `from_bits` is
  fine: nothing about it is unspecified.

Negation and `from_bits` give known bits even when the result is a NaN,
so they never make an evaluation fail; std's `NAN` is written with
`from_bits`. Functions with no exact IEEE result, such as the
trigonometric ones, are not supplied, and none comes from a C library
(RFC 0060). What proofs know of float arithmetic is RFC 0060's model.
The evaluator computes floats on their bits, by the same definitions,
and never through the arithmetic or math library of the machine that
compiles, so a constant does not depend on that machine.

### What a constant means

```
const D: u32 = double(21);          // means: const D: u32 = 42;
```

A constant expression means the value it evaluates to, as if the literal
were written (`const.eval.value`). This is the rule macros have: a use
of a macro means its expansion. Three consequences.

**The evaluator is not trusted.** The compiler hands the value to the
core as a constant term, and the core checks that term against the type
of the position, as it checks a literal the user wrote. The logic then
learns "`D` is 42", which is a definition, and the compiled program holds
42. The two agree whatever the evaluator did. A wrong evaluator gives a
program that computes something other than its author meant; it cannot
make a false statement provable, and it cannot produce a value that is
not of its type. This is why every evaluated position has a `Literal`
type: such a value is data, with no proof and no permission in it, so
the term the core checks is all there is.

**A function's contract does not travel with its result.** `double`'s
`gives` says `r === n * 2`. Inside the initializer that fact is in scope
as in any body. Of `D` the logic knows only the value. For `D` that is
the same thing. For a table it is not:

```
fn crc_table() -> (t: [u32; 256]) gives(@(forall |i: Nat| i < 256 ==> t[i] === crc_spec(i))) { .. }
const CRC: [u32; 256] = crc_table();

logic fn crc_ok() -> @(forall |i: Nat| i < 256 ==> CRC[i] === crc_spec(i)) { .. }
```

`crc_ok` is proved as it would be for 256 written literals: the kernel
computes `crc_spec` at each index, once, and the lemma has a name every
later proof can use. Giving `CRC` the `gives` fact directly would cost
nothing at compile time and would put the evaluator in the trust model:
a wrong table would come with a proof that it is right. A user who wants
that trade can already make it, visibly, with a `trusted` lemma that the
trust report lists. The owner chose the value alone (2026-12-11).

**Errors are the evaluation's.** An evaluation that aborts, or that
passes a bound, is a compile error at the constant expression
(`const.eval`, `const.eval.bounds`). There is one more way to fail. Code
that was proved safe from an assumed fact, a `trusted` lemma's or an
`assume!`'s, may meet values for which the fact is false, and then an index is out of range or a division is by
zero with nothing to catch it. At run time that has no meaning. The
evaluator stops there, and the error says that an assumed fact is false
and where (`false-assumption.reject`). So a false assumption is reported
if a constant runs into it, and is never a reason to believe a value. The bounds are the ones macro code
has: ten million steps, 256 MiB, 512 nested calls. They are per constant
expression. A bound is a fact about the build, like a recursion limit;
no signature can promise to stay within it.

### Order, and what it costs

A type may need a constant's value (`[u8; W]`), and the constant may
need a function's body (`width()`), which is ordinary code with types of
its own. `const.eval.order` says what needs what, in terms of what is
written: a constant expression needs the values of the constants it
names, the headers of the declarations its code names, the bodies it
reaches, the layouts it uses, and the constant expressions written in
any of them. Only a cycle is forbidden. A contract counts:
`fn len() -> (r: usize) gives(@(r <= B))` cannot compute `B`
(`cycle-through-contract.reject`). Finding an implementation never needs
a value, since const arguments take no part in it. The order is per
declaration,
never per module, so two modules may each hold a constant that runs a
function of the other.

This is a real change to how a package is compiled, and macros made the
same one. Today a signature comes from declarations alone, each item is
checked without any other body, and an item's guarantees are its
declaration (`mod.signature`, `mod.check`, `mod.declaration.complete`).
All three are revised, because a computed constant's value is part of
what dependents are checked against, and it comes from bodies. In a
package that computes `pub const WIDTH: usize = width()`, editing the
private `width` can change the package's signature
(`signature-value-changed.reject`).

What the signature waits for is more than "the bodies": the functions a
constant expression reaches are resolved, type checked, elaborated,
checked by the core, erased and specialized before the expression runs.
The compiler already does this first for macro code; constant
expressions join that early pass. Four things keep the cost down.

- A constant expression that reaches no function, which is every
  constant in the specification today, is folded as it is now. The early
  pass is paid only by constants that call.
- A constant expression is evaluated once per build. Its result is stored
  under what it read: its own text and each body it reached. RFC 0056's
  table of recorded dependencies has no kind for either, so this RFC adds
  them: the value of a constant expression, and a reached body. (A third
  kind is added under "Too large for the target".) A dependent of a
  constant depends on its value. So an edit to `width`
  that leaves `WIDTH` at 8 evaluates `WIDTH` again and rechecks nothing
  else.
- Nothing is evaluated per instance of a generic declaration, because no
  constant expression can depend on a generic parameter.
- A package keeps, for its dependents, the checked core of functions a
  dependent's constant may run (`cross-package.accept`). It keeps that
  already, for specialization.

One cost stays. In a development build a generic function that a
constant reaches is compiled twice: specialized for the evaluator, which
runs only specialized code, and shared for the program.

RFC 0051 says that for a module with a spec, the signature is the spec.
A constant written in a spec has its initializer there, and a function
it calls may be declared in the spec with its body in the
implementation; the constant's value would then come from the
implementation. `const.eval.spec` forbids that, as RFC 0051 already
forbids an `unfold!` in a spec from opening a body in an implementation.
The owner chose this (2026-12-11, decision C13).

### Constants in implementations, and constants in the core

```
impl usize { pub const MAX: usize = !0usize; }        // in std
struct Page {}
impl Page { pub const SIZE: usize = 4096; }
fn add(a: usize, b: usize) -> (r: usize) needs(@(a + b <= usize::MAX)) gives(@(r === a + b)) { a + b }
```

The owner asked (2026-12-12) for constants to be built end to end as
part of this RFC. On the new pipeline nothing past the parser handles
them: type checking leaves `usize::MAX` untyped, so
`let x: u32 = usize::MAX` gives no error, and elaboration and the core
have no form for a constant.

`const.assoc` gives a constant in an inherent `impl` block the meaning
of a constant item named by a path. It allows them only in a block with
no generic parameters. A constant cannot depend on a generic parameter
(`const.expr`), so in `impl<T> Wrap<T>` it would have one value under
many names; nothing is lost by writing it at module level, and a later
RFC can relax this. A trait declares no constant (C11), so `T::MAX` for a
type parameter names nothing.

`const.assoc.target` corrects `std`. Its generated `prim.prvb` writes
`usize::MAX` as the 64-bit literal `18446744073709551615usize`, which is
wrong for any other target width under `types.primitive`. The initializer
becomes a constant expression that the compiler evaluates for the
target, such as `!0usize`. Until constants that call functions are
built, it has to use operations of the core directly.

In the core a constant is a declaration with its type and its value,
`const c: T = v` (`core.syntax.const.item`). The operand `c` has content
`v`, so a proof sees through it, as `const.use` has always said. The
initializer is not in the core at all: the core checks the value, not
the code that computed it, which is how `const.eval.value` keeps the
evaluator untrusted. At run time a scalar constant is written in place,
and a larger one may be kept once in read-only data (`const.compile`).

### A const parameter is a value

```
fn capacity<const N: usize>(r: &Ring<N>) -> (c: usize) gives(@(c === N)) { N }
```

In its declaration a const parameter is a value of its type
(`types.param.const.value`). In runtime code `N` gives the value, as a
constant's name does. In a contract or a proof it is the value's model:
a `Nat` for `usize`, known to be at most `usize::MAX`. In a type it is
written alone, as `[u8; N]` or `Ring<N>`.

It is not a logical index. The table shows the three kinds of parameter.

| | Type parameter | Const parameter | Logical parameter |
|---|---|---|---|
| Ranges over | Types | Values of a `Literal + Structural` type | Values of an opaque logical type |
| At run time | A witness, or nothing after specialization | The value | Nothing: erased |
| Argument | A type | A value, or one const parameter | A variable or a named constant |
| Two arguments are the same | Same type | Same parameter, or values for which `==` holds | A proof obligation |
| Chooses an implementation | Yes | No | No |

Its type may be any type that is `Literal` and `Structural`, has values
of its own (so not `str` or a slice) and mentions no generic parameter
(`types.param.const`): integers, `bool`, `char`, tuples and arrays of
them, `Static<str>`, and a struct or enum that derives both. RFC 0052
defined the two classes with this use in mind. `Literal` says the
compiler can hold the value. `Structural` says that `==` of two values is
equality of their models, so the compiler decides "the same type" by
comparing two snapshots and runs no user code to do it. For a
`Static<str>` that compares the texts, never the addresses. Floats are `Literal` and not `Structural`,
and are excluded by the rule, not by a list. The owner chose this over
integers, `bool` and `char` alone (2026-12-11).

### Checked once

```
fn first<const N: usize>(a: &[u32; N]) -> u32 { a[0] }                    // rejected: 0 < N is not known
fn head<const N: usize>(a: &[u32; N]) -> u32 needs(@(N > 0)) { a[0] }     // accepted
fn one(a: &[u32; 4]) -> u32 { head(a) }                                   // 4 > 0, by evaluation
```

A declaration with a const parameter is checked once, with the parameter
abstract (`gen.const.once`). A use checks the declaration's bounds and
`needs` and no body. So what a body needs to know about `N` is stated in
`needs`. Nothing new is needed for this: `N` is a value, and propositions
about values are what `needs` holds. Every such fact has a name the user
can write. A branch on `N` is an ordinary branch, and both sides are
checked for every `N` (`branch-both-checked.reject`).

### Too large for the target

```
fn fill<const N: usize>() -> u64 { let a = [0u64; N]; 0 }
fn outer<const M: usize>() -> u64 { fill<M>() }
const BIG: usize = usize::MAX / 8 + 2;
fn through() -> u64 { outer<BIG>() }        // rejected here
```

One fact about `N` is not a proposition anyone writes: that `[u64; N]`
fits in memory. No rule says today how large a type may be, and with
shared bodies the question is sharp, because the body of `fill` computes
`N * 8` when it runs, and for `BIG` that product wraps to 8.
`types.layout.fits` bounds every type's size by the target's largest
object, and says where a type that mentions a parameter is checked: at
the use that gives values, through every declaration those values reach.
The check is the same under both strategies, so a development build
rejects exactly what a release build rejects and no shared body ever
computes a size that does not fit.

It is the one thing a use checks beyond bounds and `needs`. It checks no
body again: each declaration records, when it is checked, the types its
header writes and its body gives to values, and the uses that pass its
parameters on. A use with values walks those records, once per distinct
instance, through implementations and associated types as
`gen.recursion` does. The instances are the ones a release build
compiles and are finitely many.

The price is stated in the rules and should be plain here. The verdict
on a use can change when a body it reaches changes, in another package
too: adding `let a = [0u64; N];` to a private body of `dep::fill` turns
`app`'s `fill<BIG>()` into an error (`too-large-cross-package.reject`).
So `mod.check` and `gen.compile`, which say a call is checked against a
signature alone, are revised to except these records, a package's
signature carries them, and RFC 0056 gains a third kind of recorded
dependency, the record of a declaration. Rust has the same property and
reports such errors after type checking for the same reason.

The alternative that keeps uses signature-only is to make the fit a
proof obligation where a body forms a type, discharged from the types in
the declaration's header or from `needs`. For const parameters alone
that would be bearable. For type parameters it is not: every generic
body that holds a `(T, T)` would need a stated size fact. One rule for
both kinds of parameter is why the walk was recommended, and the owner
chose it (2026-12-11, decision C7). The same gap exists for type parameters without this
RFC (`[T; 4]` with `T` a large array), and the rule closes both.

Still to check when the core is built: that the kernel's `size_of` of an
array is the product the layout arithmetic computes, so that a proof
about sizes and a shared body cannot disagree. And one thing this rule
does not cover: the frame of a shared body with several locals of sizes
known only at run time is not a type, and their sum is the erasure
build's to keep from wrapping.

### No arithmetic in types

```
fn concat<const N: usize, const M: usize, const K: usize>(a: [u8; N], b: [u8; M]) -> [u8; K]
    needs(@(K == N + M));

let c: [u8; 7] = concat(a3, b4);        // K = 7 from the expected type; 7 == 3 + 4 by evaluation
```

A const argument is a constant expression, which is evaluated to a value
before any type is compared, or one const parameter written alone
(`types.arg.const`). `[u8; N + 1]` is not a type: its length would be a
constant expression that names a generic parameter. Two const arguments
are the same when they are the same parameter or equal values, and in no
other case (`types.arg.const.same`); a proof of `N == 4` does not make
`[u8; N]` the type `[u8; 4]`. The owner chose this (2026-12-11) over
types equal when provably equal and over types equal when written alike.

- Comparing types never runs arithmetic or proof search. It is the rule
  logical arguments already have (`types.param.logical`), and the core
  already writes an array length as a literal or a parameter.
- A function has finitely many instances in a program. A const argument
  inside generic code is a value written there or one of the
  declaration's own parameters, so recursion cannot make new values, and
  `gen.recursion` already rejects recursion that grows types.
- The relation is not lost. It is a proposition, which is where Proverb
  puts relations between values, and the caller's proof of it has a name.

The cost is one more parameter in signatures like `concat`'s, and that
`K` must be fixed by a type: nothing infers it from the proposition
(`types.arg.const.infer`). A conversion between `[T; N]` and `[T; M]`
given `@(N == M)` is a library function, not a typing rule.

### Implementations

```
impl<const N: usize> Name for [u8; N] { .. }     // accepted: for every N
impl Name for Tag<1> { .. }                      // rejected: a value in the head
impl From<[u8; 4]> for Ipv4 { .. }               // rejected: the same
fn ipv4(b: [u8; 4]) -> Ipv4 { .. }               // accepted: a function may be for one value
```

In the head of an `impl` block every const argument is a parameter of
the block, written once (`gen.impl.const`). So a const value never
chooses an implementation, and RFC 0044 stands word for word: it says
that constant arguments take no part in the search. The owner chose
this (2026-12-11, decision C12) over letting `Tag<1>` and `Tag<2>` have
different implementations.

What it gives: the value of a const argument selects no code anywhere
in the language. Finding an implementation needs no constant to be
evaluated, overlap is decided by types alone, and a shared body that
holds a `Tag<N>` uses the same implementation a caller with `Tag<1>`
does. What it costs: a trait cannot be implemented for an array of one
length. `From<[u8; 4]> for Ipv4` becomes a function, or an
implementation for every `N` whose members state `needs(@(N == 4))`
where the trait's contract allows it.

The rule is written for every `impl` block, with a trait or without.
The owner's decision was asked about trait implementations; applying it
to inherent blocks is this RFC's reading, made so that
`impl Tag<1> { fn f .. }` beside `impl Tag<2> { fn f .. }` cannot bring
selection by value back through method lookup. It is noted in the issue
for the owner to confirm.

### Compiled both ways

`gen.compile` gives a generic function one meaning under two strategies.
A const parameter keeps that (`gen.compile.const`).

- **Specialized.** The instance has the value where the parameter was.
- **Shared.** The shared body takes each const parameter as an argument
  of the parameter's own type. A const parameter's value is its own
  witness: wherever the witness of a type parameter is passed or stored,
  the value of a const parameter is. A type that mentions a const
  parameter is of a size known only when the body runs, as a type that
  mentions a type parameter is, and its layout is computed from the value
  by the same layout arithmetic (the witness-table plan of PR 132,
  `issues/witness-table-dictionaries.md` on the erasure branch).

For this to hold, a const parameter must never be needed at compile time
inside its declaration except to write types. That is the rule:
`if N == 0 { .. } else { .. }` is an ordinary branch, both sides are
checked for every `N`, and a specialized instance merely lets the
optimizer drop one side. Implementations cannot bring selection back,
because an implementation is the same for every value
(`gen.impl.const`).

The owner chose shared bodies (2026-12-11, decision C6) over always
specializing declarations with const parameters. That alternative gives
up "compiled once" in development builds for exactly the declarations
that are most numerous in array code, and buys nothing the rule above
forbids.

### One notion of compile-time code

| | Constants (this RFC) | Macro code (RFC 0016) |
|---|---|---|
| What the code is | Ordinary code with `needs(&Abort)` only | The same by the owner's decision of 2026-12-11; the text of `macro.fn.code` on PR 167 still says no permission |
| What it may reach | Checked bodies, and the functions of `const.eval.supplied` | The same rule, with the functions of `std::macros` also supplied |
| What runs it | The evaluator of fully specialized erased code, on structured values | The same |
| Bounds | 10 million steps, 256 MiB, 512 nested calls, per constant expression | The same numbers, per use |
| A failed run | Compile error at the constant expression | Compile error at the use |
| What the result means | The literal it evaluates to, checked by the core | The code it expands to, checked as written code |
| Is the evaluator trusted | No | No |
| Values that enter the program | Values of the position's type; as const arguments, `Literal + Structural` | `Literal + Structural` constant arguments and options; code values, by being placed |
| Compiled when | Before what needs the value; no cycles | Before the uses; declaring macros before expression macros |

The rows agree in substance, and two texts still differ. If both RFCs
are accepted, the sentences of `macro.fn.code` about what code runs and
how far are replaced by a reference to `const.eval.code`,
`const.eval.supplied` and `const.eval.bounds`. And a constant argument of
a macro use (`macro.use.const`) is a constant expression in this RFC's
sense. That rule's limits were written over the argument's syntax (it
banned `size_of` by name, which `slots = f()` got around); the macros
thread restated them over the code the argument reaches on 2026-12-11,
on RFC 0016's branch. The macros
thread agreed to this split on 2026-12-11. Macro values such as `Expr`
and `Type` are compile-time values of another kind: they are not
`Literal` and enter the program only by being placed.

One difference is real. Where the compiler compares two values itself,
const arguments here and `==` on a `Structural` value in macro code, it
compares snapshots and runs no implementation; code in a constant that
writes `==` runs `PartialEq::eq`. `Structural` is the promise that the
two agree.

The macros thread has proposed to the owner a move from quoted templates
to staging, with `comptime` parameters. If that is adopted, a
`comptime n: T` parameter and a const parameter are the same kind of
binder: the same types, the same arguments, the same evaluation, both
checked once with the value abstract. They differ in one way. A function
with a `comptime` parameter is always expanded at its use, so it may
choose and repeat code by the value. A declaration with a const parameter
must also compile as a shared body, so it may not. That difference
should then be stated as one rule over both; it is decision C9 and waits
for the owner's choice on macros.

## Rules

Revised: `const.expr`, `const.eval`, `const.use`, `types.param.const`,
`types.array`, `gen.impl.coherence`, `gen.compile`, `mod.signature`,
`mod.check`, `mod.declaration.complete`. The others are new. All are in
[chapter 58](../../spec/58-proposed-const-parameters.md). Every example
is a package case, parsed and never run, except the two of
`const.eval.spec`, which wait for the parser of RFC 0051.

| Rule | Examples |
|---|---|
| `const.expr` | `litmus-packages/const-eval/abort-held.accept.json`, `litmus-packages/const-eval/call.accept.json`, `litmus-packages/const-eval/closed-in-generic-impl.accept.json`, `litmus-packages/const-eval/control-flow.accept.json`, `litmus-packages/const-eval/handle-from-call.reject.json`, `litmus-packages/const-eval/handle-from-computed-constant.accept.json`, `litmus-packages/const-eval/names-generic-parameter.reject.json`, `litmus-packages/const-eval/names-parameter.reject.json`, `litmus-packages/const-eval/needs-heap.reject.json`, `litmus-packages/const-eval/self-of-generic-impl.reject.json`, `litmus-packages/const-eval/static-handle.accept.json`, `litmus-packages/const-eval/static-initializer.accept.json`, `litmus-packages/const-eval/static-mut-initializer.accept.json`, `litmus-packages/const-eval/static-mut-literal-form.accept.json`, `litmus-packages/const-eval/static-mut-not-literal.reject.json`, `litmus-packages/const-eval/static-read.reject.json`, `litmus-packages/const-params/arithmetic-in-block.reject.json`, `litmus-packages/const-params/arithmetic-in-length.reject.json`, `litmus-packages/const-params/in-constant.reject.json` |
| `const.eval` | `litmus-packages/const-eval/abort-held.accept.json`, `litmus-packages/const-eval/aborts.reject.json`, `litmus-packages/const-eval/false-assumption.reject.json` |
| `const.eval.code` | `litmus-packages/const-eval/cross-package.accept.json`, `litmus-packages/const-eval/for-loop.accept.json`, `litmus-packages/const-eval/foreign.reject.json`, `litmus-packages/const-eval/trusted-lemma.accept.json`, `litmus-packages/const-eval/untaken-branch.reject.json` |
| `const.eval.supplied` | `litmus-packages/const-eval/float-arithmetic.accept.json`, `litmus-packages/const-eval/float-comparison.accept.json`, `litmus-packages/const-eval/float-infinity.accept.json`, `litmus-packages/const-eval/float-literal.accept.json`, `litmus-packages/const-eval/float-moved.accept.json`, `litmus-packages/const-eval/float-nan-from-bits.accept.json`, `litmus-packages/const-eval/float-nan.reject.json`, `litmus-packages/const-eval/float-sqrt-nan.reject.json`, `litmus-packages/const-eval/float-sqrt.accept.json`, `litmus-packages/const-eval/size-of.accept.json`, `litmus-packages/const-eval/static-get.accept.json` |
| `const.eval.bounds` | `litmus-packages/const-eval/too-deep.reject.json`, `litmus-packages/const-eval/too-many-steps.reject.json`, `litmus-packages/const-eval/within-bounds.accept.json`, `litmus-packages/const-eval/zero-sized-elements.reject.json` |
| `const.eval.value` | `litmus-packages/const-eval/as-literal.accept.json`, `litmus-packages/const-eval/contract-not-known.reject.json`, `litmus-packages/const-eval/fact-by-lemma.accept.json`, `litmus-packages/const-eval/float-bits-known.accept.json`, `litmus-packages/const-eval/static-mut-not-literal.reject.json` |
| `const.eval.order` | `litmus-packages/const-eval/cycle-through-body.reject.json`, `litmus-packages/const-eval/cycle-through-contract.reject.json`, `litmus-packages/const-eval/cycle-through-layout.reject.json`, `litmus-packages/const-eval/cycle-through-static.reject.json`, `litmus-packages/const-eval/cycle-two-constants.reject.json`, `litmus-packages/const-eval/order.accept.json` |
| `types.param.const` | `litmus-packages/const-params/float-type.reject.json`, `litmus-packages/const-params/generic-type.reject.json`, `litmus-packages/const-params/kinds.accept.json`, `litmus-packages/const-params/not-literal.reject.json`, `litmus-packages/const-params/static-str.accept.json`, `litmus-packages/const-params/trait-parameter.accept.json`, `litmus-packages/const-params/unsized-type.reject.json`, `litmus-packages/const-params/user-enum.accept.json` |
| `types.param.const.value` | `litmus-packages/const-params/assigned.reject.json`, `litmus-packages/const-params/value-in-code.accept.json` |
| `core.syntax.const` | `litmus-packages/const-params/value-in-code.accept.json` |
| `core.check.const` | `litmus-packages/const-params/fact-unstated.reject.json`, `litmus-packages/const-params/parameter-and-value.reject.json`, `litmus-packages/const-params/same-value.accept.json`, `litmus-packages/const-params/value-in-code.accept.json` |
| `types.arg.const` | `litmus-packages/const-params/argument-forms.accept.json`, `litmus-packages/const-params/argument-type.reject.json`, `litmus-packages/const-params/arithmetic-in-block.reject.json`, `litmus-packages/const-params/arithmetic-in-length.reject.json`, `litmus-packages/const-params/braced-parameter.accept.json`, `litmus-packages/const-params/literal-out-of-range.reject.json`, `litmus-packages/const-params/static-str.accept.json`, `litmus-packages/const-params/tuple-argument.accept.json`, `litmus-packages/const-params/user-enum.accept.json` |
| `types.arg.const.same` | `litmus-packages/const-params/different-values.reject.json`, `litmus-packages/const-params/parameter-and-value.reject.json`, `litmus-packages/const-params/same-value.accept.json`, `litmus-packages/const-params/static-str-same.accept.json`, `litmus-packages/const-params/two-parameters.reject.json` |
| `types.arg.const.infer` | `litmus-packages/const-params/inferred-from-argument.accept.json`, `litmus-packages/const-params/inferred-from-result.accept.json`, `litmus-packages/const-params/undetermined.reject.json` |
| `types.array` | `litmus-packages/const-params/length-constant.accept.json`, `litmus-packages/const-params/length-not-usize.reject.json` |
| `types.array.count` | `litmus-packages/const-params/count-not-usize.reject.json`, `litmus-packages/const-params/count-parameter.accept.json` |
| `gen.const.once` | `litmus-packages/const-params/branch-both-checked.reject.json`, `litmus-packages/const-params/fact-stated.accept.json`, `litmus-packages/const-params/fact-unstated.reject.json`, `litmus-packages/const-params/too-large.reject.json`, `litmus-packages/const-params/use-fails-needs.reject.json` |
| `gen.impl.const` | `litmus-packages/const-params/function-for-value.accept.json`, `litmus-packages/const-params/impl-for-array-length.reject.json`, `litmus-packages/const-params/impl-for-every-value.accept.json`, `litmus-packages/const-params/impl-for-value.reject.json`, `litmus-packages/const-params/impl-parameter-not-in-head.reject.json`, `litmus-packages/const-params/impl-repeated-parameter.reject.json`, `litmus-packages/const-params/inherent-impl-for-value.reject.json`, `litmus-packages/const-params/trait-parameter-value.reject.json`, `litmus-packages/const-params/trait-parameter.accept.json` |
| `gen.impl.coherence` | `litmus-packages/const-params/impl-different-types.accept.json`, `litmus-packages/const-params/impl-two-parameters.reject.json` |
| `gen.compile.const` | `litmus-packages/const-params/branch-on-parameter.accept.json` |
| `mod.signature` | `litmus-packages/const-eval/signature-value-changed.reject.json`, `litmus-packages/const-eval/signature-value.accept.json` |
| `mod.declaration.complete` | `litmus-packages/const-eval/signature-value-changed.reject.json`, `litmus-packages/const-eval/signature-value.accept.json` |
| `types.layout.fits` | `litmus-packages/const-params/fits.accept.json`, `litmus-packages/const-params/too-large-cross-package.reject.json`, `litmus-packages/const-params/too-large-struct.reject.json`, `litmus-packages/const-params/too-large-through-generic.reject.json`, `litmus-packages/const-params/too-large-type-parameter.reject.json`, `litmus-packages/const-params/too-large-written.reject.json`, `litmus-packages/const-params/too-large.reject.json` |
| `const.eval.spec` | `litmus-packages/const-eval/spec-body-in-implementation.reject.json`, `litmus-packages/const-eval/spec-body-in-spec.accept.json` |
| `mod.check` | `litmus-packages/const-params/too-large-cross-package.reject.json` |
| `ops.float.exact` | `litmus-packages/const-eval/float-bits-known.accept.json`, `litmus-packages/const-eval/float-infinity.accept.json`, `litmus-packages/const-eval/float-nan.reject.json` |
| `const.assoc` | `litmus-packages/const-eval/assoc-generic-block.reject.json`, `litmus-packages/const-eval/assoc-std-max.accept.json`, `litmus-packages/const-eval/assoc-type-parameter.reject.json`, `litmus-packages/const-eval/assoc-typed.reject.json`, `litmus-packages/const-eval/assoc-user.accept.json`, `litmus-packages/const-eval/assoc-value-known.accept.json` |
| `const.assoc.target` | `litmus-packages/const-eval/assoc-std-max.accept.json` |
| `core.check.const.item` | `litmus-packages/const-eval/assoc-value-known.accept.json`, `litmus-packages/const-eval/item-value-known.accept.json` |
| `const.compile` | `litmus-packages/const-eval/item-table.accept.json`, `litmus-packages/const-eval/item-value-known.accept.json` |
| `core.syntax.const.item` | `litmus-packages/const-eval/item-value-known.accept.json` |

Some rules have examples on one side or none, on purpose. `core.syntax.const` is
syntax of the core, which no source program writes; its rejected side
belongs to the core examples that the Lean model exports when the rule is
built. `gen.compile.const` says that two strategies agree, which no
rejected source shows; it is tested by running one program both ways.
`const.use` changes one word, "that integer" to "its value", and the
`user-enum` and `static-str` cases of `types.arg.const` are its examples.
`mod.check` says what is done again after an edit, which a single
snapshot of source cannot show; it is tested with the incremental tests
of RFC 0056, and its one case here is the cross-package size error.
`gen.compile` changes one sentence to name the two exceptions, whose
cases are under `const.eval.code` and `types.layout.fits`.
`core.syntax.const.item` and `core.check.const.item` are the core's,
as `core.syntax.const` is; their rejected side is the core examples the
Lean model exports. `const.compile` says that two ways of compiling a
use cannot be told apart, which no rejected source shows.
`const.assoc.target` says that a value follows the target; a case can
show it only by building for two targets, which the build's target
tests do.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Const arguments join type identity and take no part in the search for implementations, as RFC 0044 says (C12): the head of an `impl` block gives a const position only a parameter. A const parameter's type is `Literal + Structural`. A trait may take a const parameter. Associated constants of traits are not added: `T::LEN` as a const argument would be a third form of argument, neither a value nor a parameter, and is left out (C11). A parameter default (RFC 0027, not accepted) would be a constant expression |
| Contracts, logic and proofs | A const parameter is a variable of its type's model in every contract of its declaration. A constant is its value's model, as `const.use` says today. No new proof form. A logical declaration takes no const parameter; the model of a type that has one takes the value as a logical parameter (`core.syntax.const`) |
| Ownership and permissions | A constant expression holds `&Abort` and nothing else. A use of a const parameter copies the value, as a use of a constant does. The types of constants and statics are unchanged (`const.item`, `static.class`, RFC 0052). Every evaluated value has a `Literal` type and holds no permission or proof; a `static mut` of another type is written as a literal form |
| Erasure and runtime behavior | Shared bodies gain one argument per const parameter and treat types that mention one as types of a size known at run time. A type too large for the target is rejected when the program is compiled, at the use that gives the values, under both strategies (`types.layout.fits`, C7); a shared body's layout arithmetic therefore never wraps. The evaluator computes for the target: today's evaluator assumes a 64-bit `usize` and must take the target's widths before it evaluates constants. `ops.float.exact` binds every backend: no fused multiply-add, no fast-math flags and no wider intermediate precision, which for the C backend means compiling with contraction off and rejecting a target whose C compiler evaluates floats in extended precision |
| Modules, compilation and caching | `mod.signature`, `mod.check` and `mod.declaration.complete` are revised: a signature that mentions a computed constant waits for the code that constant reaches to be checked, elaborated and erased, in the early pass that macro code already needs. RFC 0056's table gains three kinds of recorded dependency: the value of a constant expression, a reached body, and the record of a declaration's types that `types.layout.fits` reads. Each constant expression is evaluated once; its dependents are rechecked only when its value changes. A use that gives values depends on the records of the declarations it reaches, so `gen.compile`'s "calls are signature-only" gets that exception. Nothing is evaluated per instance. A package keeps, for its dependents, the checked core of functions a dependent's constant may run; it keeps that for specialization already |
| Module specs (RFC 0051) | A constant written in a spec has its initializer there. `const.eval.spec` keeps that initializer from reaching a body written in an implementation, so that the constant's value follows from specs, as RFC 0051 says a module's signature does and as its rule for `unfold!` in a spec already requires (C13, decided) |
| C interoperability | An imported C function and a `trusted` function are never run by the compiler. An `extern fn` defined in Proverb has a checked body and runs like any function. An imported constant (`trust.import.const`) is unchanged |
| Diagnostics | A failed evaluation is reported at the constant expression with the calls in progress, in source names: what aborted, which bound, which assumed fact is false, or which function cannot be run and the chain of calls that reaches it. A type too large for the target names the type, the declaration that writes it and the use that gave the value. A use of a const parameter in a constant expression says to give the result its own parameter and state the relation in `needs`. Two array types that differ by a parameter and a value say that a proof does not make them one type. The macros build reports its failed runs as P0906; one code should serve both |
| Trust model and Lean model | No new trust: `design/TRUST.md` is unchanged, by `const.eval.value` and the core's check of the evaluated value. A constant expression's `Abort` is not a root and changes no report of roots. The core's syntax and checker gain const parameters, in the Lean model first. The evaluator's Lean model exists (`TreeRun.lean`). The reach check, the ordering of evaluation and the layout check at uses are new stages and need Lean references and comparisons like every other stage. The evaluator's float operations need the same in its Lean model, and a run-time comparison across backends for `ops.float.exact` |

## Alternatives

**A `const fn` marker**, as in Rust. The signature would promise that a
function can run at compile time, its body would be checked for that
once, and only marked bodies would be part of what dependents rely on.
Rejected by the owner (2026-12-11): permissions already state effects in
the signature, and a marker forces a marked form of trait members before
`for` or `==` can appear in a marked function.

**A permission for foreign calls.** If every imported C function needed
a root permission that a constant never holds, "can run at compile time"
would be visible in a signature with no new kind of function. It would
make `const.eval.code`'s reach check unnecessary for C functions. It
touches every import block and the interop RFC, so it is not proposed
here.

**Finding an unrunnable function when the run arrives at it.** Simpler,
and accepts `untaken-branch`. Rejected because the same constant could
then compile or not depending on its inputs, and the error would arrive
after the run's cost had been paid. Rejected by the owner (2026-12-11,
decision C5).

**A type too large for the target, found when the shared body runs.**
The body would check its layout arithmetic and end the process. No walk
at uses, but a development build would then accept a program that a
release build rejects, which `gen.compile` forbids (C7).

**A type's fit as a proof obligation.** A body that forms `[u64; N]`
would have to show that it fits, from the types in its header or from a
fact in `needs`. Uses would stay signature-only. It is rejected because
the same rule for type parameters would ask for a size fact in every
generic body that holds a `(T, T)` (C7).

**Arithmetic in types, equal when provably equal.** `[T; N + M]` would
be a type, and type equality would call the linear procedure of RFC 0047.
Type checking would then run proof search, an instance could mention
`N + 1` and so name unboundedly many instances, and the shared-body
layout arithmetic would have to evaluate arbitrary expressions.

**Arithmetic in types, equal when written alike.** Simple to state.
`[T; N + 1]` and `[T; 1 + N]` are then different types with nothing a
user can do about it.

**Const values choose implementations.** `impl Name for Tag<1>` beside
`impl Name for Tag<2>`, as in Rust. It needs a clause of RFC 0044
changed, makes finding an implementation depend on evaluated constants,
and lets a value select code. Rejected by the owner (2026-12-11).

**Constants carry the contracts of their initializers.** Described
under "What a constant means". Rejected by the owner (2026-12-11): it
would put the evaluator in the trust model.

**No float arithmetic in constants**, the recommendation before the
owner's decision: a float constant is a literal or a copy. It decides
nothing about floats and leaves computed float tables to tools.

**Float arithmetic as Rust has it**, where a NaN computed by the
compiler may differ in its bits from the one the program computes. A
proof knows a constant's bits, so the logic would hold a fact the
running program does not.

**A function with two readings**, the third design of
[compile-time.md](../compile-time.md): one function read as runtime code
and as a logic function. It would let a contract mention `tri(k)`. It is
a larger feature than this RFC and independent of it: nothing here stops
it, and functions that need no permission are the ones it would apply
to. The second half of `constant-functions` stays open for it.

**Keep the current design.** Const parameters stay unspecified and
unusable past type checking, and tables are generated by a tool or
filled at startup.

## Prior art

- **Rust.** Const generics are limited on stable to integers, `bool`
  and `char`, with arguments that are a parameter alone or an expression
  with no parameter, which is the rule here. Expressions over parameters
  (`generic_const_exprs`) and parameters of user types
  (`adt_const_params`) were still project goals for 2026, as was calling
  trait methods from `const fn`
  ([const generics](https://rust-lang.github.io/rust-project-goals/2026/const-generics.html),
  [const traits](https://rust-lang.github.io/rust-project-goals/2026/const-traits.html)).
  Rust checks a generic body once but reports some errors per instance;
  here a relation such as `N > 0` is a `needs`.
- **C++.** A non-type template parameter must have a structural type,
  the same idea as `Structural`. `constexpr` is a marker; templates are
  checked per instance.
- **Floats.** Rust evaluates float arithmetic in constants with a
  software float (stable since 1.82) and says a NaN's bits may differ
  between compile time and run time
  ([RFC 3514](https://rust-lang.github.io/rfcs/3514-float-semantics.html)).
  Zig evaluates float code at `comptime` with its own software floats and
  promises no agreement with run time. This RFC takes Rust's exact
  operations and makes the NaN case an error.
- **Zig.** `comptime` runs ordinary code with no marker and finds what
  cannot run when it gets there. Proverb takes the first and not the
  second, and unlike Zig checks generic code once.
- **Swift.** Integer generic parameters are passed to unspecialized
  generic code as values at run time, as a shared body does here.
- **Lean.** `decide` is checked by the kernel; `native_decide` trusts
  the compiler's evaluation. `const.eval.value` keeps Proverb on the
  first side.
- **Verus.** A `const` may have an `ensures`, verified against its body
  and relying on the Rust compiler's evaluation. That is the option
  the owner rejected in C3.

## Unresolved questions

Decisions are in [const-parameters](../../issues/const-parameters.md).
C1 to C8 and C10 to C13 are decided. Open, with its recommendation
there: C9 (`comptime` parameters; waits for the macros
decision; blocks nothing here).

Known to be loose: the bound on bytes counts sizes that depend on how
the compiler lays out its erased code, so the same constant could pass
on one compiler version and fail on the next near the limit. The owner
was shown this when deciding C8 and kept the bound.

Left open on purpose: a call that writes some generic arguments and not
others (question 6 of `generic-argument-expressions`), and a function
with two readings.

Implementation, once accepted, each step with its Lean model first and a
comparison of the two:

0. Constants as a vertical slice, first, because `std` and the litmus
   cases already use them: constant items and constants in inherent
   `impl` blocks through resolution (`usize::MAX` as a path to a value),
   type checking, elaboration, the core's `const c: T = v`
   (`core.syntax.const.item`, `core.check.const.item`, in Lean first),
   and erasure (`const.compile`). Initializers in this step are the forms
   today's `const.expr` allows, folded by the compiler, so the step does
   not wait for the evaluator. `std`'s `usize` and `isize` bounds are
   rewritten per `const.assoc.target`. The census rows
   `litmus/type-numeric/target-proof.accept.prvb` and
   `target-type-identity.accept.prvb` then pass.
1. The core: const parameters and const arguments in `CoreSpec`, the
   exported core examples, then the Rust checker (`diff-core`).
2. Type checking: const parameters, arguments, sameness and inference
   (`lean-compare types`); the typed tree for the declarations stopped
   today.
3. Elaboration of declarations with const parameters.
4. Erasure under both strategies (`lean-compare erase`, `diff-run`).
5. Constant evaluation: the reach check, the order of evaluation in the
   early pass shared with macros, the two new kinds of recorded
   dependency, and the evaluator of PR 174 behind today's folding of
   operator expressions. The evaluator needs five changes first: the
   float operations of `const.eval.supplied` with the NaN check, computed
   on bits (a port of RFC 0060's definitions, or `rustc_apfloat`) and
   never through the host's arithmetic or math library, a step
   for each element of an array of elements with no scalar, which the
   macros build made on 2026-12-11, and the target's integer widths,
   float values that can be copied and reading a static through a
   handle, which it has started.
6. `std`: the array functions that take a length.

Acceptance of the build: the 112 cases give their verdicts; the
declarations stopped at the typed tree for a const parameter compile and
run under both strategies with equal results; no measured stage regresses
past the gate without the label.
