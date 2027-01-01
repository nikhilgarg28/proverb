# RFC 0243: Functions in constants, with `const fn`

- **Status:** draft
- **Issue:** issues/constant-functions.md
- **Supersedes:** none

## Summary

Constants and statics may call functions that are marked `const fn`, as in Rust:

```proverb-loose
static NEXT: Atomic<u64> = Atomic::new(0);
static LOG: Mutex<Log> = Mutex::new(Log::empty());
static SLOTS: [Mutex<u64>; 64] = [const { Mutex::new(0) }; 64];
static DOOR: Gate = Gate::new(true);            // a type of one's own, with private fields
const CRC: [u32; 256] = table();                // a loop fills it
```

The compiler runs the call and keeps the result as data. With this, no type needs a special way to be written in a static, so
`static NEXT: Atomic<u64> = 0;` goes.

It goes together with [RFC 0241](https://github.com/nikhilgarg28/proverb/tree/claude/rfc-0241-statics), by which a shared static is the value
itself. Nikhil accepted 0241 on 2027-01-01. It says what such a static is, and this RFC what stands after the `=`.

It changes two decisions. RFC 0058 had no mark and let a constant call any function, and RFC 0138 then left calls out
("calls no function") because they were to come as a proposal of their own. This is that proposal. Nikhil decided on 2027-01-01 that
there is a keyword, `const`, and that no special form for atomics and locks stays. Accepting this RFC authorizes the rules, the additions to the core and one new entry in the trust model.
None of it is built.

## Motivation

A static today can hold only what can be written out. That leaves out three kinds of program:

- **Atomics and locks.** They have private fields, and parts that exist only for proofs. The accepted RFC 0134 needs the
  trait `Global` for them, in which `= 0` stands for `new(0)`.
- **Types of one's own** with private fields, outside their module. They can't be in a static there at all.
- **Tables** that a loop computes, such as the one of CRC-32. They are written out by hand today, or filled when the program starts.

All three are the same wish, and Rust answers it with `const fn`.

## Design

### The mark

```proverb-loose
impl Gate {
    pub const fn new(open: bool) -> Gate { Gate { open: Atomic::new(open) } }
}
```

A `const fn` is an ordinary function that may also run in the compiler. Its body may call only other `const fn`s, operations that
the compiler supplies, and functions that are erased. That is checked once, at the function, by looking at the
signatures of what it calls.

The mark is a promise to callers. Without it, anyone who adds a call of C or of an allocator to a body would break the constants of other
people without seeing it. With it, the error is at the function that changed. The cost is that the functions of std which make sense in a
constant have to be marked.

| In the body | |
|---|---|
| Arithmetic, `if`, `match`, `while`, `loop`, recursion, `&mut` of a local variable | accepted |
| Type parameters, as in `Atomic::<T>::new` | accepted |
| A lemma, a proof, or an erased function of std such as the one that makes a cell's right | accepted: nothing of it runs |
| A method of a trait, so also `for`, `==` on one's own types, and closures | refused at first, as in stable Rust |
| Dropping a value whose drop runs code | refused, as in Rust |
| Allocation, C, assembly, atomic steps, shared statics | refused |

The functions of std that get the mark at first are the `new` of atomics, locks, `Once`, `Lazy` and cells, `Vec::new`, and the methods of integers, such as
`wrapping_add`. An integer method without a body needs an implementation in the compiler, and gets the mark when it has one.

A later RFC can allow trait methods. It needs a way to say in a bound that an implementation is `const`, which Rust is still working
out too.

### Constants

`const TOP: u32 = sum_to(10);` is 55, for programs and for proofs, where `sum_to` adds the numbers from 1. The value goes to the core as a literal. A proof knows nothing
but the value. If a contract promised something of the result that doesn't follow from the value, it isn't known of the constant.

A value may have a proof field, as `Percent { n: 50, ok: .. }` has. Proofs don't exist when code runs, so the compiler looks for one
with `n` known to be 50, as for a `_`.

A call never turns into data by itself. `let t: Static<u32> = double(4);` in a function stays an error, though a literal is accepted there. Otherwise one
would have to know the types to see when `double` runs.

Three places stay without calls: constants of a trait, constants of a block with parameters, and constants of a `spec mod`. In the first two the
value depends on something that isn't known yet, and RFCs 0210 and 0213 show how much care that takes. In the third, a
reader of the spec couldn't tell the value without the implementation.

### Statics

A static with an atomic or a lock in it is *made* by its call. Proofs know its type and nothing else, since any thread may have
changed it. That makes statics simple for the compiler: nothing that is checked waits for the value, so the call can run after all
checking, beside code generation.

Each call is a run of its own, so each cell is a new one. Proofs rely on that. It holds per static, per element of an array, and per
machine of a simulation, and per thread for a `ThreadLocal`.

`static.made` has no list of types. `Once::new()`, `Lazy::new(f)` and `Vec::new()` are `const fn`s of std like the ones a program writes.
One type keeps a form of its own: a `ThreadLocal<T>` is declared as one and written as a `T`, as in Rust's `thread_local!`. That says that each thread gets a
`T` of its own, and the `T` can now be `Atomic::new(0)`.

### Arrays

`[e; N]` copies, so it needs a `Copy` type, except for a variant without fields (RFC 0222). RFC 0222 named
the general form as something that could be added later. This RFC adds it, in Rust's spelling:

```proverb-loose
static SLOTS: [Mutex<u64>; 64] = [const { Mutex::new(0) }; 64];
```

The compiler runs the block once and stores the result in each element, with a new cell in each. `[Mutex::new(0); 64]` would read as one lock that is
copied, and stays an error. The form works in functions too, for a length that is a parameter, which today can be written only
for a variant. Since the block has run before the program starts, it can't abort there, and 1,024 tables cost 1,024 copies, not 1,024 computations. If the block calls nothing and `Entry` is `Literal`, as in `[const { Entry { key: 0, used: false } }; N]`, proofs know every element.

`[None; N]` stays as it is.

### What the core checks

For a **constant**, the core gets a literal and checks it as if it had been written. Should the compiler compute it wrongly, the program has
a wrong number, but no proof of anything false. The same mistake in compiled code would have the same effect.

For a static that is **made**, and for an array block that calls a function, the core gets both the function and the data. It doesn't run the function. It checks the function as
everywhere, and believes the compiler that a run of it gave the data. So the data may hold something that can't be seen in the bytes, such as the right of a cell, or a proof.

Then the run has to be one that could have taken place before everything else. Otherwise a value could get its proof from itself:

```proverb-loose
struct W { n: u32, ok: @(false) }
const fn f() -> W {
    let a = [const { f() }; 1];      // refused: this block needs itself
    W { n: 0, ok: a[0].ok }
}
```

If the compiler stored `{ n: 0 }` for the block, `f` would return just that. Reviews of this RFC found such a circle through a static, an array, a constant and an erased function. One
rule refuses them all, `core.check.run`: what the compiler runs **stands on its own**. It asks for nothing but `&Abort`, nothing in it is unknown, and it rests on no static that is made and not on the place
that wants its result, however far one follows the names in it. Erased and logical code count as well. The core doesn't rely on the mark `const` for this, which is there for people and for good
errors.

The check follows names and not calls, so it refuses a little too much, such as a `new::<A>` whose block calls `new::<B>`. It takes one pass over the declarations. `&Abort` is there because a run that aborts is an
error and gives no value. So a program may get a value from a block that it could make at run time only with `&Abort`.

The core also checks that the data has the shape of the type: numbers in range, variants that exist, addresses of things that
exist, and proof fields where the compiler could supply a proof. So one thing is trusted:

> `trusted.evaluator`: if the compiler says that `f` returned some bytes, then the following holds on every machine that the target allows, and for every placement of statics and functions in
> memory. The program with all statics in place, started at `f` with no permission but `&Abort`, has a run by the rules of chapter 13 that returns those bytes. Each `run` inside it stands for a call.

Why that is enough: take any execution of the whole program, so the machine and the placement are fixed. Compare it with the execution in which each use of the data is a call of `f` in its
place: at the statement that makes an array, for each element, or where the static, a thread's value or a simulated machine's copy comes into being. The value of a shared static is made before any thread can use it, and may go to all of them because its type is `Send`. The call has a run that returns the same bytes. It has one at any time, since `f` reads nothing
that can change, and the steps it takes are finite and touch nothing else. So the two executions do the same. No run stands in erased code, so each use is a point in an execution. In the second one each cell and each right is made by a call of its own. What the core's rules promise
holds for it, step by step: the calls inside `f` and the facts they give come from functions that rest on less, and by the order of runs this ends. That `f` has `&Abort` and the function around it
perhaps not makes no difference, because this call doesn't abort.

The words "on every machine" matter because a proof may say something about it. A function that returns a proof of `Has(Avx2)` after asking the CPU has a run on some machines only, so the compiler may not say that
it returned.

This is the trust that a backend has for every function (`trusted.backend`), now also for code that runs early. Two kinds of mistake
would matter. Bytes that break a promise of the type, such as a lock that starts taken, or a number in a `Mutex<Percent>` that is
larger than 100. The check of the shape finds some of these. And a call that never returns but is reported to, because its type may
promise something false.

### Order and time

A constant waits for the functions that it calls to be checked and compiled to the form that the compiler runs. Three groups have to wait for different
things:

- For a static that is made, nothing waits. The static itself waits for the constants and plain statics that its functions read.
- For a constant used in code, the bodies that name it wait.
- For a constant used in a type, as an array length, each declaration with that type waits. So does what only looks at types, such as an editor.

After an edit of a `const fn`, the constant is computed again. If the value is the same, nothing else is checked again.

Each constant has limits: 10 million steps, 256 MiB, 512 nested calls, as macros have (RFC 0016). There is no limit for a package. A hundred constants that each
go to the limit would take 90 seconds of computing. A limit on the sum would make a constant fail because of another one, so the build reports the constants that took the most
steps instead. The compiler also bounds how many run at the same time, for the memory.

`proverb check` runs them all. So an error in a static shows there, and not first in a build of some other package.

## Rules

| Rule | Examples |
|---|---|
| `const.fn` | `litmus-packages/const-fn/table.accept.json`, `litmus-packages/const-fn/proof-function.accept.json`, `litmus-packages/const-fn/called-at-run-time.accept.json`, `litmus-packages/const-fn/plain-function.reject.json`, `litmus-packages/const-fn/trait-method.reject.json`, `litmus-packages/const-fn/for-loop.reject.json`, `litmus-packages/const-fn/drop-that-runs.reject.json`, `litmus-packages/const-fn/in-a-trait.reject.json`, `litmus-packages/const-fn/drop-of-a-parameter.reject.json` |
| `const.fn.call` | `litmus-packages/const-fn/table.accept.json`, `litmus-packages/const-fn/value-known.accept.json`, `litmus-packages/const-fn/in-an-impl.accept.json`, `litmus-packages/const-fn/length.accept.json`, `litmus-packages/const-fn/needs-a-permission.reject.json`, `litmus-packages/const-fn/own-parameter.reject.json`, `litmus-packages/const-fn/constant-with-a-cell.reject.json`, `litmus-packages/const-fn/handle-from-a-call.reject.json` |
| `const.fn.value` | `litmus-packages/const-fn/value-known.accept.json`, `litmus-packages/const-fn/proof-in-the-value.accept.json`, `litmus-packages/const-fn/proof-not-found.reject.json`, `litmus-packages/const-fn/contract-not-known.reject.json` |
| `const.fn.bounds` | `litmus-packages/const-fn/table.accept.json`, `litmus-packages/const-fn/aborts.reject.json`, `litmus-packages/const-fn/never-ends.reject.json`, `litmus-packages/const-fn/too-deep.reject.json`, `litmus-packages/const-fn/nan.reject.json` |
| `const.fn.order` | `litmus-packages/const-fn/length.accept.json`, `litmus-packages/const-fn/circle-through-a-body.reject.json`, `litmus-packages/const-fn/circle-through-a-length.reject.json` |
| `const.fn.dependents` | `litmus-packages/const-fn/value-known.accept.json` |
| `static.made` | `litmus-packages/const-fn/atomic.accept.json`, `litmus-packages/const-fn/lock-around-a-struct.accept.json`, `litmus-packages/const-fn/type-of-ones-own.accept.json`, `litmus-packages/const-fn/static-mut.accept.json`, `litmus-packages/const-fn/once-and-lazy.accept.json`, `litmus-packages/const-fn/thread-local.accept.json`, `litmus-packages/const-fn/zero-for-an-atomic.reject.json`, `litmus-packages/const-fn/array-of-locks.accept.json`, `litmus-packages/const-fn/first-value-not-known.reject.json` |
| `types.array.repeat.const` | `litmus-packages/const-fn/array-of-locks.accept.json`, `litmus-packages/const-fn/array-in-code.accept.json`, `litmus-packages/const-fn/array-elements-known.accept.json`, `litmus-packages/const-fn/array-without-const.reject.json`, `litmus-packages/const-fn/array-names-a-variable.reject.json`, `litmus-packages/const-fn/array-of-none-that-aborts.reject.json` |
| `core.check.run` | `litmus-packages/const-fn/array-in-a-const-fn.accept.json`, `litmus-packages/const-fn/array-proves-itself.reject.json`, `litmus-packages/const-fn/array-of-a-hidden-type.reject.json`, `litmus-packages/const-fn/array-of-a-closed-parameter.reject.json` |
| `core.syntax.static.made` | `litmus-packages/const-fn/atomic.accept.json` |
| `core.check.static.made` | `litmus-packages/const-fn/lock-around-a-struct.accept.json`, `litmus-packages/const-fn/first-value-not-known.reject.json` |
| `core.check.array.made` | `litmus-packages/const-fn/array-in-code.accept.json`, `litmus-packages/const-fn/array-elements-known.accept.json` |

Three rules have examples on one side only. What `core.syntax.static.made` and `core.check.array.made` refuse can't be written in source, and
the Lean model's core programs will cover it. `const.fn.dependents` is about what is checked again, which tests of the build's cache show.

Two examples that refuse a call stay as they are, since the function has no mark: `litmus-packages/constants/calls.reject.json` and
`litmus/static-mut-cell/initializer-calls.reject.prvb`.

The decided examples that write `= 0` for an atomic, or the like, change in RFC 0241.

The build adds these programs to the Lean model's examples first, and then to the core checker's tests. The core has to refuse each:

- A made static whose function reads the static's own proof field (first review).
- A function with an array block that runs that function, directly or through a second function with a block (second review).
- A constant that holds such an array, named by the function in the block (third review).
- An `f` that calls an erased function, which reads the static's proof field (review with RFC 0241).
- An `f` with an entry `@(false)`, whose result has a field of that type, shown as `absent` (review with RFC 0241).
- `run f<T>` in a function with the parameter `T`, where `f` returns only for some types (fourth review). Also where `T` has the bound `Closed` (fifth review).
- A shared static of a type that isn't `Send`, such as `Cell<Option<Box<u32>>>` (eighth review).
- A block that calls nothing, but whose value holds a permission or a cell (sixth review).
- An `f` that calls a function without a body, whose bound has an erased member with the block (seventh review).
- An `f` that calls a C function or `has_avx2` (fifth and sixth review).
- An `f` that calls a function through a pointer, where that function has the block (while writing the rule).
- An `f` that calls an erased member of a type parameter, whose implementation reads the static (while writing the rule).

And it has to accept `Lazy::new(table)`, and a static with an atomic and a pointer to a function that reads this static, as `static H: Handler = Handler::new(on_key);`.

### What was run

The examples here have not run, since nothing parses `const fn` yet. The bodies of most functions in them were checked by today's compiler without the mark. What did run is the evaluator: the one that Codex wrote for macros in
PR 1281, now on its own in PR 1307, computes on checked, erased code. I called it from a test on functions of today's compiler, without the mark:

- `Atomic::new(7)` and a struct of two atomics gave the right bytes, in about 5 µs.
- `Mutex::new(..)` of a struct did too, in about 10 µs, on the branch that stores locks in place.
- The table of CRC-32, 256 numbers, came out as published, in 0.7 ms.
- A loop without end was stopped at 10 million steps, after 0.9 s.
- `rotate_left` and `leading_zeros` were refused. They have no body, so the compiler has to supply each.

Preparing a function took another 0.15 to 0.2 ms for each entry. A program with a thousand such statics would spend 0.2 seconds on
that, so the build should prepare each function once for all of them. The times leave out checking the function, which happens anyway.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `const` is part of a function's signature. Taking it away can break callers, adding it can't. `Global` isn't needed. |
| Contracts, logic and proofs | A constant is its value. A static that is made is known by its type. A `const fn` is no logic function and can't be called in a proposition. |
| Ownership and permissions | A call in a constant has `&Abort` and no other root. Rights and claims that `new` makes come from the checked call, as at run time. |
| Erasure and runtime behavior | Calls leave only data. A static with a cell lies in writable memory (RFC 0217). |
| Modules, compilation and caching | See "Order and time". A package keeps the compiled form of its `const fn`s for its dependents, as it does for generic functions. |
| C interoperability | An `extern fn` and a function of C can't be `const`. A constant made by a call can be exported as any other. |
| Diagnostics | New errors for each part of `const.fn` and `const.fn.bounds`. The message "a constant cannot call a function" adds: that is not `const`. |
| Trust model and Lean model | `trusted.evaluator` is new, for statics that are made. Its row goes into `design/TRUST.md` on acceptance, with the sentence above. The evaluator has a model in Lean (`TreeRun.lean`), and both are compared on all core examples and on random programs (PR 1307). The core gets the content of a made static, two array values (one of them only a use of a constant for each element) and the check of `core.check.run`, in Lean first. |
| RFC 0241 | It says what a shared static is, and changes the examples that used `= 0`. It is accepted. |

## Alternatives

**No mark, and any function may be called** (RFC 0058). Nothing in std would have to be marked. But whether a constant is accepted would depend on
the bodies of all functions it reaches, in other packages too.

**Keep `= 0`.** It works for four types of std and needs no evaluator. It doesn't cover types of one's own or tables, and it is a
form that Rust doesn't have.

**Have the core run the function.** Then nothing new would be trusted. The kernel would need an interpreter for programs with loops and memory,
which is more to trust than the evaluator, and slower.

**Believe only data that the core can check in full.** The claim inside a lock speaks of permissions, which leave no trace in the
data. So every type with a cell would be left out.

**Run the calls when the program starts.** C++ does it for some globals. The order then matters, and `static.no-startup` excludes it.

**A new word for the arrays**, such as `[each Mutex::new(0); 64]`. It would mean what Rust's form means.

## Prior art

Rust has [`const fn`](https://doc.rust-lang.org/reference/const_eval.html), whose bodies can't call trait methods in the stable language;
[const traits](https://goals.rust-lang.org/2026/const-traits.html) are a goal for 2026. `[const { .. }; N]` is the usual way to write an array of a type
that isn't `Copy`. Rust also lets a constant hold an atomic, and each use is a new one, which surprises people; here it stays an error. C++ has
`constexpr`, and `constinit` for statics. Zig runs any function at compile time without a mark.

Differences from Rust, all of them restrictions:

- A `const { .. }` block stands only in an array. If it calls a function it can't name a type parameter of the function around it, and a constant of a generic `impl` or a trait
  can't call at all. Both wait for a rule on constants that depend on parameters.
- A `const fn` can't use `assert!` at first, only `if !ok { abort() }`, because a message needs code that isn't `const`.
- A `const fn` can't be `extern`, and can't turn a number into a pointer, which Rust programs use for the registers of a device.
- A run has a fixed limit, where Rust gives a warning that can be turned off.

## Unresolved questions

[The issue](../../issues/constant-functions.md) asks Nikhil whether the RFC is accepted. He has decided already that `const fn` comes first and that the special forms
for atomics and locks go, so `= 0` is never built.

Left for later, each without a change to what is proposed: trait methods in a `const fn`, calls in constants that depend on parameters,
and `const { .. }` outside an array.

The build goes in this order, each step with the Lean model first where it touches the core:

1. The mark, its check, and statics that are made. No other code waits for these values.
2. Arrays with `const { .. }`.
3. Constants used in code.
4. Constants used in types. Functions then have to be checked before some declarations, which is the largest change to the compiler.

Until a step is built, the compiler says so at the constant. Tests compare the evaluator with its Lean model and with compiled programs, and a
benchmark checks that a program without calls in constants compiles as fast as before.
