# RFC 0126: `inline` and `become` before a call

- **Status:** proposed
- **Issue:** issues/call-qualifiers.md
- **Supersedes:** none

## Summary

Two words may stand before a call. Each is a promise about how that one call is made:

```
let r = inline add_mod(a, b);    // the body of `add_mod` stands here, with no call
become word(&xs, i + 1, n)         // `word` takes over the stack frame: this function is left for good
```

Neither changes what a program means, and proofs see the contract of the function as at any call.
Where the compiler cannot keep the promise, the program is an error.

The rules are [chapter 126](../../spec/126-proposed-inline-and-become.md). Accepting this RFC
authorizes the build. Nothing of it is built. It rests on RFC 0121, from
which `call.inline.features` takes `Has(F)`. Three choices are open (Q1, Q4 and Q5), on
[call-qualifiers](../../issues/call-qualifiers.md).

## Motivation

**Calls that must cost nothing.** Since RFC 0121 has asm blocks and no functions of asm code, what
several places share is an ordinary function around a block. Whether that is fast depends on
inlining. We timed eight additions modulo the P-256 prime in a row, written in C with one block in
each helper:

| | Time |
|---|---|
| The helpers inlined | 23 ns |
| The helpers called | 96 ns |

Clang 18 inlined these helpers without being told, at `-O2`. GCC 13 made a call for each. So what
happens depends on the compiler's guess, and a program that needs the 23 ns cannot say so.

**State machines.** A scanner is written today as a `loop` around a `match` on a state, which each
round tests again, also where the code has just set it. With one function for each state, being in
the function is the state, and its contract says what holds there:

```
fn word(xs: &[u8], i: usize, words: u64) -> u64
    needs(@(i <= xs.len()))
{
    if i >= xs.len() { return words; }
    if xs[i] == 32 { become start(&xs, i + 1, words); }
    become word(&xs, i + 1, words)
}
```

With plain calls this overflows the stack: a scanner with three states did on a million bytes, in
the development build and in a release build with the C backend. In C, on 50 MB, the same scanner
took 3.17 ns per byte as a loop, 2.77 with labels and 2.72 with guaranteed tail calls. Others report
for larger machines: 59% less time for a Rust parser with [133
states](https://trifectatech.org/blog/improving-state-machine-code-generation/), whose states jump
to each other inside one function, 13% for [Zig's
tokenizer](https://ziglang.org/download/0.14.0/release-notes.html), and [1 to
5%](https://blog.nelhage.com/post/cpython-tail-call/) for Python's interpreter.

## Design

### `inline` and the hints RFC

The hints RFC (PR 366, to be numbered 0096) has `#[hint(inline(always))]` for a function. The two
are not two spellings of one thing:

| | `#[hint(inline(always))] fn f` | `inline f(..)` |
|---|---|---|
| Who knows it | the author of `f`: it is always small | the caller: this call is in a hot loop |
| Which calls | all calls of `f` | this one |
| Where it cannot be done | nothing is said, since a hint is advice | the program is an error |
| Without it | the same program, perhaps slower | the same program, perhaps slower |

The division is that a hint that is not followed is no error, and a word that cannot be kept is one.
So this RFC adds no hint for a call, and the hints RFC needs no change. Where both speak of one
call, as with `#[hint(inline(never))]` on `f`, the word decides, because it is about that call and a
promise.

What stands against the word: it is a second place where inlining is spoken of, and most programs
should use neither. If the owner prefers one mechanism, the hint could be allowed before a call, as
advice (choice Q1).

### What `inline` refuses

- A function that is not known: a C function, a function pointer, a trait value. A closure that is a
  parameter is known in each instance and may be inlined.
- A circle of `inline` calls. LLVM leaves such a call as it is, without a message, so the compiler
  has to find it.
- A function that needs a CPU feature, in one that is compiled without it. LLVM 18 did put an
  AVX2 block into a baseline function when told so for the call, and then failed on the registers.
  The message says to put the hot loop into a function with the feature in its `needs`.

A development build checks all this and makes a call (choice Q3, decided). An edit of `f` then never
compiles its callers again. In a release build it does.

### What `become` means

`become f(..)` is `return f(..)`, and is checked as that is. The proofs, the borrows of what the
function was lent, and the permissions need no new rule. Three things are added, since the frame may
be gone when `f` starts:

1. **Nothing refers to the function's own storage** (`call.become.storage`). A borrow of a local is
   an error, and the message says to pass the value.
2. **Nothing is left to do afterwards** (`call.become.rest`): no destructor and no `exit` of a
   `using` block. Rust's `become` drops the locals before the tail call instead. That moves work
   that `return f(..)` does later, without a sign in the source. An error can become that later
   without a change to accepted programs (choice Q2, decided).
3. **The stack does not grow, in every build.** A program with a million tail calls must also run in
   a development build, or its tests fail.

The contract of `f` has to give what the function that makes the call has promised, since no line
stands after the call. Where a proof takes an argument, the program proves it for every result
before the call. Today's search uses such a fact: we checked this with `return` in place of
`become`.

```
let all: @(forall |r: u64| r < 10 ==> small(r)) = ..;
become digit(x)          // its contract gives `r < 10`, and `all` gives `small(r)`
```

### How each backend keeps the promises

| Backend | `inline` | `become` |
|---|---|---|
| LLVM | `alwaysinline` on the call, which LLVM 18 did at `-O0` too. It leaves a function that calls itself as a call, so there the compiler makes a copy whose inner calls go to the function | `musttail` with the convention `swifttailcc` |
| Cranelift | a call | `return_call` with the convention `tail` |
| C | a second copy of the function, `static inline` and always inlined | all functions that tail calls connect, in either direction, become one C function with a `goto` for each tail call |

RFC 0129 (PR 687) chose `swifttailcc` for both RFCs: four words of a result travel in registers on
x86-64, where LLVM refuses a `tailcc` tail call whose result has four words. That was compiled and
not run. With `tailcc`, LLVM 18 made a tail call to a function with ten arguments from one with one,
and passed a struct of four words, on x86-64 and aarch64, also without optimization. On riscv64 LLVM
knows neither convention, so there a build uses the C backend or is an error. In C, clang asks for
equal parameters on both sides, and GCC 13 has no such form, so the C backend uses `goto`, which
every compiler has. The frame of such a C function has room for all its parts, so it is larger, and
tail calls add nothing to it. A target in another package, `std` included, is compiled into it from
its checked body.

A function that makes a tail call, or is reached by one, has two entries (RFC 0129). Tail calls go
to the function itself, which uses the new convention. Ordinary calls, and its address where the
program takes it, go to a small function in front of it with the usual convention. So a `become`
that is added to a body does not compile the callers again. Nothing such a function is passed may
lie in the frame of the function that makes the call. Today a slice travels as a pointer to a pair
of address and length that the caller made, so `become sum(&xs[1..])` would leave that pointer
hanging. All such records of the compiler, and all large arguments, travel by value: as plain LLVM
values, since LLVM 18 overwrote `byval` arguments that change places in a tail call. A large result
goes through the pointer that the function was given for its own. A tail call between two functions
of type `!` works alike. One from a function with a result to one of type `!` is an ordinary call,
as LLVM wants equal results; such a function cannot make a tail call back, so this happens once in a
chain at most.

## Rules

| Rule | Examples |
|---|---|
| `call.word` | `litmus-packages/call-qualifiers/both-words.reject.json`, `litmus-packages/call-qualifiers/inline-in-logic.reject.json`, `litmus-packages/call-qualifiers/inline-last-call.accept.json`, `litmus-packages/call-qualifiers/inline-one-call.accept.json`, `litmus-packages/call-qualifiers/inline-without-a-call.reject.json`, `litmus-packages/call-qualifiers/words-are-names.accept.json` |
| `call.known` | `litmus-packages/call-qualifiers/inline-closure-parameter.accept.json`, `litmus-packages/call-qualifiers/inline-function-pointer.reject.json`, `litmus-packages/call-qualifiers/inline-trait-method.accept.json`, `litmus-packages/call-qualifiers/become-to-a-c-function.reject.json` |
| `call.inline` | `litmus-packages/call-qualifiers/inline-one-call.accept.json` |
| `call.inline.cycle` | `litmus-packages/call-qualifiers/inline-a-recursive-function.accept.json`, `litmus-packages/call-qualifiers/inline-in-a-circle.reject.json`, `litmus-packages/call-qualifiers/inline-itself.reject.json`, `litmus-packages/call-qualifiers/inline-one-step-of-recursion.accept.json` |
| `call.inline.features` | `litmus-packages/call-qualifiers/inline-after-a-feature-test.reject.json`, `litmus-packages/call-qualifiers/inline-with-the-feature.accept.json` |
| `call.become` | `litmus-packages/call-qualifiers/become-and-then.reject.json`, `litmus-packages/call-qualifiers/become-between-states.accept.json`, `litmus-packages/call-qualifiers/become-large-values.accept.json`, `litmus-packages/call-qualifiers/become-missing-gives.reject.json`, `litmus-packages/call-qualifiers/become-missing-need.reject.json`, `litmus-packages/call-qualifiers/become-with-a-fact-for-all.accept.json` |
| `call.become.storage` | `litmus-packages/call-qualifiers/become-between-states.accept.json`, `litmus-packages/call-qualifiers/become-lends-a-local.reject.json`, `litmus-packages/call-qualifiers/become-lends-a-parameter.reject.json`, `litmus-packages/call-qualifiers/become-lends-on.accept.json`, `litmus-packages/call-qualifiers/become-out-of-a-match.accept.json`, `litmus-packages/call-qualifiers/become-with-a-part-of-a-slice.accept.json` |
| `call.become.rest` | `litmus-packages/call-qualifiers/become-after-a-drop.accept.json`, `litmus-packages/call-qualifiers/become-before-a-drop.reject.json`, `litmus-packages/call-qualifiers/become-moves-a-droppable-value.accept.json`, `litmus-packages/call-qualifiers/become-past-a-type-parameter.reject.json`, `litmus-packages/call-qualifiers/become-past-an-associated-type.reject.json` |
| `call.become.place` | `litmus-packages/call-qualifiers/become-in-a-loop.accept.json`, `litmus-packages/call-qualifiers/become-out-of-a-closure.reject.json` |
| `syntax.lex.contextual` | `litmus-packages/call-qualifiers/words-are-names.accept.json` |
| `ops.reachable` | `litmus-packages/call-qualifiers/become-and-then.reject.json`, `litmus-packages/call-qualifiers/become-between-states.accept.json`, `litmus-packages/call-qualifiers/become-in-a-loop.accept.json` |
| `fn.contract.return` | `litmus-packages/call-qualifiers/become-missing-gives.reject.json`, `litmus-packages/call-qualifiers/become-with-a-fact-for-all.accept.json` |

`call.inline` alone has only accepted examples: what it refuses is in the rules that follow it. The
same holds for `syntax.lex.contextual`, since both words stay names.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. A word is not part of a type or a signature |
| Contracts, logic and proofs | As for the plain call, and for `return f(..)`. The words are errors in logical code |
| Ownership and permissions | `call.become.storage`. A permission that `return f(..)` would leave unused is the same error |
| Erasure and runtime behavior | The words reach the backends as marks on a call. How deep the stack gets is the only difference that a program can notice |
| Modules, compilation and caching | A release build of a caller depends on the body of an inlined function. The C backend compiles functions that call each other this way as one unit |
| Stack traces | A `become` reuses the frame, so a trace shows the current function and the caller of the first one. A [record of recent moves](../../issues/become-trace-record.md) can come later. A development build has a frame for each `inline` call. In a release build only debug information can show it, which the backends do not write yet |
| C interoperability | No word before a call of a C function. An `extern fn` written in Proverb may make a tail call: C calls the small function in front of it |
| Diagnostics | Each error names what would have to run or live on, and the way out |
| Trust model and Lean model | Core has the plain call. That each backend keeps the promise joins `trusted.backend`. The parser and the checks of this chapter get reference models |
| Hints RFC | No change to it. See "`inline` and the hints RFC" |
| RFC 0121 | Neither word stands in asm code. Control moves there by instructions such as `jmp` |
| RFC 0097 | A label is a place in one function and `become` goes to another function, so they do not meet |

## Alternatives

- **Only the hint.** No new word, and small helpers with asm code are usually inlined. Where one is
  not, the program is four times slower and nothing says so.
- **`inline` on the declaration as a promise.** It cannot be kept where the address of the function
  is taken, and `#[hint(inline(always))]` already says it as advice.
- **`return` alone, with every call in that place a tail call.** Then a value with a destructor, or
  a borrow of a local, would silently turn a program that needs little stack into one that
  overflows.
- **Labels with arguments in ordinary code.** The owner kept those to asm code. A function has a
  name, a contract and its own check already.
- **The compiler finds the next state itself.** LLVM 18 has a pass for it, off by default. Turned
  on, it left the time of our scanner as it was, 3.19 ns.
- **Other words.** `jump` is what asm code does with a label, and `tail f(..)` does not say that the
  function ends there. Rust reserves `become` for this, and what we accept behaves as it does there.
- **A tail call to a function pointer.** Left for later (choice Q4).

## Prior art

- **[Clang's `musttail`](https://clang.llvm.org/docs/AttributeReference.html#musttail)** is an error
  where the call cannot be made this way, as here, and asks for equal parameters.
- **[Rust's `become`](https://doc.rust-lang.org/beta/std/keyword.become.html)**, not finished: a
  word in the place of `return`. Locals are dropped before the call, the two functions have the same
  parameters and result, and closures cannot do it. It can go to a function pointer.
- **[Zig's
  `@call`](https://pineapplemachine.github.io/ZigDocsHtml/std/0.14.1/std.builtin.CallModifier.html)**
  has the modes `always_inline` and `always_tail`, and an error where one cannot be kept. A [bug
  report](https://codeberg.org/ziglang/zig/issues/36085) shows a `defer` that silently does not run
  after an `always_tail` call. The answer there is that it should be an error, as in
  `call.become.rest`.
- **Clang's `always_inline`** on a statement is for the calls in it, and LLVM leaves a call that it
  cannot inline as it is, without an error.

## Unresolved questions

The choices Q1, Q4 and Q5 are on [call-qualifiers](../../issues/call-qualifiers.md), and block
acceptance. Q2 and Q3 are decided.

Order of the build, if it is accepted:

1. Parser and formatter with their reference model, and the checks of chapter 126.
2. `inline` in LLVM and in the C backend. A test reads the machine code and finds no call.
3. `become` in Cranelift, LLVM and the C backend. A test makes ten million tail calls with a small
   stack in each build, with arguments that do not fit in registers.

One fresh review has read the draft, on paper and with small LLVM programs. It found no wrong proof,
and four places where a backend could not have kept the promise as described: the slice header, a
function that calls itself, the grouping for C, and targets without `tailcc`. They are answered
above.

What has run: the C and LLVM programs named above, and today's compiler on 31 of the 34 examples
with `return` in place of `become` and nothing in place of `inline`. It accepts all but the three
whose error is not about the words. Not tried: Cranelift's `return_call` in our backend, the C
backend's form with `goto` for functions with contracts, what either word gains in a real Proverb
program, and what the second entry costs at ordinary calls.