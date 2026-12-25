# `inline f(..)` and `become f(..)` in ordinary code: how one call is made

- **Kind:** decision
- **Status:** open
- **Blocks:** fast state machines and interpreters in ordinary code; inlining at one call
- **Rules:** `call.word`, `call.known`, `call.inline`, `call.become`

## Scope

Two words before a call, each a promise about how it is made. Where the compiler cannot keep it, the
program is not accepted. Neither changes what the program means, and proofs go on seeing only the
contract of the function called.

### `become f(..)`

A call that is the last thing a function does and gives its stack frame to the function it calls:

```
fn word(xs: &[u8], i: usize, n: u64) -> u64
    needs(@(i <= xs.len()))
{
    ..
    become start(&xs, i + 1, n);
}
```

A state machine is written today as a `loop` around a `match` on a state. Each round tests the state
again, also where the code has just set it. With one function for each state, being in the function
is the state, and each says what it needs in its own contract. With plain calls that overflows the
stack: a scanner with three states did on a million bytes, in the development build and in a release
build with the C backend.

What it saves, as measured by others: 59% less time for a Rust parser with
[133 states](https://trifectatech.org/blog/improving-state-machine-code-generation/), whose states jump to
each other inside one function, 13% for
[Zig's tokenizer](https://ziglang.org/download/0.14.0/release-notes.html), and
[1 to 5%](https://blog.nelhage.com/post/cpython-tail-call/) for Python's interpreter. The scanner
with three states, written in C with labels, took about 13% less time than as a loop.

### `inline f(..)`

The body of the function is copied to this call, and other calls of it stay as they are. A caller
knows that a call stands in a hot loop, and the author of the function does not. The hints RFC (PR
366) sets inlining for all calls of a function, and as advice. The word is about one call: not about
those inside the function, and in `inline a.f().g()` it is about `g`. The compiler has to know the
body, so not that of a C function, a function pointer or a trait value, and the function cannot
reach itself through such calls. The caller is compiled again where the body changes. So the
proposal is that a development build checks the restrictions and makes an ordinary call.

## Choices for the owner

[RFC 0126](../design/rfcs/0126-inline-and-become.md) is written for the recommended answers.

| # | Choice | Recommended | Otherwise |
|---|---|---|---|
| Q1 | What is `inline` before a call, beside `#[hint(inline(always))]` on a function? | A promise about one call, and an error where it cannot be kept. The hint stays advice about all calls | No word: `#[hint(inline(always))]` may also stand before a call, as advice. Asm code in small helpers may then be slow without a message |
| Q2 | What does a tail call do with values that still have to be dropped? | **Decided 2026-12-25: [an error](../design/decisions/a-become-with-drops-left-is-an-error.md)** that names them | They are dropped before the tail call, as Rust's `become` does. Then `become f(..)` and `return f(..)` differ in what runs first |
| Q3 | Does a development build inline at `inline`? | **Decided 2026-12-25: [it checks every rule and makes a call](../design/decisions/development-builds-check-inline.md)**, so an edit of `f` does not compile its callers again. A `become` is a real tail call in every build | Yes, and development builds are slower to make |
| Q4 | May a tail call go to a function pointer? | Later. A `match` with a tail call in each arm gives each step of an interpreter its own dispatch | Now: every function whose address is taken then needs a second entry |
| Q5 | Are the two words two features to build? | `become` and `inline` are accepted together and built apart, `inline` first | One of them alone |

## Log

### 2026-12-24

Raised with RFC 0121, whose labels then took arguments that only proofs see. The owner agreed to
keep those to asm code, and to look at tail calls in an RFC of their own.

The owner asked whether `inline` should be offered before a call, and agreed to plan it with `become`
in one later RFC. The owner then moved `inline` in asm code into RFC 0121, "and figure out if we
want to bring it out to other functions later or not", and asked for this issue about the others.

### 2026-12-25

RFC 0121 has only `asm` blocks now, and no calls in them. So the word is about ordinary functions
alone, and matters more: a small helper with asm code is an ordinary function. In a test in C, eight
such helpers in a row took 23 ns inlined and 96 ns called, since their 32-byte numbers went through
memory. The hint `inline(always)` covers a function that is always small. The word covers one call.

RFC 0126 is drafted. The questions that stood here are answered in it: what is left to do at a tail call
is an error (Q2), no storage of the function may be lent, a fact about every result is proved before
the tail call, and arguments may have any number and size.

On 2026-12-25 the owner settled Q3, and the word is [`become`](../design/decisions/tail-calls-are-written-become.md)
where drafts said `jump`: Rust reserves it for this, and `jump` is what asm code does with labels.
