# `inline f(..)` and `jump f(..)` in ordinary code: how one call is made

- **Kind:** design
- **Status:** later
- **Blocks:** fast state machines and interpreters in ordinary code; inlining at one call
- **Rules:** `ops.reachable`, `fn.contract.return`

## Scope

Two words before a call, each a promise about how it is made. Where the compiler cannot keep it, the
program is not accepted. Neither changes what the program means, and proofs go on seeing only the
contract of the function called.

### `jump f(..)`

A call that is the last thing a function does and gives its stack frame to the function it calls:

```
fn word(xs: &[u8], i: usize, n: u64) -> u64
    needs(@(i <= xs.len()))
{
    ..
    jump start(&xs, i + 1, n);
}
```

A state machine is written today as a `loop` around a `match` on a state. Each round tests the state
again, also where the code has just set it. With one function for each state, being in the function
is the state, and each says what it needs in its own contract. With plain calls that overflows the
stack: a scanner with three states did on a million bytes, in the development build and in a release
build with the C backend.

What it saves, as measured by others: 59% of the time of a Rust parser with
[133 states](https://trifectatech.org/blog/improving-state-machine-code-generation/), 13% for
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

## Questions

1. What has to happen before the jump: destructors, the end of borrows, blocks that clean up.
2. A borrow of the function's own variables cannot be passed on. Which message says so?
3. The guarantee of the function called has to prove that of the caller. Where does a proof that
   needs a line go, as nothing stands after the jump?
4. Which arguments are allowed? Those on the stack may not fit where the caller's were.
5. Which backends can promise it? LLVM and Cranelift have a form for it. In C only some compilers
   do.
6. Would it be enough that the compiler goes straight to the next state where a loop sets a known
   one?
7. What does `inline` gain in Proverb? Nothing has been measured.
8. How does each backend keep the promise of `inline`? GCC has no form for one call.

## Log

### 2026-12-24

Raised with RFC 0121, whose labels then took arguments that only proofs see. The owner agreed to
keep those to asm code, and to look at tail calls in an RFC of their own.

The owner asked whether `inline` should be offered before a call, and agreed to plan it with `jump`
in one later RFC. The owner then moved `inline` in asm code into RFC 0121, "and figure out if we
want to bring it out to other functions later or not", and asked for this issue about the others.

### 2026-12-25

RFC 0121 has only `asm` blocks now, and no calls in them. So the word is about ordinary functions
alone, and matters more: a small helper with asm code is an ordinary function. In a test in C, eight
such helpers in a row took 23 ns inlined and 96 ns called, since their 32-byte numbers went through
memory. The hint `inline(always)` covers a function that is always small. The word covers one call.
