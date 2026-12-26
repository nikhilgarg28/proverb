# 126. Proposed: `inline` and `become` before a call (RFC 0126)

**Every rule in this chapter is from [RFC 0126](../design/rfcs/0126-inline-and-become.md), proposed
and not accepted. None is implemented.** The open choices are on
[call-qualifiers](../issues/call-qualifiers.md).

A word before a call can promise how that one call is made. It never changes what the program means
or what is proved about it. Where the compiler cannot keep the promise, the program is not accepted.

r[call.word]
`inline` before an expression that ends in a call, and `become` where a `return` may stand and
before an expression that is a call, qualify that call:

```
prefix      = .. | `inline` postfix
            | `become` postfix
```

The word qualifies the last call or method call of the `postfix`: in `inline a.f().g(x)?` that is
`g`. After it, `inline` allows what a `postfix` allows, and `become` allows only a list after `#`
for the `needs` of the call. No call among the arguments or before the last one is qualified. Both
words are names except directly before the start of a path, other than the word `by`. They do not
stand in logical code, in proofs or in asm code, nor together before one call.

r[call.known]
The function called after either word is a function or method with a body in Proverb. Which one it
is follows from the source and, in generic code, from the types and const arguments of the instance
(`gen.recursion`). So it is not a C function, a function without a body, a function pointer or a
method of a trait value. It is not an erased function either, whose call does not run. A closure
that is a parameter may be called after `inline`, as the instance decides which closure it is, and
not after `become`.

r[call.inline]
In a release build, the code of the function stands in place of the call `inline f(..)`, and no call
instruction is made for it. A development build may make an ordinary call, and checks the same
rules. The arguments are evaluated, and the contract is used, as for `f(..)`. The word says nothing
of other calls of `f`, or of calls in the body of `f`.

r[call.inline.cycle]
No instance is reached from itself through `inline` calls alone. The error is at one of the calls
and names the others in order. A function that calls itself with a plain call may be inlined
elsewhere: the calls in the copy are plain calls of the function itself.

r[call.inline.features]
Where the signature of `f` asks for `Has(F)` for a CPU feature `F`, in `needs` or as a parameter, an
`inline` call of `f` stands in a function whose own signature asks for features that imply `F`, or
in a build for CPUs that have `F`. A closure counts as part of the function it is written in. A
proof of `Has(F)` from a test in the calling function is not enough: the code before the test must
run on CPUs without `F`, and one function is compiled for one set of features.

r[call.become]
`become f(..)` is accepted where `return f(..)` is, with the same meaning and the same proofs, if
the three rules below hold as well. It is a *tail call*. A tail call adds nothing to the stack, in
every build: `f` may use the storage of the function that makes the call for its own. So functions
that go on by tail calls alone run in bounded stack, however many tail calls there are. Only a tail
call from a function with a result to one of type `!` may keep its storage: no chain of tail calls
has two of them. For a target on which the chosen backend cannot do this, a program with a tail call
is an error that names the target.

`become f(..)` cannot finish (`ops.reachable`) and has the type `!`. A list after `#` is for the
`needs` of `f`. The `gives` of the function that makes the call are met as at a `return`: proofs are
holes, and permissions are found among those that `f` gives. No proof can be attached to the result.
Where the search does not find a proof by itself, a fact about every result that `f` may give is
proved before the tail call, and the search uses it.

Where a function that makes a tail call is itself inlined, its tail call in the copy is a call, and
what the function around it holds stays on the stack.

r[call.become.storage]
No argument, and no permission that goes to `f`, refers to the storage of the function that makes
the call: its local variables, its by-value parameters and its temporaries. So no argument is a
borrow of a place there, or a value that depends on one. A borrow that no argument depends on, such
as that of a `match`, ends before the call. What the function was lent itself may be lent on, whole
or in part: `become g(&xs[1..])` is accepted for a parameter `xs: &[u8]`. A value may be passed by
value.

r[call.become.rest]
Nothing is left to do after the call. No value that would be dropped at `return f(..)` after the
call, a temporary of the arguments among them, has a type that implements `Drop` or holds a value of
one. A type that is not known here, such as a type parameter, an associated type or the type behind
a trait value, counts as such a type unless its bounds say that it is `Copy`. The tail call does not
stand in the body of a `using` block, whose `exit` would have to run.

r[call.become.place]
A tail call leaves a function. It is an error in the body of a closure.

## Revisions of existing rules

- `syntax.expr`: `prefix` gains the two forms of `call.word`. `inline f(x) + 1` adds 1 to the
  result.
- `syntax.lex.contextual`: `inline` and `become` join the names that have a meaning in one position.
- `ops.reachable`: a statement that is a `become` cannot finish.
- `fn.contract.return`: it holds at a `become` too, except that nothing can be attached with `#`.
