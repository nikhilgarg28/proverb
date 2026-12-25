# 126. Proposed: `inline` and `jump` before a call (RFC 0126)

**Every rule in this chapter is from [RFC 0126](../design/rfcs/0126-inline-and-jump.md), a draft that
the owner has not accepted. None is implemented.** The open choices are on
[call-qualifiers](../issues/call-qualifiers.md).

A word before a call can promise how that one call is made. It never changes what the program means
or what is proved about it. Where the compiler cannot keep the promise, the program is not accepted.

r[call.word]
`inline` before an expression that ends in a call, and `jump` where a `return` may stand and before
an expression that is a call, qualify that call:

```
prefix      = .. | `inline` postfix
            | `jump` postfix
```

The word qualifies the last call or method call of the `postfix`: in `inline a.f().g(x)?` that is
`g`. After it, `inline` allows what a `postfix` allows, and `jump` allows only a list after `#` for
the `needs` of the call. No call among the arguments or before the last one is qualified. Both words
are names except directly before the start of a path, other than the word `by`. They do not stand in
logical code, in proofs or in asm code, nor together before one call.

r[call.known]
The function called after either word is a function or method with a body in Proverb. Which one it
is follows from the source and, in generic code, from the types and const arguments of the instance
(`gen.recursion`). So it is not a C function, a function without a body, a function pointer or a
method of a trait value. It is not an erased function either, whose call does not run. A closure
that is a parameter may be called after `inline`, as the instance decides which closure it is, and
not after `jump`.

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

r[call.jump]
`jump f(..)` is accepted where `return f(..)` is, with the same meaning and the same proofs, if the
three rules below hold as well. A jump adds nothing to the stack, in every build: `f` may use the
storage of the function that jumps for its own. So functions that go on by jumps alone run in
bounded stack, however many jumps there are. Only a jump from a function with a result to one of
type `!` may keep its storage: no chain of jumps has two of them. For a target on which the chosen
backend cannot do this, a program with a jump is an error that names the target.

`jump f(..)` cannot finish (`ops.reachable`) and has the type `!`. A list after `#` is for the
`needs` of `f`. The `gives` of the function that jumps are met as at a `return`: proofs are holes,
and permissions are found among those that `f` gives. No proof can be attached to the result. Where
the search does not find a proof by itself, a fact about every result that `f` may give is proved
before the jump, and the search uses it.

Where a function that jumps is itself inlined, its jump in the copy is a call, and what the function
around it holds stays on the stack.

r[call.jump.storage]
No argument, and no permission that goes to `f`, refers to the storage of the function that jumps:
its local variables, its by-value parameters and its temporaries. So no argument is a borrow of a
place there, or a value that depends on one. A borrow that no argument depends on, such as that of a
`match`, ends before the jump. What the function was lent itself may be lent on, whole or in part:
`jump g(&xs[1..])` is accepted for a parameter `xs: &[u8]`. A value may be passed by value.

r[call.jump.rest]
Nothing is left to do after the call. No value that would be dropped at `return f(..)` after the
call, a temporary of the arguments among them, has a type that implements `Drop` or holds a value of
one. A type that is not known here, such as a type parameter, an associated type or the type behind
a trait value, counts as such a type unless its bounds say that it is `Copy`. The jump does not
stand in the body of a `using` block, whose `exit` would have to run.

r[call.jump.place]
A jump leaves a function. It is an error in the body of a closure.

## Revisions of existing rules

- `syntax.expr`: `prefix` gains the two forms of `call.word`. `inline f(x) + 1` adds 1 to the
  result.
- `syntax.lex.contextual`: `inline` and `jump` join the names that have a meaning in one position.
- `ops.reachable`: a statement that is a `jump` cannot finish.
- `fn.contract.return`: it holds at a `jump` too, except that nothing can be attached with `#`.
