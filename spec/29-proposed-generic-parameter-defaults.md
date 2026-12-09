# 29. Proposed: defaults for generic parameters (RFC 0027)

**Every rule in this chapter is from
[RFC 0027](../design/rfcs/0027-generic-parameter-defaults.md), which the
owner accepted on 2026-12-09. None is implemented yet.** These rules are to
move to chapter 7 after `gen.param.scope`, and the rules listed at the end
of this chapter are revised as given there; where a rule still shows its
earlier text in its own chapter, the revision here governs.

r[gen.param.default]
A generic parameter of a struct, enum, union, type alias, trait or
function, including a method or a trait member, may declare a default after
`=`: `A = System` for a type parameter, `const N: usize = 16` for a const
parameter, `f: Frac = 1` for a logical parameter. A default is any
argument that may be written for that parameter at that position; for a
logical parameter of a struct, enum or union that is a variable or named
constant (`types.param.logical`). A trait's parameter may default to
`Self`. The parameters of an `impl` header, the member functions of a
trait implementation, and the parameters of an associated type take no
default; an implementation's member takes the defaults its trait declares.
A function's ordinary parameters, logical or not, take no default.

r[gen.param.default.order]
Every parameter of the list is in scope in a default
(`gen.param.scope`); a default that mentions its own parameter or a later
one is an error. Once a parameter in a list has a default, every later
parameter in that list has one.

r[gen.param.default.check]
A default is checked at its declaration against its own parameter's
bounds or type, with the other parameters abstract under their bounds. A
`where` predicate relating it to other parameters is checked where the
default is taken. A default is part of the declaration's signature.

r[gen.param.default.type]
A type or trait reference written with fewer generic arguments than its
declaration has parameters, including a bound and the trait or type an
`impl` header names, takes the defaults of the missing trailing
parameters, in order, each with the earlier arguments substituted. Fewer
arguments than the parameters without defaults is an error.

r[gen.param.default.call]
At a call, a determined parameter (`fn.contract.determined`) is fixed by
its argument's type and any written argument, which must agree; its
default is not taken. An explicit parameter is fixed by a written argument
and by entries passed with `#` that show it, which must agree. Failing
both, a type parameter that occurs in no `needs` or `gives` entry may be
fixed by the calling body's inference. An explicit parameter left unfixed
once the body's inference is complete, including one related only to an
unsuffixed literal, takes its default before literal fallback
(`types.primitive`), and the body is checked with it filled. Unfixed with
no default is an error, and so are two unified parameters with different
defaults. Wherever a diagnostic shows an argument taken from a default, it
says so.

## Revised rules

`types.param.const`: after "and operator expressions over these." add
"A const parameter may declare a default under `gen.param.default`."

`gen.param.scope`: after "including bounds before that parameter's
declaration" add "and defaults, under `gen.param.default.order`".
