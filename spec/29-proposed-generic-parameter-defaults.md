# 29. Proposed: defaults for generic parameters (RFC 0027)

**Every rule in this chapter is proposed by
[RFC 0027](../design/rfcs/0027-generic-parameter-defaults.md). None is
accepted and none is implemented.** If the RFC is accepted, these rules
move to chapter 7 after `gen.param.scope`, and `types.param.const` is
revised as given at the end of this chapter.

r[gen.param.default]
A generic parameter of a struct, enum, union, type alias, trait or
function, including a method or trait member, may declare a default after
`=`: `A = System` for a type parameter, `const N: usize = 16` for a const
parameter, `f: Frac = 1` for a logical parameter. A default is any
argument that may be written for that parameter at that position. The
parameters of an `impl` header take no default.

r[gen.param.default.order]
A default may mention the parameters before it in its list and global
names, and no parameter after it. Once a parameter in a list has a
default, every later parameter in that list has one.

r[gen.param.default.check]
A default is checked once, at its declaration, against its parameter's
bounds or type, with the earlier parameters abstract under their bounds.
A default is part of the declaration's signature.

r[gen.param.default.type]
A type written with fewer generic arguments than its declaration has
parameters takes the defaults of the missing trailing parameters, in
order, each with the earlier arguments substituted. Fewer arguments than
the parameters without defaults is an error.

r[gen.param.default.call]
At a call, a generic parameter is fixed by the first that applies: a
written generic argument; the type of an ordinary argument that
determines it (`fn.contract.determined`); an entry passed with `#` whose
type shows it; local inference of the calling body, for a type
parameter. A parameter none of these fixes takes its default once the
body's inference is complete, before literal fallback (`types.primitive`),
and the body is checked with it filled. A parameter left unfixed with no
default is an error. Where several of the first three fix it, their
agreement is checked as `fn.contract.determined` says. Wherever a
diagnostic shows an argument taken from a default, it says so.

## Revised rules

`types.param.const`: after "and operator expressions over these." add
"A const parameter may declare a default under `gen.param.default`."
